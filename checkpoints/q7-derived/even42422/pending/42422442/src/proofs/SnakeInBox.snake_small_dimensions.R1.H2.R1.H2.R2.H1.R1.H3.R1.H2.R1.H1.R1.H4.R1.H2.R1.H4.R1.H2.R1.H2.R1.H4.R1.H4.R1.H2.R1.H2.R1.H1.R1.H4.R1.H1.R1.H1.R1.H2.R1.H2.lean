import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s39718 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457291) (lf 7674638242969750470664) (lf 57349)) (node (lf 6715326495144419672198) (lf 95668450983982) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 64325255864357) (lf 6715389547731715719196) (lf 64325255864357) (lf 64325255864357)) (node (lf 52232775721031) (lf 6443073600) (lf 52232775721031) (lf 52232775721031))) (node (node (lf 13745036271623) (lf 3473729) (lf 114359276273686) (lf 13745036271623)) (node (lf 1368227) (lf 1335392) (lf 1368227) (lf 1368227)) (node (lf 417835) (lf 783713205037154334) (lf 417835) (lf 417835)) (node (lf 8523603999) (lf 1107970729612066824) (lf 8523603999) (lf 8523603999))) (node (node (lf 95118293049477) (lf 3277173) (lf 16509747288) (lf 95118293049477)) (node (lf 57728185999369) (lf 6715398548333900709904) (lf 57728185999369) (lf 57728185999369)) (node (lf 117111478853765) (lf 11275321384) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577847527) (lf 13154607172) (lf 16577847527) (lf 16577847527))) (node (node (lf 10134659219) (lf 878301993364799516) (lf 1099008059235991640) (lf 10134659219)) (node (lf 26941189316623) (lf 6715389545532692463640) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827939109294114947140) (lf 95665967956014) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13724904574675183108148) (lf 1044942876092203076) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 1597579) (lf 3490077) (lf 90169349013516) (lf 1597579)) (node (lf 10330573028832560988180) (lf 98966986031156) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1098977826827436180) (lf 810733699934355484) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1108007568553853078) (lf 116561655005256) (lf 1108007568553853078) (lf 1108007568553853078))) (node (node (lf 92919001325703) (lf 3440973) (lf 134151425392676) (lf 92919001325703)) (node (lf 99517413499013) (lf 684626312492679184) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362575901) (lf 86869874835486) (lf 4362575901) (lf 4362575901)) (node (lf 1925349) (lf 1098963530625744908) (lf 1925349) (lf 1925349))) (node (node (lf 81604190059559036492267526) (lf 3506559) (lf 1044925280483213348) (lf 81604190059559036492267526)) (node (lf 1044928033423917192) (lf 7822239221555506102288) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1646665) (lf 810742499382820908) (lf 1646665) (lf 1646665)) (node (lf 15638241481) (lf 16510050422) (lf 15638241481) (lf 15638241481))) (node (node (lf 99516071190675) (lf 86865915412510) (lf 99516071190675) (lf 99516071190675)) (node (lf 131404458762415) (lf 810731504266543128) (lf 131404458762415) (lf 131404458762415)) (node (lf 12322848423588385046542) (lf 98961147297844) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 69826975260759) (lf 1098992668690514000) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 10000343173) (lf 3260711) (lf 1062926485121859596) (lf 10000343173)) (node (lf 1269907) (lf 10939531328) (lf 1269907) (lf 1269907)) (node (lf 93696104730989123407855654) (lf 900805692481929244) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104576584825608356753915930) (lf 14227865684) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 7379454317793297612932) (lf 3293529) (lf 127555160834096) (lf 7379454317793297612932)) (node (lf 127005338443943) (lf 7822122127965194256400) (lf 127005338443943) (lf 127005338443943)) (node (lf 4228309023) (lf 774711499985092648) (lf 4228309023) (lf 4228309023)) (node (lf 7047258149) (lf 1098963530759962638) (lf 7047258149) (lf 7047258149))) (node (node (lf 26939175854093) (lf 954842291477438480) (lf 1098969576328855590) (lf 26939175854093)) (node (lf 33538393350181) (lf 117657408552976) (lf 33538393350181) (lf 33538393350181)) (node (lf 57729259970569) (lf 963864884029259820) (lf 57729259970569) (lf 57729259970569)) (node (lf 1639370194860736556) (lf 91269867438118) (lf 1639370194860736556) (lf 1639370194860736556))) (node (node (lf 7822230220957885309074) (lf 819747502097350696) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 35737416622097) (lf 7896107267041817853976) (lf 35737416622097) (lf 35737416622097)) (node (lf 1728595) (lf 117659824472116) (lf 1728595) (lf 1728595)) (node (lf 16510779624) (lf 78074452492296) (lf 16510779624) (lf 16510779624)))) (node (node (node (lf 2617368583) (lf 3391797) (lf 82473304375316) (lf 2617368583)) (node (lf 52228882882575) (lf 10939777100) (lf 52228882882575) (lf 52228882882575)) (node (lf 35737953558553) (lf 10470015004) (lf 35737953558553) (lf 35737953558553)) (node (lf 6241820749) (lf 698136016694919176) (lf 6241820749) (lf 6241820749))) (node (node (lf 24740957921293) (lf 3195235) (lf 130855037943876) (lf 24740957921293)) (node (lf 57727112241189) (lf 6715371526736136437776) (lf 57727112241189) (lf 57727112241189)) (node (lf 581699) (lf 819747499614322728) (lf 581699) (lf 581699)) (node (lf 15369543845) (lf 792718756635082774) (lf 15369543845) (lf 15369543845))) (node (node (lf 97316511015049) (lf 107212584779800) (lf 1098975073886994480) (lf 97316511015049)) (node (lf 130303739125901) (lf 711652308303462424) (lf 130303739125901) (lf 130303739125901)) (node (lf 936859236700815496) (lf 7822239238048180518958) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1990771) (lf 1062946279485440048) (lf 1990771) (lf 1990771))) (node (node (lf 87421443301523) (lf 878301994438541356) (lf 87421443301523) (lf 87421443301523)) (node (lf 3557187603) (lf 6715326497336932417564) (lf 3557187603) (lf 3557187603)) (node (lf 102762974726248130400632900) (lf 100064014467126) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3260675) (lf 6125057697579801018376) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293453) (lf 936823494652919816) (lf 77978150488493595035746308)) (node (lf 1253401) (lf 11678277678) (lf 1253401) (lf 1253401)) (node (lf 93091568025198314593337380) (lf 7895981168451274506268) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 47834326425623) (lf 116554675683392) (lf 47834326425623) (lf 47834326425623))) (node (node (lf 22541666230281) (lf 3178821) (lf 6494001593950499291158) (lf 22541666230281)) (node (lf 29140078370853) (lf 8456503363) (lf 29140078370853) (lf 29140078370853)) (node (lf 1548459) (lf 819741997895434270) (lf 1548459) (lf 1548459)) (node (lf 12986944728738600517712) (lf 10403020812) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 774704907479523466) (lf 3252619) (lf 135255768875116) (lf 774704907479523466)) (node (lf 92919941079177) (lf 7822203192758487072784) (lf 92919941079177) (lf 92919941079177)) (node (lf 8412670170696942895236) (lf 7379481350381815316524) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577781927) (lf 13959913552) (lf 16577781927) (lf 16577781927))) (node (node (lf 14161207443) (lf 954870333855924252) (lf 14161207443) (lf 14161207443)) (node (lf 61026049810471) (lf 7895981166252251250712) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344827939109294114897932) (lf 954858786970566702) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16443662517) (lf 1107993270875504708) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 1089541) (lf 3473695) (lf 108861046964236) (lf 1089541)) (node (lf 84122707067016) (lf 98966986276916) (lf 84122707067016) (lf 84122707067016)) (node (lf 31339772796967) (lf 810733703289798684) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332287348761) (lf 963886874261880908) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 92918464454789) (lf 3457359) (lf 107763280150566) (lf 92918464454789)) (node (lf 6641602578041397330052) (lf 7895891089861657165840) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12685058221) (lf 10603823134) (lf 12685058221) (lf 12685058221)) (node (lf 1925351) (lf 10403037198) (lf 1925351) (lf 1925351))) (node (node (lf 96216999387271) (lf 878285499884830736) (lf 1071946878650351652) (lf 96216999387271)) (node (lf 3154485291) (lf 954842291477413904) (lf 3154485291) (lf 3154485291)) (node (lf 40136939708425) (lf 7896026213243641315372) (lf 40136939708425) (lf 40136939708425)) (node (lf 1049465172316979368) (lf 90170355810340) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 86321931657349) (lf 86867861594142) (lf 86321931657349) (lf 86321931657349)) (node (lf 131403384938639) (lf 7896026202248525037592) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510223437) (lf 98964502741044) (lf 6510223437) (lf 6510223437)) (node (lf 69826975031351) (lf 135250333057112) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 11074117765) (lf 3375405) (lf 108861181181966) (lf 11074117765)) (node (lf 10478164980977407000588) (lf 1597504) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 105015642742935) (lf 85768350040092) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810587) (lf 14362329174) (lf 1810587) (lf 1810587))) (node (node (lf 1006739467) (lf 3473755) (lf 13153894456) (lf 1006739467)) (node (lf 100617059360903) (lf 6346391609265000529936) (lf 100617059360903) (lf 100617059360903)) (node (lf 8523341855) (lf 7379481348182792060968) (lf 8523341855) (lf 8523341855)) (node (lf 7852564549) (lf 747682760227078164) (lf 7852564549) (lf 7852564549))) (node (node (lf 44533509398543) (lf 10939924496) (lf 96762929283120) (lf 44533509398543)) (node (lf 33538124849165) (lf 6346382606463792283672) (lf 33538124849165) (lf 33538124849165)) (node (lf 57730333745161) (lf 7896161321232462676012) (lf 57730333745161) (lf 57730333745161)) (node (lf 130307833233580) (lf 91269867700262) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1237015) (lf 107213658619944) (lf 1237015) (lf 1237015)) (node (lf 35737416572945) (lf 10201169944) (lf 35737416572945) (lf 35737416572945)) (node (lf 14430150867) (lf 900819985864589366) (lf 14430150867) (lf 14430150867)) (node (lf 2007277) (lf 6493920521460625080328) (lf 2007277) (lf 2007277)))) (node (node (node (lf 9597689991) (lf 3178809) (lf 9932570644) (lf 9597689991)) (node (lf 105014031999119) (lf 116554675683395) (lf 105014031999119) (lf 105014031999119)) (node (lf 31339638497305) (lf 756691603917439006) (lf 31339638497305) (lf 31339638497305)) (node (lf 14832803997) (lf 738675560167014408) (lf 14832803997) (lf 14832803997))) (node (node (lf 42333143932933) (lf 3228009) (lf 127556637229126) (lf 42333143932933)) (node (lf 31338833174537) (lf 92368640737296) (lf 31338833174537) (lf 31338833174537)) (node (lf 1630403) (lf 900812289551695912) (lf 1630403) (lf 1630403)) (node (lf 7047274567) (lf 936833944711200790) (lf 7047274567) (lf 7047274567))) (node (node (lf 114908697043081) (lf 10200834072) (lf 1044949469739221048) (lf 114908697043081)) (node (lf 130304007577741) (lf 86871619387416) (lf 130304007577741) (lf 130304007577741)) (node (lf 1044949476249731208) (lf 819750798149206062) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7986896979) (lf 1107982275759226928) (lf 7986896979) (lf 7986896979))) (node (node (lf 100615985504407) (lf 94563100622883) (lf 100615985504407) (lf 100615985504407)) (node (lf 12282405043) (lf 86871887822876) (lf 12282405043) (lf 12282405043)) (node (lf 117112149942421) (lf 954863185017077814) (lf 117112149942421) (lf 117112149942421)) (node (lf 3350935) (lf 8560027915313891016712) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3522835) (lf 7674728314962298044424) (lf 1335429)) (node (lf 31337759301641) (lf 819754099167117364) (lf 31337759301641) (lf 31337759301641)) (node (lf 134702322573477) (lf 6715398554930970476572) (lf 134702322573477) (lf 134702322573477)) (node (lf 103366625961301253300994070) (lf 14362001472) (lf 103366625961301253300994070) (lf 103366625961301253300994070))) (node (node (lf 79791760533807327459983364) (lf 3293509) (lf 91270471270436) (lf 79791760533807327459983364)) (node (lf 88255274378863047984037892) (lf 1597566) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1564827) (lf 100066161770526) (lf 1564827) (lf 1564827)) (node (lf 1585320401323098192) (lf 85221546852364) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 25840603766799) (lf 3187075) (lf 747687701855387684) (lf 25840603766799)) (node (lf 128104447402121) (lf 810727102059282448) (lf 128104447402121) (lf 128104447402121)) (node (lf 98531217821732469624815622) (lf 95669054717996) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1621353597059760200) (lf 1007704) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 15944596496403) (lf 10469531676) (lf 15944596496403) (lf 15944596496403)) (node (lf 91277957943850287122169894) (lf 783709903146827800) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5436399631) (lf 11677728814) (lf 5436399631) (lf 5436399631)) (node (lf 2007253) (lf 1062958374113345606) (lf 2007253) (lf 2007253)))) (node (node (node (lf 4630585349) (lf 3195173) (lf 130851279847436) (lf 4630585349)) (node (lf 10268868744) (lf 954863182198366262) (lf 10268868744) (lf 10268868744)) (node (lf 65424767508519) (lf 819740900531290140) (lf 65424767508519) (lf 65424767508519)) (node (lf 48933972287513) (lf 117654187327564) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 110512261111941) (lf 3473749) (lf 127554489745446) (lf 110512261111941)) (node (lf 8412526040113556504708) (lf 6198808649475800924176) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1548461) (lf 117658348077086) (lf 1548461) (lf 1548461)) (node (lf 1990891) (lf 85221681070094) (lf 1990891) (lf 1990891))) (node (node (lf 6420178585566483398790) (lf 878296495001272336) (lf 9076590809066900946982) (lf 6420178585566483398790)) (node (lf 11745452171) (lf 7822320286348798918672) (lf 11745452171) (lf 11745452171)) (node (lf 57730333745223) (lf 954857684640202796) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906726091) (lf 90168208588836) (lf 15906726091) (lf 15906726091))) (node (node (lf 117108257235077) (lf 107212987940894) (lf 117108257235077) (lf 117108257235077)) (node (lf 8781505959783715651726) (lf 900803493190172696) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 53331750395977) (lf 954862082686812212) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577781975) (lf 1108013062084804712) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 13221798021) (lf 3359023) (lf 134149948997646) (lf 13221798021)) (node (lf 103914386137229) (lf 963880284506996808) (lf 103914386137229) (lf 103914386137229)) (node (lf 1107989974220161174) (lf 954848889352650780) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1728715) (lf 90170356359204) (lf 1728715) (lf 1728715))) (node (node (lf 9597722763) (lf 3375457) (lf 15838576696) (lf 9597722763)) (node (lf 8486322024707362447522) (lf 711647910256951312) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 105015575691422) (lf 783718700582027304) (lf 105015575691422) (lf 105015575691422)) (node (lf 16443580645) (lf 891797948303196180) (lf 16443580645) (lf 16443580645))) (node (node (lf 44533509398537) (lf 878294296514854936) (lf 7305793455477668479024) (lf 44533509398537)) (node (lf 90673421238059478307651620) (lf 702645109048705048) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 128107132035271) (lf 963864886713696300) (lf 128107132035271) (lf 128107132035271)) (node (lf 69826438291503) (lf 1098969578946330662) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 47830836387863) (lf 11275624488) (lf 47830836387863) (lf 47830836387863)) (node (lf 97318524526737) (lf 954846692342661144) (lf 97318524526737) (lf 97318524526737)) (node (lf 14430134419) (lf 12214337590) (lf 14430134419) (lf 14430134419)) (node (lf 14093884496544902398014) (lf 96766150443016) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 10134610055) (lf 3391803) (lf 135249863294996) (lf 10134610055)) (node (lf 999903581552459926) (lf 116556688949315) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 499763) (lf 774706001621647390) (lf 499763) (lf 499763)) (node (lf 794719) (lf 882790748243132424) (lf 794719) (lf 794719))) (node (node (lf 81000834017446539126980612) (lf 3195245) (lf 13959364688) (lf 81000834017446539126980612)) (node (lf 26940786647049) (lf 6715389541134645952528) (lf 26940786647049) (lf 26940786647049)) (node (lf 46734412161093) (lf 92365419806760) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449927719) (lf 1107970730551590934) (lf 7449927719) (lf 7449927719))) (node (node (lf 936828446616682632) (lf 107212585287704) (lf 936856480538820676) (lf 936828446616682632)) (node (lf 8707709976289488486564) (lf 6715371531134182948888) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15772246155) (lf 95663954591790) (lf 15772246155) (lf 15772246155)) (node (lf 16443662515) (lf 10402594872) (lf 16443662515) (lf 16443662515))) (node (node (lf 118209782161559) (lf 11544059948) (lf 118209782161559) (lf 118209782161559)) (node (lf 16308953267) (lf 756690503600504860) (lf 16308953267) (lf 16308953267)) (node (lf 1098999269653364932) (lf 100064014630966) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3547567) (lf 7231871349203642138632) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335431) (lf 3375389) (lf 78074720927756) (lf 1335431)) (node (lf 48929945329673) (lf 98961147322420) (lf 48929945329673) (lf 48929945329673)) (node (lf 134702322458773) (lf 7895990175650529263644) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108007568553951430) (lf 1032256) (lf 1108007568553951430) (lf 1108007568553951430))) (node (node (lf 79791760605869320014209028) (lf 3260743) (lf 114360215797796) (lf 79791760605869320014209028)) (node (lf 95119098552453) (lf 6346364587667236257808) (lf 95119098552453) (lf 95119098552453)) (node (lf 855787295240175770) (lf 954849988058808350) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 827427) (lf 85221547114508) (lf 827427) (lf 827427))) (node (node (lf 2080497675) (lf 3383707) (lf 9002758795676143108132) (lf 2080497675)) (node (lf 128104984289417) (lf 810727106220032016) (lf 128104984289417) (lf 128104984289417)) (node (lf 963880284776317062) (lf 810742496027377708) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1621353597059530792) (lf 15973179502) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 46731190542357) (lf 774708756708950046) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015240155303) (lf 783709906502271000) (lf 105015240155303) (lf 105015240155303)) (node (lf 7449862215) (lf 819754093328646196) (lf 7449862215) (lf 7449862215)) (node (lf 16443547861) (lf 114359611883600) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 2483200005) (lf 3326245) (lf 7674638245168773726220) (lf 2483200005)) (node (lf 221203) (lf 12215148598) (lf 221203) (lf 221203)) (node (lf 65424633258007) (lf 954848888547180572) (lf 65424633258007) (lf 65424633258007)) (node (lf 778333) (lf 8456503372) (lf 778333) (lf 778333))) (node (node (lf 110512261243017) (lf 3490135) (lf 11811618864) (lf 110512261243017)) (node (lf 88859811084653856798556166) (lf 6715317483540607893520) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4362592303) (lf 10604232734) (lf 4362592303) (lf 4362592303)) (node (lf 8929278100447367282850) (lf 85221681332238) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 783713206245908614) (lf 107212047908880) (lf 1044926379994841126) (lf 783713206245908614)) (node (lf 26941055131685) (lf 9664299024) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729796874309) (lf 900814488574951468) (lf 57729796874309) (lf 57729796874309)) (node (lf 1941613) (lf 1098968479434702884) (lf 1941613) (lf 1941613))) (node (node (lf 117110136348821) (lf 878297596123529256) (lf 117110136348821) (lf 117110136348821)) (node (lf 35737416622125) (lf 83569326686232) (lf 35737416622125) (lf 35737416622125)) (node (lf 14027391120) (lf 7896161325630509187124) (lf 14027391120) (lf 14027391120)) (node (lf 2023669) (lf 5239505895649074839560) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1543577607) (lf 3244337) (lf 7674638246268285353998) (lf 1543577607)) (node (lf 990895282651873420) (lf 6443073603) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 35737953558581) (lf 117658213859356) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810525) (lf 114359612170320) (lf 1810525) (lf 1810525))) (node (node (lf 7453250302387237781643) (lf 3490145) (lf 108864805060676) (lf 7453250302387237781643)) (node (lf 1384489) (lf 86871082516496) (lf 1384489) (lf 1384489)) (node (lf 1441187619047702576) (lf 7379517376979811090472) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15906676933) (lf 1071941933398343700) (lf 15906676933) (lf 15906676933))) (node (node (lf 10035389090457605734408) (lf 810737553325326360) (lf 936845485422542896) (lf 10035389090457605734408)) (node (lf 97318390292645) (lf 702645113209454616) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912455598217) (lf 7822230230848925761582) (lf 114912455598217) (lf 114912455598217)) (node (lf 131407344877742) (lf 891809493645049904) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 47832446984211) (lf 810742501865848876) (lf 47832446984211) (lf 47832446984211)) (node (lf 97318457376912) (lf 10201333784) (lf 97318457376912) (lf 97318457376912)) (node (lf 64327403610181) (lf 954863182198439990) (lf 64327403610181) (lf 64327403610181)) (node (lf 3187075) (lf 114358336749576) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355901063) (lf 3350935) (lf 91269531746326) (lf 13355901063)) (node (lf 303139) (lf 14362001475) (lf 303139) (lf 303139)) (node (lf 516147) (lf 774706005782396958) (lf 516147) (lf 516147)) (node (lf 8523604055) (lf 1044920334828765192) (lf 8523604055) (lf 8523604055))) (node (node (lf 95118293049483) (lf 3244399) (lf 135253889826896) (lf 95118293049483)) (node (lf 57727112224777) (lf 7822194185559232315408) (lf 57727112224777) (lf 57727112224777)) (node (lf 97926090784102505085681668) (lf 963862685677174824) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040927463) (lf 11812167728) (lf 16040927463) (lf 16040927463))) (node (node (lf 1204243) (lf 878296495806578716) (lf 936857580050448454) (lf 1204243)) (node (lf 8707709976289488437388) (lf 7895963151853741735960) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59928820162629) (lf 954858784151928878) (lf 59928820162629) (lf 59928820162629)) (node (lf 64329148440629) (lf 891820488761327684) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 100615985488007) (lf 878301994572759086) (lf 100615985488007) (lf 100615985488007)) (node (lf 31339638579221) (lf 92369446043676) (lf 31339638579221) (lf 31339638579221)) (node (lf 9003002017000365523092) (lf 13422362688) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3260681) (lf 9002758780282980319240) (lf 3260681) (lf 3260681)))))) (node (node (node (node (node (lf 90119) (lf 3522827) (lf 792708307113869320) (lf 90119)) (node (lf 7895918115861830975622) (lf 107214061273134) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 64325255864341) (lf 774704902110019612) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426915254343) (lf 622656) (lf 65426915254343) (lf 65426915254343))) (node (node (lf 22541129293831) (lf 3506497) (lf 10067050518) (lf 22541129293831)) (node (lf 1400995) (lf 786499) (lf 1400995) (lf 1400995)) (node (lf 94905178124558540946620442) (lf 6715425577628246376478) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 14967038111) (lf 698136016963354636) (lf 14967038111) (lf 14967038111))) (node (node (lf 6346382602072256233604) (lf 3309941) (lf 130857453863016) (lf 6346382602072256233604)) (node (lf 89462576903014139050622984) (lf 783705504295010320) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1026937276696404162) (lf 6641611587432091074604) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16040911047) (lf 13154345028) (lf 16040911047) (lf 16040911047))) (node (node (lf 12013707411) (lf 89620667170844) (lf 1108016358136594520) (lf 12013707411)) (node (lf 61026184060967) (lf 774702703086764056) (lf 61026184060967) (lf 61026184060967)) (node (lf 100344237589254090412032012) (lf 7896161322331974303790) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1675403389523623988) (lf 1062957274601717828) (lf 1675403389523623988) (lf 1675403389523623988)))) (node (node (node (lf 1335443) (lf 3522845) (lf 91268860657676) (lf 1335443)) (node (lf 10330573028832560971784) (lf 12080930868) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 9002857884217955877012) (lf 7822230220953321111580) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287348821) (lf 954873080621727816) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 110511187370119) (lf 3457357) (lf 135250937036836) (lf 110511187370119)) (node (lf 125906229502117) (lf 7379382255796850196496) (lf 125906229502117) (lf 125906229502117)) (node (lf 4094074925) (lf 109961766567966) (lf 4094074925) (lf 4094074925)) (node (lf 1990885) (lf 1107970729880502284) (lf 1990885) (lf 1990885))) (node (node (lf 87420906365067) (lf 3539327) (lf 1098968476816965668) (lf 87420906365067)) (node (lf 1044931881915957384) (lf 100065222246416) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 44535120453701) (lf 819749694476828716) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638241449) (lf 16509788278) (lf 15638241449) (lf 15638241449))) (node (node (lf 117108257235091) (lf 86866519416862) (lf 117108257235091) (lf 117108257235091)) (node (lf 131403519221903) (lf 819738699360550936) (lf 131403519221903) (lf 131403519221903)) (node (lf 12322920488879407054862) (lf 954862082686713908) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 69826975260727) (lf 127553751547992) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 11074084997) (lf 3309863) (lf 82472901722126) (lf 11074084997)) (node (lf 1269899) (lf 524323) (lf 1269899) (lf 1269899)) (node (lf 93696104730989123407855638) (lf 109961632350236) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827037) (lf 116556689047636) (lf 1827037) (lf 1827037))) (node (node (lf 7379454317793767399558) (lf 3359067) (lf 130853695766576) (lf 7379454317793767399558)) (node (lf 100616656707719) (lf 85771570872336) (lf 100616656707719) (lf 100616656707719)) (node (lf 8523341879) (lf 7895981175048344272936) (lf 8523341879) (lf 8523341879)) (node (lf 7852630117) (lf 1107970730014720014) (lf 7852630117) (lf 7852630117))) (node (node (lf 44531361898509) (lf 963849490866397200) (lf 882802288551723056) (lf 44531361898509)) (node (lf 26941055082509) (lf 9664462864) (lf 26941055082509) (lf 26941055082509)) (node (lf 57730333810761) (lf 94564443062316) (lf 57730333810761) (lf 57730333810761)) (node (lf 1639370194458083372) (lf 882796796832153638) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 7822230218758660702340) (lf 878301994170105896) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35737416605737) (lf 900803496814116888) (lf 35737416605737) (lf 35737416605737)) (node (lf 5839167571) (lf 963869284760207412) (lf 5839167571) (lf 5839167571)) (node (lf 1040507) (lf 6493893499862860808200) (lf 1040507) (lf 1040507)))) (node (node (node (lf 2617434119) (lf 3424565) (lf 6493929535256949604372) (lf 2617434119)) (node (lf 10551960965571011592206) (lf 8456339523) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 31339772715033) (lf 6346436652957855711262) (lf 31339772715033) (lf 31339772715033)) (node (lf 6241820701) (lf 698139315229851656) (lf 6241820701) (lf 6241820701))) (node (node (lf 42333143965709) (lf 3309923) (lf 134153572876356) (lf 42333143965709)) (node (lf 31339370061863) (lf 7379454313390888255504) (lf 31339370061863) (lf 31339370061863)) (node (lf 614467) (lf 92364077531176) (lf 614467) (lf 614467)) (node (lf 1892455) (lf 85222217941014) (lf 1892455) (lf 1892455))) (node (node (lf 114908697059465) (lf 83567984533528) (lf 1107982273275953200) (lf 114908697059465)) (node (lf 103915728511141) (lf 711652309108768792) (lf 103915728511141) (lf 103915728511141)) (node (lf 8560226109437932765320) (lf 7896026214343152943150) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7986913395) (lf 1071953475719790619) (lf 7986913395) (lf 7986913395))) (node (node (lf 100615582834835) (lf 94568939257900) (lf 100615582834835) (lf 100615582834835)) (node (lf 7717953587) (lf 711654507326717980) (lf 7717953587) (lf 7717953587)) (node (lf 102762089264516544363790356) (lf 7896161326730020814902) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 3285391) (lf 738665109437841416) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1106053) (lf 3162383) (lf 74772696727560) (lf 1106053)) (node (lf 13745439023113) (lf 11677491246) (lf 13745439023113) (lf 13745439023113)) (node (lf 93091568025198314593337364) (lf 774704904257503260) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 52232641372183) (lf 14227767360) (lf 52232641372183) (lf 52232641372183))) (node (node (lf 40133852274697) (lf 3195205) (lf 792716001547780118) (lf 40133852274697)) (node (lf 55528894308389) (lf 1032227) (lf 55528894308389) (lf 55528894308389)) (node (lf 1548443) (lf 819741998700740638) (lf 1548443) (lf 1548443)) (node (lf 1585320401457348696) (lf 738675560435449868) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 774704907278172292) (lf 3277175) (lf 134156391448686) (lf 774704907278172292)) (node (lf 128104447402149) (lf 7895990169053459496976) (lf 128104447402149) (lf 128104447402149)) (node (lf 1026937276495052932) (lf 783720898263105580) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15503777959) (lf 13959651408) (lf 15503777959) (lf 15503777959))) (node (node (lf 14161436819) (lf 963877533110681628) (lf 14161436819) (lf 14161436819)) (node (lf 61026049810447) (lf 94568200896536) (lf 61026049810447) (lf 61026049810447)) (node (lf 5436432455) (lf 963865984212058158) (lf 5436432455) (lf 5436432455)) (node (lf 16443662549) (lf 936857584546742342) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 872488965) (lf 3490079) (lf 114358605185036) (lf 872488965)) (node (lf 10268885140) (lf 100066497396790) (lf 10268885140) (lf 10268885140)) (node (lf 65424767508531) (lf 819740898383806492) (lf 65424767508531) (lf 65424767508531)) (node (lf 48934106505241) (lf 116554675683404) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 110510650499205) (lf 3375445) (lf 108862791794726) (lf 110510650499205)) (node (lf 8412526040113757855906) (lf 83572547584016) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12685058205) (lf 86869874933790) (lf 12685058205) (lf 12685058205)) (node (lf 1990887) (lf 738675560569667598) (lf 1990887) (lf 1990887))) (node (node (lf 96217938927759) (lf 878287698908119056) (lf 792724797640802342) (lf 96217938927759)) (node (lf 11745468587) (lf 9664200720) (lf 11745468587) (lf 11745468587)) (node (lf 48933703852103) (lf 100067101294636) (lf 48933703852103) (lf 48933703852103)) (node (lf 1925227) (lf 882795697320525860) (lf 1925227) (lf 1925227))) (node (node (lf 99516339658901) (lf 10940039198) (lf 99516339658901) (lf 99516339658901)) (node (lf 7010555477762724118670) (lf 819738701508034584) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5436448785) (lf 900818886621462580) (lf 5436448785) (lf 5436448785)) (node (lf 13798700558169410289718) (lf 1062977065811017832) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 13221601413) (lf 3391789) (lf 114358739402766) (lf 13221601413)) (node (lf 10478164998020038606868) (lf 109956263641123) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 135801968320663) (lf 10469605404) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827027) (lf 1032288) (lf 1827027) (lf 1827027))) (node (node (lf 2885787659) (lf 3490139) (lf 13288128568) (lf 2885787659)) (node (lf 127005875364007) (lf 6420178585559972954128) (lf 127005875364007) (lf 127005875364007)) (node (lf 12819292335) (lf 783718699239850024) (lf 12819292335) (lf 12819292335)) (node (lf 7852564517) (lf 792718756500865044) (lf 7852564517) (lf 7852564517))) (node (node (lf 26939175837705) (lf 9664225296) (lf 1044931877552980016) (lf 26939175837705)) (node (lf 59927477723173) (lf 6420169582758764707864) (lf 59927477723173) (lf 59927477723173)) (node (lf 114912455614661) (lf 116559775957036) (lf 114912455614661) (lf 114912455614661)) (node (lf 1957999) (lf 1044926383417786406) (lf 1957999) (lf 1957999))) (node (node (lf 17044108140563) (lf 954870334661230632) (lf 17044108140563) (lf 17044108140563)) (node (lf 11215841098488869093392) (lf 83571340050456) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16309199059) (lf 100060658925622) (lf 16309199059) (lf 16309199059)) (node (lf 1941725) (lf 6493929528659879837704) (lf 1941725) (lf 1941725)))) (node (node (node (lf 10134560903) (lf 3211577) (lf 114359142055956) (lf 10134560903)) (node (lf 122606218043535) (lf 14228414548) (lf 122606218043535) (lf 122606218043535)) (node (lf 35737953443865) (lf 92369580261406) (lf 35737953443865) (lf 35737953443865)) (node (lf 1810589) (lf 747682759421771784) (lf 1810589) (lf 1810589))) (node (node (lf 42334217805837) (lf 3309929) (lf 130855172161606) (lf 42334217805837)) (node (lf 57728185999399) (lf 756683910691487760) (lf 57728185999399) (lf 57728185999399)) (node (lf 1663171) (lf 7896107275837910876200) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 85222218203158) (lf 7047274535) (lf 7047274535))) (node (node (lf 114910844559501) (lf 10939990040) (lf 129749620555832) (lf 114910844559501)) (node (lf 130304812884133) (lf 711652312464211992) (lf 130304812884133) (lf 130304812884133)) (node (lf 630859) (lf 95662612414510) (lf 630859) (lf 630859)) (node (lf 7986896947) (lf 107762541953080) (lf 7986896947) (lf 7986896947))) (node (node (lf 118208171548823) (lf 94568939356204) (lf 118208171548823) (lf 118208171548823)) (node (lf 12148170899) (lf 711654511487467548) (lf 12148170899) (lf 12148170899)) (node (lf 134705007206597) (lf 117659958689846) (lf 134705007206597) (lf 134705007206597)) (node (lf 3449251) (lf 9002749773083725561864) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1597573) (lf 3162391) (lf 7674737322161552801800) (lf 1597573)) (node (lf 48929945346057) (lf 819754092724666420) (lf 48929945346057) (lf 48929945346057)) (node (lf 134702322573461) (lf 783712101364776988) (lf 134702322573461) (lf 134702322573461)) (node (lf 103367511432038939215151126) (lf 117656200593472) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 79791760605864921497911300) (lf 3342661) (lf 96768029491236) (lf 79791760605864921497911300)) (node (lf 88255274414891845003001860) (lf 5756068777307456864272) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1466539) (lf 819742002056183838) (lf 1466539) (lf 1466539)) (node (lf 843877) (lf 882790748511567884) (lf 843877) (lf 843877))) (node (node (lf 2080514063) (lf 3219847) (lf 7231871364596804927524) (lf 2080514063)) (node (lf 97318121808009) (lf 810727102864588816) (lf 97318121808009) (lf 97318121808009)) (node (lf 127008023060679) (lf 783720901618548780) (lf 127008023060679) (lf 127008023060679)) (node (lf 1621353597059760168) (lf 15570526312) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 29139004465171) (lf 13087506460) (lf 29139004465171) (lf 29139004465171)) (node (lf 91277957943850287122169870) (lf 7822203197156533583896) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7449747471) (lf 95665968119854) (lf 7449747471) (lf 7449747471)) (node (lf 2007221) (lf 1071965573368102982) (lf 2007221) (lf 2007221)))) (node (node (node (lf 1409392645) (lf 3227941) (lf 134149814779916) (lf 1409392645)) (node (lf 1269787) (lf 954870335600754742) (lf 1269787) (lf 1269787)) (node (lf 65424767508503) (lf 100066027552796) (lf 65424767508503) (lf 65424767508503)) (node (lf 53332287234073) (lf 14362001484) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 92919001391241) (lf 3359063) (lf 130853024677926) (lf 92919001391241)) (node (lf 1368103) (lf 6346382602065745772560) (lf 1368103) (lf 1368103)) (node (lf 1548445) (lf 963857190132301854) (lf 1548445) (lf 1548445)) (node (lf 1925315) (lf 882790748645785614) (lf 1925315) (lf 1925315))) (node (node (lf 711647915559436422) (lf 783715955024183312) (lf 882796790993584166) (lf 711647915559436422)) (node (lf 15772016811) (lf 7896107262643771342864) (lf 15772016811) (lf 15772016811)) (node (lf 48933166964745) (lf 963864884029161516) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906726059) (lf 1044925283906158628) (lf 15906726059) (lf 15906726059))) (node (node (lf 117110136316053) (lf 774711505823563816) (lf 117110136316053) (lf 117110136316053)) (node (lf 8781505959783715618958) (lf 83567984508952) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 53331750395921) (lf 963869282075770932) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577781943) (lf 1071986464089030764) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 7231862348606289805445) (lf 3457327) (lf 135249460641806) (lf 7231862348606289805445)) (node (lf 846763051944411276) (lf 116559171977292) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1107986125593821334) (lf 116558702215196) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1728667) (lf 96767426125872) (lf 1728667) (lf 1728667))) (node (node (lf 11476770955) (lf 3408225) (lf 15972810808) (lf 11476770955)) (node (lf 8486285992611741450374) (lf 7379409277394614468624) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11806208975238779568176) (lf 95668786282536) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15638241477) (lf 936833944576983060) (lf 15638241477) (lf 15638241477))) (node (node (lf 10035389073414974177288) (lf 878296495538143256) (lf 882802289893998640) (lf 10035389073414974177288)) (node (lf 90673421184014633310388236) (lf 702645109854011416) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 114912455614601) (lf 11543511084) (lf 114912455614601) (lf 114912455614601)) (node (lf 8523735087) (lf 1107976778201088038) (lf 8523735087) (lf 8523735087))) (node (node (lf 47832447000599) (lf 13087604776) (lf 47832447000599) (lf 47832447000599)) (node (lf 97318524493969) (lf 963853889584152600) (lf 97318524493969) (lf 97318524493969)) (node (lf 1744981) (lf 100064014368822) (lf 1744981) (lf 1744981)) (node (lf 14093884496544365527102) (lf 9127264264) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 11208351879) (lf 3473723) (lf 6494001592850987663380) (lf 11208351879)) (node (lf 999903581552459918) (lf 116561319805012) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 499755) (lf 774706002426953758) (lf 499755) (lf 499755)) (node (lf 8523620447) (lf 891797947497889800) (lf 8523620447) (lf 8523620447))) (node (node (lf 81000834017453136398098436) (lf 3244397) (lf 127557308317776) (lf 81000834017453136398098436)) (node (lf 57727649128485) (lf 774698305040252944) (lf 57727649128485) (lf 57727649128485)) (node (lf 55531042086981) (lf 11274911784) (lf 55531042086981) (lf 55531042086981)) (node (lf 7986798663) (lf 11007123492) (lf 7986798663) (lf 7986798663))) (node (node (lf 7674638247921714299016) (lf 756694358065217564) (lf 8560226106682844512324) (lf 7674638247921714299016)) (node (lf 8707655931444491223180) (lf 756688304577249304) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128656485138570) (lf 11677466670) (lf 128656485138570) (lf 128656485138570)) (node (lf 16309182643) (lf 127553751547960) (lf 16309182643) (lf 16309182643))) (node (node (lf 100615985488019) (lf 13087637548) (lf 100615985488019) (lf 100615985488019)) (node (lf 8929043885775664726162) (lf 756690504405811228) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 990909030104334484) (lf 12214845494) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3178761) (lf 7674593206973476683784) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1597575) (lf 3391773) (lf 6493893502061884063756) (lf 1597575)) (node (lf 48932092846101) (lf 954862082686738484) (lf 48932092846101) (lf 48932092846101)) (node (lf 846776247694688404) (lf 783712103512260636) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 999917328870719638) (lf 13422395464) (lf 999917328870719638) (lf 999917328870719638))) (node (node (lf 84122371432583) (lf 3293511) (lf 11006574628) (lf 84122371432583)) (node (lf 125905692598437) (lf 6420151563962208682000) (lf 125905692598437) (lf 125905692598437)) (node (lf 1548349) (lf 963857187447767070) (lf 1548349) (lf 1548349)) (node (lf 843843) (lf 1044920335097200652) (lf 843843) (lf 843843))) (node (node (lf 3154239499) (lf 3408255) (lf 792723700276658212) (lf 3154239499)) (node (lf 792726454291169416) (lf 819734301314039824) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1035937878814244998) (lf 7822230229749414133804) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1621353596925313064) (lf 15972917358) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 46732801155093) (lf 878296495940796446) (lf 46732801155093) (lf 46732801155093)) (node (lf 97318524477583) (lf 810731500911099928) (lf 97318524477583) (lf 97318524477583)) (node (lf 6375923727) (lf 7822239241346715402292) (lf 6375923727) (lf 6375923727)) (node (lf 16443547829) (lf 1044949473161969744) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 4630683653) (lf 3162407) (lf 936825693676175372) (lf 4630683653)) (node (lf 221195) (lf 13087719478) (lf 221195) (lf 221195)) (node (lf 34638307581975) (lf 963856087936139292) (lf 34638307581975) (lf 34638307581975)) (node (lf 761939) (lf 1032268) (lf 761939) (lf 761939))) (node (node (lf 6198790635083801870468) (lf 3539287) (lf 108863462883376) (lf 6198790635083801870468)) (node (lf 88859811120682653817520134) (lf 702640711002193936) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362592287) (lf 6420241649148895789096) (lf 4362592287) (lf 4362592287)) (node (lf 7315726437) (lf 1044920335231418382) (lf 7315726437) (lf 7315726437))) (node (node (lf 783713206178758790) (lf 79169937760272) (lf 1062940778772758566) (lf 783713206178758790)) (node (lf 26941055131661) (lf 79173293539344) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535120437257) (lf 7896107278036934131756) (lf 44535120437257) (lf 44535120437257)) (node (lf 59930564993069) (lf 1098968477287219236) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 117110136283269) (lf 810740302842593320) (lf 117110136283269) (lf 117110136283269)) (node (lf 26941189365777) (lf 10201071640) (lf 26941189365777) (lf 26941189365777)) (node (lf 1712272) (lf 116560312827956) (lf 1712272) (lf 1712272)) (node (lf 16577896681) (lf 76974940848136) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 2617319431) (lf 3309873) (lf 792711605648752654) (lf 2617319431)) (node (lf 8117414155484147122316) (lf 1335372) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 31339772813353) (lf 963856090620674076) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510321749) (lf 129752774959212) (lf 6510321749) (lf 6510321749))) (node (node (lf 1155085) (lf 3514795) (lf 114362363281476) (lf 1155085)) (node (lf 26940786663461) (lf 711647914417700880) (lf 26940786663461) (lf 26940786663461)) (node (lf 1441187619047669808) (lf 7896026211044618059816) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15906676901) (lf 10403102742) (lf 15906676901) (lf 15906676901))) (node (node (lf 79724190736521) (lf 878300893584719896) (lf 8560226095687728234544) (lf 79724190736521)) (node (lf 130304007577771) (lf 6346391613663047041048) (lf 130304007577771) (lf 130304007577771)) (node (lf 128106595131529) (lf 98967723868206) (lf 128106595131529) (lf 128106595131529)) (node (lf 131407344877742) (lf 936845489918836784) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 47832447049751) (lf 810742495423397932) (lf 47832447049751) (lf 47832447049751)) (node (lf 97318323159184) (lf 10201579544) (lf 97318323159184) (lf 97318323159184)) (node (lf 48933972254741) (lf 963870381587398710) (lf 48933972254741) (lf 48933972254741)) (node (lf 3195139) (lf 9127526408) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13356032135) (lf 3375425) (lf 96767089967126) (lf 13356032135)) (node (lf 319523) (lf 14362894422) (lf 319523) (lf 319523)) (node (lf 516139) (lf 783713201681711134) (lf 516139) (lf 516139)) (node (lf 6376054815) (lf 1062934733338279944) (lf 6376054815) (lf 6376054815))) (node (node (lf 86321394720901) (lf 3285391) (lf 15570108504) (lf 86321394720901)) (node (lf 31339370061833) (lf 94567664025616) (lf 31339370061833) (lf 31339370061833)) (node (lf 97926681079912863791333380) (lf 117659019165736) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577798375) (lf 1269816) (lf 16577798375) (lf 16577798375))) (node (node (lf 1543675923) (lf 783715955829489692) (lf 8560226107782356140102) (lf 1543675923)) (node (lf 1433647) (lf 756688306724732952) (lf 1433647) (lf 1433647)) (node (lf 44535388872717) (lf 963865983540887598) (lf 44535388872717) (lf 44535388872717)) (node (lf 1675403390463279156) (lf 936856485035114564) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 118208171532423) (lf 95668450885678) (lf 118208171532423) (lf 118208171532423)) (node (lf 64324987412517) (lf 756690507761254428) (lf 64324987412517) (lf 64324987412517)) (node (lf 1098999269653250196) (lf 109959619084352) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3293449) (lf 792708304966385672) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 286727) (lf 3195149) (lf 8560081958509419560968) (lf 286727)) (node (lf 7896026202252887867526) (lf 954870335063883822) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 64324987297813) (lf 774704902915325980) (lf 64324987297813) (lf 64324987297813)) (node (lf 48934106488855) (lf 8456339520) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 40133315338247) (lf 3522881) (lf 130851950936086) (lf 40133315338247)) (node (lf 1466531) (lf 1597536) (lf 1466531) (lf 1466531)) (node (lf 1564861) (lf 810734799445983262) (lf 1564861) (lf 1564861)) (node (lf 14967029918) (lf 698139315498287116) (lf 14967029918) (lf 14967029918))) (node (node (lf 702640716170477700) (lf 3162487) (lf 135255500439656) (lf 702640716170477700)) (node (lf 89464347826477860678582308) (lf 7379481334988652527632) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 954873085387358340) (lf 6715398563727063498796) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16040911015) (lf 13288824902) (lf 16040911015) (lf 16040911015))) (node (node (lf 14161191059) (lf 900827138327379996) (lf 14161191059) (lf 14161191059)) (node (lf 61026184060943) (lf 774702703892070424) (lf 61026184060943) (lf 61026184060943)) (node (lf 100344827885064449117683724) (lf 954858784957300782) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 2007283) (lf 1071964473856475204) (lf 2007283) (lf 2007283)))) (node (node (node (lf 1597587) (lf 3359007) (lf 96766418878476) (lf 1597587)) (node (lf 84122774184073) (lf 12080144436) (lf 84122774184073) (lf 84122774184073)) (node (lf 1098981675319459988) (lf 7896017197248293535772) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 48934106603545) (lf 13422559304) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 110512261111943) (lf 3359055) (lf 96768163708966) (lf 110512261111943)) (node (lf 125905692565637) (lf 684626313297985552) (lf 125905692565637) (lf 125905692565637)) (node (lf 4094074909) (lf 954849988058906654) (lf 4094074909) (lf 4094074909)) (node (lf 1876163) (lf 698139315632504846) (lf 1876163) (lf 1876163))) (node (node (lf 96216999387275) (lf 98966985793588) (lf 882795692824231972) (lf 96216999387275)) (node (lf 1044931881915941000) (lf 819734305474789392) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 48933166964805) (lf 819749695282135084) (lf 48933166964805) (lf 48933166964805)) (node (lf 128108474212521) (lf 747687708499165220) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 99516339626131) (lf 954849988058832926) (lf 99516339626131) (lf 99516339626131)) (node (lf 96218744414351) (lf 819738700165857304) (lf 96218744414351) (lf 96218744414351)) (node (lf 1712209) (lf 963869282075672628) (lf 1712209) (lf 1712209)) (node (lf 69826975162455) (lf 130852286480472) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 13221568645) (lf 3326247) (lf 91268994875406) (lf 13221568645)) (node (lf 1286173) (lf 1335360) (lf 1286173) (lf 1286173)) (node (lf 93696104730988573316399126) (lf 900805695837372444) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1810643) (lf 14228111444) (lf 1810643) (lf 1810643))) (node (node (lf 7379454317793767399556) (lf 3391835) (lf 134152230699056) (lf 7379454317793767399556)) (node (lf 127005875314855) (lf 702640715162943504) (lf 127005875314855) (lf 127005875314855)) (node (lf 4228243487) (lf 94569274638376) (lf 4228243487) (lf 4228243487)) (node (lf 7315693637) (lf 10403086356) (lf 7315693637) (lf 7315693637))) (node (node (lf 26939175854089) (lf 89619862126608) (lf 891809487940681776) (lf 26939175854089)) (node (lf 59926672416805) (lf 9664708624) (lf 59926672416805) (lf 59926672416805)) (node (lf 48933703852041) (lf 11543347244) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906726061) (lf 891803996086911014) (lf 15906726061) (lf 15906726061))) (node (node (lf 7822230220957683957892) (lf 92369916002344) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 26941055115281) (lf 954846689524023320) (lf 26941055115281) (lf 26941055115281)) (node (lf 7718215763) (lf 12080382004) (lf 7718215763) (lf 7718215763)) (node (lf 1007731) (lf 7674485120582419595272) (lf 1007731) (lf 1007731)))) (node (node (node (lf 4764917767) (lf 3359031) (lf 91269397528596) (lf 4764917767)) (node (lf 10551960982613777399830) (lf 963886874261880899) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35737953542185) (lf 756691603112132638) (lf 35737953542185) (lf 35737953542185)) (node (lf 6241755165) (lf 698140414741495816) (lf 6241755165) (lf 6241755165))) (node (node (lf 42334217707533) (lf 3178857) (lf 135253084520516) (lf 42334217707533)) (node (lf 26940786663433) (lf 756683907336044560) (lf 26940786663433) (lf 26940786663433)) (node (lf 680003) (lf 92365419708456) (lf 680003) (lf 680003)) (node (lf 7449944167) (lf 882790749182656534) (lf 7449944167) (lf 7449944167))) (node (node (lf 114910844559503) (lf 954870333587488792) (lf 107758045659192) (lf 114910844559503)) (node (lf 97318390243469) (lf 7822131139562495524888) (lf 97318390243469) (lf 97318390243469)) (node (lf 1044945627757707400) (lf 819750796135940142) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7852679251) (lf 1071953478740197424) (lf 7852679251) (lf 7852679251))) (node (node (lf 118207768879251) (lf 900814494413422636) (lf 118207768879251) (lf 118207768879251)) (node (lf 7717937171) (lf 711654508132024348) (lf 7717937171) (lf 7717937171)) (node (lf 102762974726248130400632852) (lf 954863183003811894) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3293443) (lf 7231862342004387381256) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1138821) (lf 3457297) (lf 1044909887320424456) (lf 1138821)) (node (lf 31337759301653) (lf 13087653934) (lf 31337759301653) (lf 31337759301653)) (node (lf 93091568025198314593222676) (lf 94568469331996) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 65426780905495) (lf 116556688949312) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 40134926082057) (lf 3227973) (lf 792716003695263766) (lf 40134926082057)) (node (lf 88253503491431971867082756) (lf 1335422) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1564851) (lf 7822239229252087496734) (lf 1564851) (lf 1564851)) (node (lf 1585320401457348688) (lf 747682759690207244) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 774704907479523460) (lf 3309943) (lf 135255903092846) (lf 774704907479523460)) (node (lf 97318121824393) (lf 95667175669776) (lf 97318121824393) (lf 97318121824393)) (node (lf 1630279) (lf 7822203208151649861676) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 720923) (lf 1908841) (lf 1908841))) (node (node (lf 7748434236364146507923) (lf 85768349966364) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34637770711055) (lf 774702707247513624) (lf 34637770711055) (lf 34637770711055)) (node (lf 7449747531) (lf 117659421818926) (lf 7449747531) (lf 7449747531)) (node (lf 16443662517) (lf 108862053744710) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 1409359877) (lf 3522847) (lf 9395961868) (lf 1409359877)) (node (lf 84122707067016) (lf 100060054945846) (lf 84122707067016) (lf 84122707067016)) (node (lf 34638441930791) (lf 819740899189112860) (lf 34638441930791) (lf 34638441930791)) (node (lf 53332287332425) (lf 14227767372) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 92919001325701) (lf 3391829) (lf 114360350015526) (lf 92919001325701)) (node (lf 8412490009117514285188) (lf 684626316653428752) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1548469) (lf 116558836432926) (lf 1548469) (lf 1548469)) (node (lf 1892547) (lf 747682759824424974) (lf 1892547) (lf 1892547))) (node (node (lf 96217938911371) (lf 774708755769425936) (lf 792724799788285990) (lf 96217938911371)) (node (lf 11611234443) (lf 79173293441040) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874311) (lf 819749698637578284) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449976939) (lf 891802896575283236) (lf 7449976939) (lf 7449976939))) (node (node (lf 117108525703317) (lf 10603749406) (lf 117108525703317) (lf 117108525703317)) (node (lf 8781505959783715651750) (lf 100065759117336) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6510223433) (lf 7896107282434980642868) (lf 6510223433) (lf 6510223433)) (node (lf 16577880279) (lf 1071984265065775208) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 11074183301) (lf 3457325) (lf 9530179598) (lf 11074183301)) (node (lf 10478164998020038606860) (lf 109964249628744) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 855784546461073558) (lf 85770363306012) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1827019) (lf 85221278965768) (lf 1827019) (lf 1827019))) (node (node (lf 5033271307) (lf 3539291) (lf 13959299128) (lf 5033271307)) (node (lf 127005338427527) (lf 6641539514444890226704) (lf 127005338427527) (lf 127005338427527)) (node (lf 12819292319) (lf 7822203205952626606120) (lf 12819292319) (lf 12819292319)) (node (lf 6778560549) (lf 85222083723284) (lf 6778560549) (lf 6778560549))) (node (node (lf 44531361882121) (lf 13087408144) (lf 1098975073886732336) (lf 44531361882121)) (node (lf 59926403915789) (lf 6641530511643681980440) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595147973) (lf 954857687458938924) (lf 128106595147973) (lf 128106595147973)) (node (lf 8523735147) (lf 1062940781927301158) (lf 8523735147) (lf 8523735147))) (node (node (lf 17044108140551) (lf 963877533915988008) (lf 17044108140551) (lf 17044108140551)) (node (lf 11215908654132681342992) (lf 7896161310237346398232) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14295916691) (lf 954863182198341686) (lf 14295916691) (lf 14295916691)) (node (lf 134156258083004) (lf 90169080578056) (lf 134156258083004) (lf 134156258083004)))) (node (node (node (lf 11208302727) (lf 3277113) (lf 9932832788) (lf 11208302727)) (node (lf 855771350710796430) (lf 14227767363) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 11511025036863824265240) (lf 756691607272882206) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1826911) (lf 792718755695558664) (lf 1826911) (lf 1826911))) (node (node (lf 80999653353768227677749252) (lf 3342697) (lf 134153707094086) (lf 80999653353768227677749252)) (node (lf 57727112241161) (lf 6420241635954756255760) (lf 57727112241161) (lf 57727112241161)) (node (lf 1728707) (lf 109962437656616) (lf 1728707) (lf 1728707)) (node (lf 7986864231) (lf 1044920335768289302) (lf 7986864231) (lf 7986864231))) (node (node (lf 114910844559497) (lf 10201096216) (lf 130849266401336) (lf 114910844559497)) (node (lf 130303739076749) (lf 6346436649659320827928) (lf 130303739076749) (lf 130303739076749)) (node (lf 5167996939) (lf 954858784151830574) (lf 5167996939) (lf 5167996939)) (node (lf 111830139851395719213236274) (lf 108862053597240) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 100615582834823) (lf 107213927055404) (lf 100615582834823) (lf 100615582834823)) (node (lf 16308936883) (lf 6346436651858344083484) (lf 16308936883) (lf 16308936883)) (node (lf 121510330671253) (lf 963870384271835190) (lf 121510330671253) (lf 121510330671253)) (node (lf 3482023) (lf 6494001586253917896712) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138823) (lf 3277079) (lf 936823495189987336) (lf 1138823)) (node (lf 48932092846103) (lf 878301994975412276) (lf 48932092846103) (lf 48932092846103)) (node (lf 103915996881045) (lf 783712102170083356) (lf 103915996881045) (lf 103915996881045)) (node (lf 122609976533143) (lf 786496) (lf 122609976533143) (lf 122609976533143))) (node (node (lf 79791760605869319544422404) (lf 3162439) (lf 11006312484) (lf 79791760605869319544422404)) (node (lf 88255274414894044026257412) (lf 5829855753602429288464) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1466523) (lf 900806791725056030) (lf 1466523) (lf 1466523)) (node (lf 876645) (lf 891797947766325260) (lf 876645) (lf 876645))) (node (node (lf 3154255887) (lf 3416479) (lf 747687704002871332) (lf 3154255887)) (node (lf 128104984289445) (lf 7822230214356251344912) (lf 128104984289445) (lf 128104984289445)) (node (lf 118210990497927) (lf 810742495222071340) (lf 118210990497927) (lf 118210990497927)) (node (lf 13282128667113555558440) (lf 15838961772) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 46731190509587) (lf 89620667678748) (lf 46731190509587) (lf 46731190509587)) (node (lf 91277957943849737030778894) (lf 7895990173451506008088) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 7449698375) (lf 11677974574) (lf 7449698375) (lf 7449698375)) (node (lf 16443547829) (lf 1098987171132375110) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 2483134469) (lf 3260709) (lf 135249326424076) (lf 2483134469)) (node (lf 237595) (lf 100062001127478) (lf 237595) (lf 237595)) (node (lf 30239992635415) (lf 819740902544556060) (lf 30239992635415) (lf 30239992635415)) (node (lf 12691760790363645214744) (lf 117656200593484) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 110511187435657) (lf 3408215) (lf 134151559610406) (lf 110511187435657)) (node (lf 30239724216359) (lf 6420169578360718196752) (lf 30239724216359) (lf 30239724216359)) (node (lf 1564735) (lf 10603986974) (lf 1564735) (lf 1564735)) (node (lf 1925283) (lf 891797947900542990) (lf 1925283) (lf 1925283))) (node (node (lf 783705509597364358) (lf 878297594512916496) (lf 936839987327336486) (lf 783705509597364358)) (node (lf 8633859947400709554314) (lf 109960827043856) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259986953) (lf 11543248940) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943819) (lf 1062939682415673380) (lf 16040943819) (lf 16040943819))) (node (node (lf 99516339626117) (lf 878296496611885096) (lf 99516339626117) (lf 99516339626117)) (node (lf 8781505959233624260750) (lf 954846689523925016) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750363153) (lf 12080218164) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577650871) (lf 1099009161364930670) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1105927) (lf 3178801) (lf 738668410120208398) (lf 1105927)) (node (lf 990878240020267148) (lf 116553870311491) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1107989974220062870) (lf 954848891365916700) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1663131) (lf 107762542403652) (lf 1663131) (lf 1663131))) (node (node (lf 13624254603) (lf 3440993) (lf 16375513144) (lf 13624254603)) (node (lf 8486322021408760414342) (lf 711647911062257680) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 11806208975238779568176) (lf 810740297004122152) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15638241445) (lf 85222083985428) (lf 15638241445) (lf 15638241445))) (node (node (lf 10035389090457605750796) (lf 783709901133471768) (lf 8560172052492199690288) (lf 10035389090457605750796)) (node (lf 90673421238059478307651596) (lf 7895909108658213191704) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128106595147913) (lf 11543756844) (lf 128106595147913) (lf 128106595147913)) (node (lf 13503584176538450182190) (lf 96767425577008) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 30238650327059) (lf 783720904101576748) (lf 30238650327059) (lf 30238650327059)) (node (lf 97318390276241) (lf 117657945423896) (lf 97318390276241) (lf 97318390276241)) (node (lf 48933972369477) (lf 109963377180726) (lf 48933972369477) (lf 48933972369477)) (node (lf 115457101795695841518534718) (lf 107761266884616) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13355835527) (lf 3506491) (lf 792714902036152340) (lf 13355835527)) (node (lf 8191210140077751713934) (lf 14362001443) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 499739) (lf 7822194193255813709854) (lf 499739) (lf 499739)) (node (lf 6510338079) (lf 936833943771676680) (lf 6510338079) (lf 6510338079))) (node (node (lf 86321394720907) (lf 3309933) (lf 130855843250256) (lf 86321394720907)) (node (lf 31338833158153) (lf 7379472327789397770256) (lf 31338833158153) (lf 31338833158153)) (node (lf 46734412128261) (lf 954855486422417448) (lf 46734412128261) (lf 46734412128261)) (node (lf 7986798631) (lf 11141341222) (lf 7986798631) (lf 7986798631))) (node (node (lf 936845489248256136) (lf 878294296783290396) (lf 1062957271447437380) (lf 936845489248256136)) (node (lf 8707709976289488486540) (lf 7379454317788934766616) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535388921925) (lf 95665967857710) (lf 44535388921925) (lf 44535388921925)) (node (lf 1108019665060905138) (lf 130852286480440) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 118208171532435) (lf 94568939765804) (lf 118208171532435) (lf 118208171532435)) (node (lf 1482805) (lf 7895963154052764991516) (lf 1482805) (lf 1482805)) (node (lf 1098999269653364884) (lf 109956263641152) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3211529) (lf 747672310840082440) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204363) (lf 3440925) (lf 7674485122781442850828) (lf 1204363)) (node (lf 48932092846089) (lf 954870335466537012) (lf 48932092846089) (lf 48932092846089)) (node (lf 1098981675319574692) (lf 95667980976156) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1108007568553951382) (lf 109959619117128) (lf 1108007568553951382) (lf 1108007568553951382))) (node (node (lf 92918464454791) (lf 3342663) (lf 127554355527716) (lf 92918464454791)) (node (lf 99517145063557) (lf 6641512492847125954576) (lf 99517145063557) (lf 99517145063557)) (node (lf 4362575925) (lf 86867861569566) (lf 4362575925) (lf 4362575925)) (node (lf 106994141370981130044981282) (lf 1062934733606715404) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 25840603750407) (lf 3441023) (lf 882795691481956388) (lf 25840603750407)) (node (lf 1044931881915957412) (lf 7379517363785671557136) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 8486466154191170060422) (lf 7896017206044386557996) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257865) (lf 16375832692) (lf 15638257865) (lf 15638257865))) (node (node (lf 46732801187861) (lf 810737553727979550) (lf 46732801187861) (lf 46732801187861)) (node (lf 131403519221927) (lf 7822230218754297856024) (lf 131403519221927) (lf 131403519221927)) (node (lf 7449665551) (lf 100067638165556) (lf 7449665551) (lf 7449665551)) (node (lf 16443416757) (lf 1062963871671484496) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 4630814725) (lf 3211559) (lf 882782498684698636) (lf 4630814725)) (node (lf 1286299) (lf 116553870237760) (lf 1286299) (lf 1286299)) (node (lf 65424633159703) (lf 10469507100) (lf 65424633159703) (lf 65424633159703)) (node (lf 761931) (lf 117661971955796) (lf 761931) (lf 761931))) (node (node (lf 7379382255801213173892) (lf 3211609) (lf 114361021104176) (lf 7379382255801213173892)) (node (lf 100617059377319) (lf 7379400270195359711248) (lf 100617059377319) (lf 100617059377319)) (node (lf 8523358271) (lf 6641602578033813061672) (lf 8523358271) (lf 8523358271)) (node (lf 7852597349) (lf 1062934733740933134) (lf 7852597349) (lf 7852597349))) (node (node (lf 1187857) (lf 79169938022416) (lf 1098969576328593446) (lf 1187857)) (node (lf 24741897609229) (lf 116557896908816) (lf 24741897609229) (lf 24741897609229)) (node (lf 57730333745221) (lf 109962706092076) (lf 57730333745221) (lf 57730333745221)) (node (lf 59930162339885) (lf 1107975678689460260) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 6641530511650192507012) (lf 878300894658461736) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737416622121) (lf 83571339952152) (lf 35737416622121) (lf 35737416622121)) (node (lf 14027391120) (lf 954862085505450036) (lf 14027391120) (lf 14027391120)) (node (lf 2023657) (lf 6493884492663606050824) (lf 2023657) (lf 2023657)))) (node (node (node (lf 4764803079) (lf 3326257) (lf 1071934784022183950) (lf 4764803079)) (node (lf 1302559) (lf 622659) (lf 1302559) (lf 1302559)) (node (lf 31339772813337) (lf 10469769244) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510321741) (lf 130852286586990) (lf 6510321741) (lf 6510321741))) (node (node (lf 24740957888523) (lf 3539297) (lf 13154058308) (lf 24740957888523)) (node (lf 31338833174565) (lf 6346436645261274316816) (lf 31338833174565) (lf 31338833174565)) (node (lf 1441187618913452080) (lf 819747497601056808) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 16443547845) (lf 738675561106538518) (lf 16443547845) (lf 16443547845))) (node (node (lf 97316511015053) (lf 819744752580083736) (lf 9002947953457562779696) (lf 97316511015053)) (node (lf 95119232770189) (lf 6641539518842936737816) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107132035209) (lf 810743598894448686) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040935598) (lf 96767425839152) (lf 16040935598) (lf 16040935598))) (node (node (lf 84022336846697872777953286) (lf 878300894926897196) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1466419) (lf 6198817663272125448220) (lf 1466419) (lf 1466419)) (node (lf 64327403610133) (lf 100062001201206) (lf 64327403610133) (lf 64327403610133)) (node (lf 3219847) (lf 130851011411976) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7305658333200028598407) (lf 3408193) (lf 10066788374) (lf 7305658333200028598407)) (node (lf 417827) (lf 117660831432790) (lf 417827) (lf 417827)) (node (lf 516123) (lf 783713203023888414) (lf 516123) (lf 516123)) (node (lf 1040479) (lf 1071941932593037320) (lf 1040479) (lf 1040479))) (node (node (lf 95117487743109) (lf 3482023) (lf 15972810840) (lf 95117487743109)) (node (lf 57728186064937) (lf 774698309201002512) (lf 57728186064937) (lf 57728186064937)) (node (lf 97926681115941660810297348) (lf 11275075624) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257863) (lf 1007672) (lf 15638257863) (lf 15638257863))) (node (node (lf 3422724115) (lf 878297595318222876) (lf 1044949469739286608) (lf 3422724115)) (node (lf 26941189349415) (lf 92369177608216) (lf 26941189349415) (lf 26941189349415)) (node (lf 59928820162573) (lf 95663954690094) (lf 59928820162573) (lf 59928820162573)) (node (lf 1675403390463148084) (lf 107758045659163) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 118209782210711) (lf 900815593925050414) (lf 118209782210711) (lf 118209782210711)) (node (lf 33538930286629) (lf 6420241642551826022428) (lf 33538930286629) (lf 33538930286629)) (node (lf 1761367) (lf 116553870311488) (lf 1761367) (lf 1761367)) (node (lf 3326217) (lf 7231916385199915925512) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 548871) (lf 3244301) (lf 882780298319167496) (lf 548871)) (node (lf 7896026205551422750854) (lf 11677319203) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 93089501971846011145191444) (lf 7822194192156302082076) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 65426915254295) (lf 963886874261880896) (lf 65426915254295) (lf 65426915254295))) (node (node (lf 13745036271621) (lf 3547567) (lf 135249997512726) (lf 13745036271621)) (node (lf 1351717) (lf 10939777120) (lf 1351717) (lf 1351717)) (node (lf 1548467) (lf 98966650126366) (lf 1548467) (lf 1548467)) (node (lf 12986944728738600517712) (lf 698140415009931276) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 774698310208405636) (lf 3211639) (lf 130857722298476) (lf 774698310208405636)) (node (lf 97318121824421) (lf 783705505100316688) (lf 97318121824421) (lf 97318121824421)) (node (lf 1026930679425286276) (lf 783720897457799212) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577781959) (lf 13959299099) (lf 16577781959) (lf 16577781959))) (node (node (lf 12013723795) (lf 107212853313564) (lf 12013723795) (lf 12013723795)) (node (lf 25841409253391) (lf 7822194189957278826520) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827939109294114947084) (lf 116559910174766) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16443662549) (lf 1098986071620747332) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 7158066364012550996100) (lf 3408159) (lf 9395699724) (lf 7158066364012550996100)) (node (lf 84122707067016) (lf 13087703092) (lf 84122707067016) (lf 84122707067016)) (node (lf 1499191) (lf 98966515908636) (lf 1499191) (lf 1499191)) (node (lf 53332287348809) (lf 13422805064) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 84122371432581) (lf 3408207) (lf 11140530214) (lf 84122371432581)) (node (lf 125906229436549) (lf 7822104113566684741648) (lf 125906229436549) (lf 125906229436549)) (node (lf 4094009373) (lf 86867861667870) (lf 4094009373) (lf 4094009373)) (node (lf 1876131) (lf 698140415144149006) (lf 1876131) (lf 1876131))) (node (node (lf 87420906365063) (lf 1335363) (lf 1062939679261392932) (lf 87420906365063)) (node (lf 1400875) (lf 79169937997840) (lf 1400875) (lf 1400875)) (node (lf 57729259987013) (lf 7822239236948668891180) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638012073) (lf 792723704772952100) (lf 15638012073) (lf 15638012073))) (node (node (lf 117108525670547) (lf 89620801650718) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015105872015) (lf 7822239225953552613400) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436448841) (lf 12080119860) (lf 5436448841) (lf 5436448841)) (node (lf 69826975162423) (lf 134150821412952) (lf 69826975162423) (lf 69826975162423)))) (node (node (node (lf 10000375941) (lf 3457321) (lf 96766553096206) (lf 10000375941)) (node (lf 10478020865789331144716) (lf 548928) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 100617327796375) (lf 954848888547278876) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810635) (lf 14362083414) (lf 1810635) (lf 1810635))) (node (node (lf 1138699) (lf 3440987) (lf 135251742343216) (lf 1138699)) (node (lf 127004935774343) (lf 6198817656675055681552) (lf 127004935774343) (lf 127004935774343)) (node (lf 8523341871) (lf 6641611585233067819048) (lf 8523341871) (lf 8523341871)) (node (lf 7315693605) (lf 738675560972320788) (lf 7315693605) (lf 7315693605))) (node (node (lf 44531361898505) (lf 9663963152) (lf 936845484885475376) (lf 44531361898505)) (node (lf 59926672416781) (lf 6198808653873847435288) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729796874249) (lf 94566456328236) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676909) (lf 936839992360697894) (lf 15906676909) (lf 15906676909))) (node (node (lf 7822230220957885309060) (lf 92369916100648) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35737416605713) (lf 963853888912982040) (lf 35737416605713) (lf 35737416605713)) (node (lf 5704933395) (lf 12080627764) (lf 5704933395) (lf 5704933395)) (node (lf 1007723) (lf 639585919782993928) (lf 1007723) (lf 1007723)))) (node (node (node (lf 4765048839) (lf 3424567) (lf 96766955749396) (lf 4765048839)) (node (lf 10551960982613777399822) (lf 963886881576763476) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 35737953542169) (lf 7379454321087469649950) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810645) (lf 10402988040) (lf 1810645) (lf 1810645))) (node (node (lf 24740957888517) (lf 3211625) (lf 13288276038) (lf 24740957888517)) (node (lf 57727649128487) (lf 7895963147455695224848) (lf 57727649128487) (lf 57727649128487)) (node (lf 1614019) (lf 11274813480) (lf 1614019) (lf 1614019)) (node (lf 7986815079) (lf 891797948437413910) (lf 7986815079) (lf 7986815079))) (node (node (lf 97316510998665) (lf 107212585041944) (lf 114355115524152) (lf 97316510998665)) (node (lf 130304007577765) (lf 7895918115857467949080) (lf 130304007577765) (lf 130304007577765)) (node (lf 1044949476249747592) (lf 100067235512366) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7852679219) (lf 1098975076504469552) (lf 7852679219) (lf 7852679219))) (node (node (lf 87421443301511) (lf 900827139401121836) (lf 87421443301511) (lf 87421443301511)) (node (lf 92487031301390908245950482) (lf 711654509474201628) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134704470319301) (lf 116560447045686) (lf 134704470319301) (lf 134704470319301)) (node (lf 3318163) (lf 738665111585325064) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204357) (lf 3522833) (lf 1098953083654176776) (lf 1204357)) (node (lf 48929945346069) (lf 95668451393582) (lf 48929945346069) (lf 48929945346069)) (node (lf 99517816152213) (lf 774704906270769180) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511432038939215151174) (lf 117654187327552) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 79790579942186610048679940) (lf 3260741) (lf 9076590800270807924758) (lf 79790579942186610048679940)) (node (lf 88255274414894044227608610) (lf 1032259) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1564843) (lf 819742000042917918) (lf 1564843) (lf 1564843)) (node (lf 1585320401457315920) (lf 792718755963994124) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1171471) (lf 3449251) (lf 135256305746036) (lf 1171471)) (node (lf 128104984289447) (lf 783705508455759888) (lf 128104984289447) (lf 128104984289447)) (node (lf 5839069255) (lf 7895990184446622285868) (lf 5839069255) (lf 5839069255)) (node (lf 57731139051561) (lf 1269848) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1220629) (lf 10940022812) (lf 1220629) (lf 1220629)) (node (lf 61026049777679) (lf 6715398552731947221016) (lf 61026049777679) (lf 61026049777679)) (node (lf 7449747527) (lf 963865986225324078) (lf 7449747527) (lf 7449747527)) (node (lf 2007269) (lf 1044943975603830854) (lf 2007269) (lf 2007269)))) (node (node (node (lf 2483101701) (lf 3178789) (lf 127552744914956) (lf 2483101701)) (node (lf 10268885128) (lf 100060658950198) (lf 10268885128) (lf 10268885128)) (node (lf 31339772698647) (lf 7822239228152575868956) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287332377) (lf 116556688949324) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 110511187370117) (lf 3424597) (lf 11140792358) (lf 110511187370117)) (node (lf 8412526037914533249156) (lf 5829873768000938803216) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12684992669) (lf 954849990877544478) (lf 12684992669) (lf 12684992669)) (node (lf 1892515) (lf 792718756098211854) (lf 1892515) (lf 1892515))) (node (node (lf 96217938911367) (lf 774698305241579536) (lf 8560081975002093977638) (lf 96217938911367)) (node (lf 15772000427) (lf 900799095412162576) (lf 15772000427) (lf 15772000427)) (node (lf 44535120453641) (lf 94563100786732) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040960235) (lf 90170356072484) (lf 16040960235) (lf 16040960235))) (node (node (lf 99516071190661) (lf 13087522846) (lf 99516071190661) (lf 99516071190661)) (node (lf 8781442908838841073806) (lf 819738703521300504) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6510223377) (lf 109963242962996) (lf 6510223377) (lf 6510223377)) (node (lf 16577880247) (lf 1099005862830047336) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 13221666949) (lf 3506477) (lf 130851414065166) (lf 13221666949)) (node (lf 85837127663780156267462668) (lf 954873085252239432) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1107989974220161190) (lf 7896161312436369653788) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1826971) (lf 85221681618958) (lf 1826971) (lf 1826971))) (node (node (lf 80396297311661228071944203) (lf 3318163) (lf 720952) (lf 80396297311661228071944203)) (node (lf 6715398561535624495238) (lf 6715326490739862650896) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12819226783) (lf 7895990182247599030312) (lf 12819226783) (lf 12819226783)) (node (lf 15906709733) (lf 882790749048438804) (lf 15906709733) (lf 15906709733))) (node (node (lf 44533509398541) (lf 878287699444989976) (lf 1107982273275691056) (lf 44533509398541)) (node (lf 90671650296583557193433100) (lf 6715317487938654404632) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 110514274869385) (lf 117659287601196) (lf 110514274869385) (lf 110514274869385)) (node (lf 69826438324271) (lf 1071947981182058534) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 30238650343447) (lf 107213658783784) (lf 30238650343447) (lf 30238650343447)) (node (lf 97318524526761) (lf 116558433779736) (lf 97318524526761) (lf 97318524526761)) (node (lf 16309215443) (lf 100062001102902) (lf 16309215443) (lf 16309215443)) (node (lf 14093884496544902529118) (lf 91268592222216) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 13355786375) (lf 3359035) (lf 134150351650836) (lf 13355786375)) (node (lf 999886538786652302) (lf 14228676692) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 516157) (lf 6420241643651337650206) (lf 516157) (lf 516157)) (node (lf 6510338135) (lf 85221278416904) (lf 6510338135) (lf 6510338135))) (node (node (lf 81000833945388945089052676) (lf 3178861) (lf 135253218738246) (lf 81000833945388945089052676)) (node (lf 31339370061861) (lf 6641602564839673528336) (lf 31339370061861) (lf 31339370061861)) (node (lf 1613893) (lf 954855485617045544) (lf 1613893) (lf 1613893)) (node (lf 7449927751) (lf 1071941933532561430) (lf 7449927751) (lf 7449927751))) (node (node (lf 792713258540826760) (lf 13087473688) (lf 7674737355146901635140) (lf 792713258540826760)) (node (lf 6936768500368374268044) (lf 6420223625954293252120) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 614411) (lf 963865983540789294) (lf 614411) (lf 614411)) (node (lf 16577896691) (lf 114359611818040) (lf 16577896691) (lf 16577896691))) (node (node (lf 118207768879239) (lf 954870334929666092) (lf 118207768879239) (lf 118207768879239)) (node (lf 12282388627) (lf 6420223628153316507676) (lf 12282388627) (lf 12282388627)) (node (lf 134704470204565) (lf 12214599734) (lf 134704470204565) (lf 134704470204565)) (node (lf 3514795) (lf 747672308692598792) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204359) (lf 3424537) (lf 8560226073697495678984) (lf 1204359)) (node (lf 31337759285257) (lf 98966985769012) (lf 31337759285257) (lf 31337759285257)) (node (lf 134702859460757) (lf 7822203199355556839452) (lf 134702859460757) (lf 134702859460757)) (node (lf 135804116066455) (lf 8456503360) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 79791760605869320014209030) (lf 3211591) (lf 108862657576996) (lf 79791760605869320014209030)) (node (lf 99517413531813) (lf 6198790635077291409424) (lf 99517413531813) (lf 99517413531813)) (node (lf 1400987) (lf 86866519392286) (lf 1400987) (lf 1400987)) (node (lf 942181) (lf 936833944040112140) (lf 942181) (lf 942181))) (node (node (lf 25840603750411) (lf 3359103) (lf 8560036937906308562980) (lf 25840603750411)) (node (lf 128104447385737) (lf 98965710602256) (lf 128104447385737) (lf 128104447385737)) (node (lf 127008023044231) (lf 7379508371979579588652) (lf 127008023044231) (lf 127008023044231)) (node (lf 13282128667113555558440) (lf 15972810779) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 29139004497941) (lf 107212853723164) (lf 29139004497941) (lf 29139004497941)) (node (lf 97318524510351) (lf 95667712540696) (lf 97318524510351) (lf 97318524510351)) (node (lf 5033746447) (lf 819754092523339828) (lf 5033746447) (lf 5033746447)) (node (lf 16443416757) (lf 1107994370387132486) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 4630618117) (lf 3309861) (lf 747674507715854348) (lf 4630618117)) (node (lf 253979) (lf 12214255651) (lf 253979) (lf 253979)) (node (lf 65424633258023) (lf 85767007764508) (lf 65424633258023) (lf 65424633258023)) (node (lf 12691792317210304249880) (lf 786508) (lf 12691792317210304249880) (lf 12691792317210304249880))) (node (node (lf 110512261177481) (lf 3424599) (lf 135251071254566) (lf 110512261177481)) (node (lf 88858040197222780681601030) (lf 6641530507245635469328) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4362592311) (lf 86869875097630) (lf 4362592311) (lf 4362592311)) (node (lf 1990819) (lf 936833944174329870) (lf 1990819) (lf 1990819))) (node (node (lf 783713206245908618) (lf 819744752043212816) (lf 91265371144230) (lf 783713206245908618)) (node (lf 1417261) (lf 954842291477512208) (lf 1417261) (lf 1417261)) (node (lf 48933703852101) (lf 94566456229932) (lf 48933703852101) (lf 48933703852101)) (node (lf 1071986469458493610) (lf 1071946881670430756) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 117108525670533) (lf 783718705078321192) (lf 117108525670533) (lf 117108525670533)) (node (lf 1450033) (lf 963853888912883736) (lf 1450033) (lf 1450033)) (node (lf 1712328) (lf 98964502839348) (lf 1712328) (lf 1712328)) (node (lf 1112522164304265398) (lf 1108016360619688046) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1006706695) (lf 3211569) (lf 8781388847497343172622) (lf 1006706695)) (node (lf 990895282651873428) (lf 116561319460940) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 9076653868811560468630) (lf 963856088607408156) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 999920077649821850) (lf 108862054031430) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 13624270987) (lf 3473761) (lf 16509747256) (lf 13624270987)) (node (lf 8486322024707295297670) (lf 7822131135164449013776) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1441187619047702584) (lf 98967321215016) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443613413) (lf 1044920335634071572) (lf 16443613413) (lf 16443613413))) (node (node (lf 10035389090457605750792) (lf 878297595049787416) (lf 8560181059691454447664) (lf 10035389090457605750792)) (node (lf 90673421238059478307602444) (lf 85772107743256) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 128107132035269) (lf 6715425586424339398702) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040935654) (lf 882802294390292528) (lf 16040935654) (lf 16040935654))) (node (node (lf 47830836371475) (lf 878297596391964716) (lf 47830836371475) (lf 47830836371475)) (node (lf 97318457409680) (lf 963853891597418520) (lf 97318457409680) (lf 97318457409680)) (node (lf 46734814781461) (lf 900819989488533558) (lf 46734814781461) (lf 46734814781461)) (node (lf 3162371) (lf 108860778528776) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208417415) (lf 3522875) (lf 792714904183635988) (lf 11208417415)) (node (lf 1335331) (lf 14362632278) (lf 1335331) (lf 1335331)) (node (lf 1007677) (lf 94568603549726) (lf 1007677) (lf 1007677)) (node (lf 778327) (lf 85221278679048) (lf 778327) (lf 778327))) (node (node (lf 95117487743115) (lf 3342701) (lf 134154378182736) (lf 95117487743115)) (node (lf 57728185999397) (lf 774698305845559312) (lf 57728185999397) (lf 57728185999397)) (node (lf 97926681115943860034904130) (lf 954855488435683368) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6912794663) (lf 11812429872) (lf 6912794663) (lf 6912794663))) (node (node (lf 936845489248239752) (lf 774708756574732316) (lf 1098986069003272260) (lf 936845489248239752)) (node (lf 8707709974640019669132) (lf 756688305382555672) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 42336231399437) (lf 109962840309806) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007157) (lf 134150821412920) (lf 2007157) (lf 2007157))) (node (node (lf 118209782145171) (lf 810743601377476654) (lf 118209782145171) (lf 118209782145171)) (node (lf 31339638579237) (lf 756690505747988508) (lf 31339638579237) (lf 31339638579237)) (node (lf 1098995421161226388) (lf 954873077803057216) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3227913) (lf 8560036922513145774088) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1335435) (lf 3473693) (lf 81373255860236) (lf 1335435)) (node (lf 10330573011789929414664) (lf 963877534721294388) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1098981675319574676) (lf 783712105525526556) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1108003719927611542) (lf 954873078608461896) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 110510650499207) (lf 3391821) (lf 130852890460196) (lf 110510650499207)) (node (lf 125906229469349) (lf 6715299469142098378768) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362575917) (lf 10603724830) (lf 4362575917) (lf 4362575917)) (node (lf 1892581) (lf 1071941932861472780) (lf 1892581) (lf 1892581))) (node (node (lf 3154370575) (lf 3473791) (lf 90165859516452) (lf 3154370575)) (node (lf 8560081976655523119240) (lf 819734302119346192) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1035945575395639430) (lf 98967589650476) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257833) (lf 16509747227) (lf 15638257833) (lf 15638257833))) (node (node (lf 86321931657363) (lf 810734798842003486) (lf 86321931657363) (lf 86321931657363)) (node (lf 105015240155279) (lf 98966247473176) (lf 105015240155279) (lf 105015240155279)) (node (lf 12322920488879407054918) (lf 819754096684089396) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 2023543) (lf 1071971070926241872) (lf 2023543) (lf 2023543)))) (node (node (node (lf 9463472261) (lf 3227943) (lf 936825694213242892) (lf 9463472261)) (node (lf 1302683) (lf 116561319460928) (lf 1302683) (lf 1302683)) (node (lf 93694038668630720082395158) (lf 85770363207708) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1007709) (lf 963886876946251860) (lf 1007709) (lf 1007709))) (node (node (lf 7379454313395251101828) (lf 3277145) (lf 11811881008) (lf 7379454313395251101828)) (node (lf 96218610196615) (lf 702640711807500304) (lf 96218610196615) (lf 96218610196615)) (node (lf 4228309039) (lf 774711499179786280) (lf 4228309039) (lf 4228309039)) (node (lf 7047258181) (lf 1071941932995690510) (lf 7047258181) (lf 7047258181))) (node (node (lf 9346855575561) (lf 107212048007184) (lf 1062940778773020710) (lf 9346855575561)) (node (lf 59926403964965) (lf 954842294296150032) (lf 59926403964965) (lf 59926403964965)) (node (lf 48933166948361) (lf 954857684640301100) (lf 48933166948361) (lf 48933166948361)) (node (lf 13429720636300764741676) (lf 792724804284579878) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 7822122132367603810436) (lf 819747494782369827) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 26941189333009) (lf 7822320290746845429784) (lf 26941189333009) (lf 26941189333009)) (node (lf 14027391120) (lf 963869282746941492) (lf 14027391120) (lf 14027391120)) (node (lf 2007273) (lf 7674476113383164837896) (lf 2007273) (lf 2007273)))) (node (node (node (lf 1543626759) (lf 3277107) (lf 936826793724870670) (lf 1543626759)) (node (lf 34636696838159) (lf 1597516) (lf 34636696838159) (lf 34636696838159)) (node (lf 35737953558569) (lf 85770363469852) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510321693) (lf 698134917183275016) (lf 6510321693) (lf 6510321693))) (node (node (lf 42333143932939) (lf 3162467) (lf 127556503011396) (lf 42333143932939)) (node (lf 22542605918217) (lf 6420223621556246741008) (lf 22542605918217) (lf 22542605918217)) (node (lf 565315) (lf 100066832859176) (lf 565315) (lf 565315)) (node (lf 16443547813) (lf 747682760361295894) (lf 16443547813) (lf 16443547813))) (node (node (lf 114908697059469) (lf 89620398735384) (lf 1071953475720118320) (lf 114908697059469)) (node (lf 130303739125925) (lf 6715326495137909162008) (lf 130303739125925) (lf 130303739125925)) (node (lf 1044949476249747652) (lf 819750793988456494) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040902830) (lf 1044931880975925296) (lf 16040902830) (lf 16040902830))) (node (node (lf 84023517546404981246148614) (lf 819749701120606252) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3691421747) (lf 6346391615862070296604) (lf 3691421747) (lf 3691421747)) (node (lf 64327135043605) (lf 12214435894) (lf 64327135043605) (lf 64327135043605)) (node (lf 3227907) (lf 135249057988616) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1122313) (lf 3440961) (lf 108861718052886) (lf 1122313)) (node (lf 1351843) (lf 786467) (lf 1351843) (lf 1351843)) (node (lf 1007679) (lf 95668115193886) (lf 1007679) (lf 1007679)) (node (lf 778271) (lf 1098963530357309448) (lf 778271) (lf 778271))) (node (node (lf 95118293082253) (lf 3539315) (lf 16375513176) (lf 95118293082253)) (node (lf 57727649128457) (lf 6641611572038928285712) (lf 57727649128457) (lf 57727649128457)) (node (lf 97926681115943859833552900) (lf 92367433236520) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638257831) (lf 13153894427) (lf 15638257831) (lf 15638257831))) (node (node (lf 82814444134824463330082835) (lf 819744752848519196) (lf 1062963868517204048) (lf 82814444134824463330082835)) (node (lf 61026184060971) (lf 756688308737998872) (lf 61026184060971) (lf 61026184060971)) (node (lf 59928551661581) (lf 11677564974) (lf 59928551661581) (lf 59928551661581)) (node (lf 13724904574675183108148) (lf 107762542116932) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 118209782145159) (lf 900827139535339566) (lf 118209782145159) (lf 118209782145159)) (node (lf 31339638464533) (lf 6641602571436743295004) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106587207) (lf 117653516156992) (lf 48934106587207) (lf 48934106587207)) (node (lf 3391755) (lf 7305703361494888349704) (lf 3391755) (lf 3391755)))))))
set_option maxRecDepth 524288 in
private def p39718 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x233c3fd445388a6123422a52a1807e056c93c522b84f248aa94dc27b25354a7e007800b04014a7613d82e90572492c04a529b8dd6018c15d481591f6205294cc0750a35109614e81bb084310942438420a3bb01ec8ee529783d61a0c30e5295835a19a42fa5293897619d43ee5061a0c241b4867820d210541869499069042a4182949c21b041e41f2948c1810379213647e884ca51f1ba438b528d86520e4a945c6e1056117a62f4865685af133426782d6a513132c22652878302080a8cdc3930f86466a942c0e518914a0e43c88eca50316ac71b429184f200d41a68290a4ff06040e148398e2e09e41a68035107149f60dc841ea4f7034409a527981a2041a0c4c23f0312195a936c1a724d949de140870905ad49d609a832d01a20dda939c92310ef120c4438876a4e3110c937c91d10cf243c433526d8cd2136a12cc23d04b149ae0688104a4d3090c11e8104a4cf172c3ba526581a204ca931c283065a009a930c4310575497e1d08758a4bb13840338510a4b71b2c14a92598f02495e41a890191f6240292ac3e90931494e245849706dd494602781bea49f0a0438286b8a49b0aec925c75f0fe5492604988319062491e48987f491d323a442cc90910b1491638a82b924871d7c472485592222152920c093247f225448887f2915f243c457523d84f2476414a523b8972135291cc8d30d1548de25084d689f7137c27d5235905e42c64888894a13b48d491b90b105b6427291bc2f305ce424291ad09321820b84852523384f20a42918c3ab0eb548be26f86bf0a7213ea916c807106548ae1ff86c100720a4a914c6bf0a7a1c5a434c46d1076244443451a3830206fa85dc271099e1d72855c56b0cba160a086c1eb0d0609d2084c109001a043283cc4cd23451f763ee868aa09308dc26081cf04c9410e11b84c5023e099a3ccc7990f161ae240bc68d0fbb13642c4c8d911b6220a138c23f04e116162c2863d0b11071e32d862d0d0d070633387910f9903160e0800f038d030e062800b01851f6e02785048e6b1fd42f5c0090fba1f6a28fc7350ae504e634687d3010b245c4684083921e205a040c6d506161ca2002c05900b6017402b813d010a0204041814b0a3e412483f90bb215601541cd82810bd61b8c38290eb000a04e41674b6f8d820a4209cc13903d22dbc3a98b7e800b015491390e9000a0004183922b212d17ae02a922721d20a04002800105a60b5c183844b212e43bc36086e72451147e0a5813d00b2016c02b805509d217ac76d904320f241ec1cd870b0272147c8f18683099a09c22f5c4e90296053409e805b00ae0154916921d217a412c856922f0e1617ac8f1522fa45e41141d190b2a45f0e741cd904ea45b052c0a68083010a04f402d805700aa0014000921d217a412c856839b05021c2c91382d321e60c1c372909924571b04914c71711ce1f744188291066e0f5a2f5c13903fa147a2f3c5e70bd6195a913c2810dfe0c3c16952258dca1c62911c3f1093148863cb87c0a43f0fa4227486ba41a21aa45fc91111c91f8e3f188bf0c6921b647d886ca43b04f42dd521b89ce09fc0288026a433174c31a52178a9a4822481d2130e2d1f9e3f38902a42b3afc32b5213a41a239a908c6e100a2141a907c8cf112148364898830a4171544904c6fd2401481e0c18498a40b013420c81c2907323b414887e98fd220e206cc24301b1480e47d88be8a3313a428c520189d2146a8fbc70b075947b627491f6905b472c75747f1905a1a343f888dc904b47b441251ff8e960ec28fec5a10fda20a28fdc8d10d19467e36d87489153467c45451f98e5e1d5a8fbc70b0a3547d638482d4a3e70a0416b51f186560f3c1d851ef895e095a8f6c91911a147ae0db81a7004d47a60d181b1004d095e3348256a3cf13a428f51e589d21c2c28f51e385021c2c16b51e1911a201e4848806914b246445248f3921223ca8efc9131115477638582d4800f001c00086c50e7e13ec4798909111922ce48c88b2a3b7206c46947ed8fda22a2425c915109522e646d88b88fd71fac45b51c9847a47228ecc891119e20da8ebc7270ad1475631a91d39116244c45e486390c6243c40e51d183d608ba8e4c66b2391473e38b91cd9116244c47351cb847e090c09951c9896609628e3c32b0759471635586b10ead1a8634f86a10ead470e22b91c189260ed28dfc283050a12628dec32b06e946ee59a83c71a79469e25b91a6a3731fb44068154a36f21f440dc915103546d614b84a906dd06260c4827090c3245443051b389d613b432b51b18b86184a8d7c3e9235b0cac2548498a35712ac0d584daa353096412a84ab0385469e1ef8442a34b06cc11851a3847e07a413845098dba14228d0c82f0ebf244441d475d8eba1aa43af4137826e005409c48df92461354442c7f111091f663ec88df0d39466e8cd87d2a33f23f448f519d814207b4117519b923e214e47e885290a3246442851998302009a139c23f04e5465e2e485f4a32b21ec8c9c91910494646490882b91b620aa48bc919122d463e2548370a31b1a74472891111bd462e26c8821922e246443d47ef8fde208226ec6710d19095e11e81ad04ad136e11e825688df137423784daa31308d432f84a104951a4611b867509760992347c0b9046118e634886390d1d461e23084b709b5461639b84970cad) (ReplayFast.packedGroup 6 0x14629a0c06f24b54cfe18886ff0e514cf67968656a387132c8e1533b8af613ea99ac6cf0e514cc692192f089d703542755317a5e21afc01d88e723be13f2985c06107021bac15c52f18d7e1c52975d2b725314ba62bd922ea5cf105c2f852db8db2141a96bc4cb089d4b0e07a8026a56715ec01b86bf239e48ba82bc5910b1e415a955c39d254f1c1416952a58d761c4a94ec70b0a39496e37e851ca49b045c2f54889841e2222922c069240146a602d929ca34f14d495250ab85d249325b7c27924b5246611e91a8922b1bac92249138d764aca16bc23f05ad244603392ea921701cc99a48ff8a624c2a47ec057262d23ee37c92fe91c7016c96148db80c64b9a46cc4e72555233e03392da919b138495348c980ce4bc2463c27916dd23162d490aa849708d41254267846e099a147c279051d0a5613c8294851b09e4146429384f20a4a126c2350499093e11a824e848f08d41234249846a092227bc4df09ed13e626f84f889ff137c27f48c388b2469a132c23704c9098e11b8262856f09ec15b451189c2144215cc27b05711f563e187d48fa31f0c3e847cf8f861f3a3e9c7c30fa5221e29e933082ff221c0bf40cf910e033a411c8871045203e443880e90f3236c46c485d90f221723fec8790ff91f9646787e49137233c44d4809919e20223f0c8fd0fc1228e47e88a2908f23f4423480d91fa2032408c9151021200648a88008fff24543ff489f922a227a42fc91910bd219648c886487cf23ec1f3487591f6242a402c91310091f5e48887d68edb23fc3b6469d91c61a72320c8cd0c8121ce463864090e32324320485f91861902408c8c50c81120e43a8482900721cc241480190e2120a1f3c85f07cd05fe408817e819f200c06747e19002033a004c7e100111f7e3ef80088faf1f5c00447e58fca0022962c23d25d14a6603392c4a51714cc96b522b89d24a6228fc27f25150a463638290821b08fc08644eb89d6147a821c67f208547d617b922a8fb7139c3ed40818dfe02020c6c24103190cd6141833485a70a0416942d185020b422b9c4eb0ae5094e11e825284ab08f412a425b847a096a158c27f05610abe13f82ae855709fc15542ad84fe0ab2167c281059d141627385048a17139c285451d89d214721f9c28507e50aa613f82a884df08fc1374275847e09d2136c23f04d9141e27385068a07139c281470780ee47d230bc7070c2d489e0399226a3c701ec8f1521189ce484299cc493091e113a99bc1e1004d4cd61868161017d4cce0918026a39b14f48e642bb8dd609ec99282ba86f301b4140830d07360b4a1b9c37309120de2995c18f0455474e2a792008c6f18848e9863691971904241932b11954aa629e92a8a66300ec954524585ce4912997c06f117f1c0c900483b8dd220ec45f928ea65b1b6497151af899646ba995c8db10e94ca61fa81c2a5cb234c34452b385fa1c5244ac2eb25c920ee13d84e11076225415d8511084e17f4102524584f60e0c9224891a5662242993c6bd0e21473601d9229239a4aa209cc673027122de32088b70c254c969218716a3eb0a0422591f485af0a0416b826ca647234c456c91511594aa626f86bf25514c868db84d2a55f1384957531f80f647922f6c1850cad17a62f685e889fb137c27e531d84f60aea972c27b0dd64b9298dc13f01254c66016821901294abe3028510921f09ec95748b7916e243c46353178dd64b0a98ac0d50cad4c4e03a91e6a6231afc987c6e50e294c360a58092a6171af494752838ffa4a0c38a5309a5061ff2983d24701294c16925808e8ff71fec1e588cf10b54c0e37e85212401185e27480790c2e147228dc6fd09d201bc28d53018df21ca297fc3190e5123c648988f092131b242ef877e9017244440548f9921223e297ec3470d8a15fc97052fb90aa0f2a97cc13b06f60f2a97bc01d027521be48c886f09054b0e13d82e525854bae30292eaa5eb1b3c04c52eb89c24baa979c4ad08354bae17486f725d64bc621792c49117137c10d888aa5df137c44551dd8e4e02f2486c4e90dfa155428d48c18502477245ec7b508a517ee11280c08bef17dc32285fa9117176c01d8635117a230448988cf1116243427e86970f554bb63da861ea5d74adc28852e98cd2095242ac8551075222601d85db02f613f40ef88891027244440952e78d321a4c972c42f05754b8e273804b0a0d498613d9260a5c31cb439f52278736489a96fc6ad0d5e009a96ec37b02694b6e270843d254e4b1495bd2b711354b6627486cf0096153428352d780ba4af296ac54d0e51238648988e10d390b5614082d48fcf1f9c448490592222412969c01d0215498637a926081331cbc3a44097812e000404c52d189be00c427e52cf8e5e1d6a966c81b104d4b2e1998498a48f491c44552c984a20712963c0310c414b1613d86f705751ffe3ff80cea49b09ec108842f249a025a961c38105714b061bd813aa57f011c8d152bd89c21bcc3018510a5770e7491348ed91ca1c52422c8ed10894ae68ef8896a56f233c42152b3a5661c4295ac369020d4ace46788eaa56342c447252af87060ae2310c4df0d92176427e461f8c3e192c31051ed80f647b2956c5c90c394aae3b786dd0d714aa62ed84fc8a13139c284529b887a4a6a476c87911da1c4a953c6f30c1a1442952d28f00ba23ac951c09508ab)) (q (ReplayFast.packedGroup 6 0x4feaa6fc2bd29bb4ce41d654db83de08baa6cc91d0fa1535e25984daa9ab1c2416854d38ba20632a68c4c90d021f4aa67c1ab04a5533636d82aca3ff043c8ff54cb8f26107221fc471087d532626187d0a98f12cc12b54c58ad6161aa61c7390f9953061649288a97f12f43e854bd88ca48eaa5dc92110f216a434354b99172184aa5bc5b702ed52d60e4932aa96701e411754b181fa03dc01354af87aa0a5c18d54ad8f3e072422954ab85861132a54d26f0fa1529e2b58580a94b06cc2fa54a3922e1f4aa50c5cd0319527e36d82aea93b0a5ca4c949b8f920dc2a4cc2970839525e2e4861aa92b03fc8e45493856a1102a48c56b0b45523e0c78420a91b06cc20f548b80e6009a9b5c70126d549ce3e187a907be49caa44c4c90fa2464413354878cfa15aca4054858ea61f4aa41c197049552063e988a90b4551fe211947d89260dc2a3dc1b909b516160758584a4e749cc3ea54738f521f422c2c4f128f251cc2c2547989461984075819d049d51de09583b0a8eb1a8498054739146207a45cc8b9124151c63cf87d0a8df15cc32b546d81fe0962a35c5f128d3013c96d546783921e7c2285465857a0eaaa31c6d50555518602d85330dee025491f8510a8bf1b349e55287844a4a1a8eac21b0bb600ec8ea84fca8bb1b5402182aca8b70bbc9e55459a68215540f880c0a68315549a052d58da64b52a2bd3ed080221aa401c057028a023a2b7c217279220c404b443b807a4fb48ec862083b309e427087f50fe648343af90b124664a642888341067210ec21a81d9100617ac2b787e0a33301c48cc54558dee0ae2a29d3cb02964922a28c455012d513e0c183f2a5ef01c497b8206a89b1b0401787f50fe648343af88c705264e1425183292891512e017814b24925072002c095000a025aa24c6eb00b64e1498e83df097e0e4c4298802a88f024c22a88eb251d511603a88bea8871be4a20c6d50e514c1e018821d260e1882a1fc02d2632491c954543d82ee2b929a9c5df26a54a9e03992a6a8771bac38b52298dd648a2a1cc047259207148df92c2a86f07542f554358d8200bc37580570fea1fcc906875f118e0a4c47e9385263a0f7c2518387071a21bc4248354a49b00b429f93b29027012415641dd8fe6204c3af87f504f64f1c217817b0d360adc92681dca8670ffc146543185e21b2c202808f285f20c414953298d9a4ca2a16c30b055d1dc63b883f2a857011c9b952c9808e4b22a14c6e100a24e9aa13c04d0dbe106415754258b522f6245ac8b50c1d508e049845511d64bc2a10c6c1251d507e0b785bca83b1b049e5541b8dc201442855419812e4d6e22a935aa82f1ba429a802f282b1b04a06541380620252987c6c1261d5046941931b8056015c98d540f80561b940a6940da506024aa05c21d012d50262a592e2a80f1afc9fe54058d9a4ecaa01c6cd24660cdc93c54018da6155c97153ff80a24ea2284c04f0a114ff627e84fb0cc2170c9fdc587114621c29fcc34307954fde36593caa7530c2c9d453f58da64f52487c6f1121d4fce03d9216a7e31bc447153ed88024fb29f7c6cd09f54f6e37e93daa7c31bc4015813f27c14fb63658292a6771b3499d53eb8aae1ca29f4c3e908a121ae435846ca7cf176c9d553e58de20ae266cc453085e33629f1c6f100b6051c9f0c38f27bf024c9eed24b05714f6e2a8922aa7b31bf439453d780ee4ea29eac54d0a0d4f4e38582d2a7a314b438a53cf8af633a28e7d1cf09f54f36034815b01a24e029e5c035068648ca9e4c03b07fe0a4a9e3c063085e4c729e2c6df055d4e4e9c988e6a7870fa4265845091d30f2c4748718a783190c30e53bf895246f29dec1b3232d4eee0f2818ca7730c5c021806d27514ede36a82aca76b1c2c8e947e9807a1b349d983ff11261fa414953b38bb613f29d8c7970bed4ebe179853d27554eb6375938aa7571b3491991d909f9240e48188c6a7531bfc36a93a785aa0b4c15791af05594e965998aa303a22b4a9d1c6e105594e861b282aca73f083c9ced2af0c0a1f8e3f18898a737010c1545399a3ea4e5e3608902a72b48344738712a7274834149539180de155405f538f80de24329c6c0450ab602fa66dc453085e336a9c5c03d0d821c54473920d24664e2619b92a0a70f1b0438b5329807a13f414985d326514cc63759330a70b1bac17682b8a707016c1769318a6af1d7c9c09299003a4d5a9b6c03b26d94e0637b80670ebe4b7415c537f87521c148f9533383024ccc94352a787524a9a917c8e723be16ac91741dd82f608340ee52af80ca4aba447c7630c421eac43a888e866b0d843998334a6fb1a2c9bdc81111a54de61f4841aa6ef0fc4933537586661ae29b9c5ef0a150cd60698334a6e31be496751e18d8a032401b834701e2478427d471b85ce1c6a9b7c579245d4db62ed84f8a6d747143db5369903646229b3c48904b14d9635d8710912b018c44a5331a6624c2a38dc71b26154d8e8ef936191ce1c629afc8e5251d4d7639788d8a6b723ac38c471b8ebe1c6a9acd1df11ce48a29abc42704094d5635e8716a5d300dc97453538d9213f29a8c1d30a21319e5ba8ceb03a2319a9a7c6bf12294d361c082b8a69701143698506a5634ac438c534987d606329a3c31100da02fa9a2c30d00da4aaa38dc8e50e331c6c34987188a1317bc284534380de) (q (ReplayFast.packedGroup 6 0x20cc479885925fa1cfcaa58e9d2a923aca74ec38502820f2a73dc045048608fc795857f1a1633041c280a902623aaa501c045140639ec7954a0385b2011417982db140615fc7c089e71e8527b609d92149227244c78c49e78dfe0b4a489c2430482486c453804d0086122c24b8375122627b47498e5f1d0a1b144f38e8d05a61b8c37f8e9b05fe54da4f3c2e513cd27b61a389ed1cf715fc501cd0b0ea6351a4f6c3471ce227b47a182d30dfe3e0417f8cc493db0e0c1728cba9227013402182430482486c01482d9053a27b41a38a031ce23b3c0a589131e860e0c378805b0796215415c491385b2090c120921b06163dac7c082170dca39ec4899309000939ee2a48f7e94070d1c11e857f0d8a4bf46858c051a3223d41c1920f09f613fc0ce8ec91cc60c2c2a08ed693db0b6402680430486090490d8e931cbe3a1436289e71d1a0c2c74d86e52a6d279e1c186f100b60ae441e91df1337493474c48a78916125c1ba82410922090c453899b04fe0a1c90d897913da009caa989e7068e54fc74f8e8d075a0e0c50649e789d2125c11e84911d3a3ecc7c18f9113ce0eb47a68383140603ac4be49e78dde00dc16c8309061639ec7d5814b0a520174a11499b914e122c24b8375048212441218f612a76266c1d682812aa1266ea9d8241048608fca9e955913363ecc79a8383070a00d47a68ebd050204c4013813d0d5a279c1698fab05b255024cdd53d048608fc09d824104865554140802709ce266aaacd53d048608fc74f838502763a0aa9dd5592a763a72aacc343068e3cd2aaad555070a0e047a755558caa193c32486531d5a0e0c90a5547848608fc09d4f618916125c1ba8f612a8e3a3a453c48b092e0dd44538f611d1e27b4aa3cf27069a0904121954d0afa15fc7ad8f5709ce009c14086a71e7e141c2ac85571cda0c7c16f89b293db3a3c7b0848b092e0dd4120823d048609fc90d8979004e3d5c16c84e90afe1b1401b8f5913da261c070893f2aaa293427d80b7112639b43fe9546aaab149c2948f5f062e39b2918cf4307023aca4bcc24104865552453c8a70916125c1ba89790482090caa98345068e3a2c13f921b004e1a9415682d92462552c52f5231868e13a474a824304820d14745921b1d263a3491880670dee275c72f80310a524f7a918c6b30d5a125c2489230a7bf090c11f813b23960dec09e93deaaaf492c0495555855a09fc3528026aaa7122c24b83750482090c4f8955193e6009aaa7c4bb09ad5536120824313d627b4013554baa9615f42bc8e92aa973a5c2bf8f7a933708fc4f6899b023e3acc2bf8e82aa87396c2ad8f9d9f3a0b6c1788e6a9f3b3c941728e689cb7396c17982e71e49396e79982db1e95275e0b191ca914f09041218e9d114e009c13f8f350686122c24b837513e1229e245849706ea25e47a68e9d0e96090c11f84e709d23e0c7c880370dee019c4538f3506861b3416d923313ae20ba453cf4d09d23e4403386f709ce3e0c01b86a5048608fc15682d9114e3eac18b8e7b029614a404987f313af1d7c9a682b925823af2453c2d91e9a13a47c880670dee139c7c180371cb6125c119823d0922149c35f95431f3a483c44d84fd09f64ba428886610aee170c33b8811114e168c0878381075625f407589d69f3b019c37b8243047e210c475930b05724f4475e837b1f3a55260b18130aa871c3419149798482090c140802709ce13a435295431d3a3e0c7c8803712f23cd415682d906120c2c73d8fab0296150402e86e9284525e62738f83006e1a94382823d068627b44bc857b01c63e744f38fab2a820b6417887290aba39eaaa0c4e71f061b341a1803709d23e444da83111cf614a4aa049e7926213a47c884e71f06149c17988c713ce26d441b80b708aa39ecaa3c05d0125550eaa1953eaa8b0bcc4815543868a27caaa0c05d28a554fe35284e909ce54fc1a389f2aa7f090411e8e931d2a3a2c36282ad05b20c241858e911cbe3a6c018854100ba1ba438a88e711d6477c22a84fd012a174c1048217037e3a12a9ec2410486275c4ea8026aa770d147455539827a472aa9bc2430482486c74980290086013472f8e850a821c5447584552a6a085c7485535848608fc04b8803027a04cc74147e38c061f8c95e55338e1601eca14553181d60932a97c2bd064554b60d9822caa571b6436b85f0aa531a0c3da81fd0c39549e14182810755549632f9482a76306ec9d85523a392011ca6b552183ea07ec013551f8ce61f0c11a865f1021547620c94eeaa370cc41d855198cba53123cdc78d0f361ae2a8bc3c5011205628c6c73d0e764632a83c329022a541aa8ac4cd0d0607f413855138cde19cc70955118ad2158437e91e6aa1f197c8bd550d899a07a4136550b8d0607ac13755098d0607ac13855078776131c3a9919aaa0b13340fc826caa07197c8bd9501a3b61a2aa7fc5af0ce253f632f917b29f7476c34654f98ca2193430e447384ce0d5e412868a86a70d5c2398352a2f7129c070824ca2e719cc33a8ca0a02f45cc80b852922f546368c68714a9ef0f4c0ba54f58b8618942f254d78cd6535aa79c3d3076553c60d58420a9d3127c1dc94e8a9df1b7c15854ed8cd646aa1d9c2bf06350ebe1d9848f075d53ae0d692c4a99f12aca6754e986520d52a73c5c310bd539615e8452a9c706b42f954e18cc2) (ReplayFast.packedGroup 6 0x1aec17f85350dd250424f4c02913d2052c1a38f8f05fe340c3fa885707960dec68d804f1da2551c75a8f611005346e68d8f789a071aec32a82410c9e1924329824323be4834148933d24363de42bf854109f527a61a38243047e1c0c90085210a96340c726813b0752346c7c08f4305fe27a2726c3471d66346e2bf8d449a07052c0998f8105fe24be9ad931a8ec303340a5834700fe229c014848b092e0dd43b0857d2a963e6c02882ff213209e4a0e882f106620dc42c845507960decaa381731d6e015c49788028ec3052c1a3807f0916125c1ba876093d3016c37593de93b714842a394451f1d217641b845500091d860bb8af6819b052c1a38007114e00a4245849706ea08f424a80cd050e09e436382f1279620bc41b84550f7e21743b084e100ba514c04785290a5e3dec7d0804f08463b4c2028bff1a32037c0c887d68ec31efc17886c7279620dc22a8833100e20bc13c814b068e01fc014848b092e0dd44f485210ec2023c4978173288a276a497c029047a2bdc559892f0afa552c06f804f0fae064476947618006015c078857d0ec127a617886c7279620dc22a8833100e052c1a394532636000c078857d2a963adc7c5854d2889217606682f10d8e4f2c41b8455000e229c0148243047e482c4f494532636017402d8eb510ba3d124f4c7bf05e21b1c9e5883708aa052c01489db00ba14a4299808f1efe013c76a82171ee1276e2458347092e0dd47ca82870916192424a86531f1a14fc7bc804f08463b442fa84050bba346a4cdc99b1f1615147c6499b8a5e14cc7cc47619d6e51147c540cd82960d1c45380290916125c1ba8241048603343b082d91336486c026829d13b627a42bf8f6b1e863b3c10b805b011e1fcc3af92610f763e224f4c23d180a3464324865313d206742f98d3e93d33b3c3938d390a7e3b524edc64909161f324cdc07f063523de27d924701251d86066834700fe122c24b83750ec23e746624761914e122c24b8375009a518c24584950f7e107a066c3470916125c1ba876105f63314003830b019a23ce121823f10bb0ea409d40cd8ec2052c1a3807f114e00a475580cd019223cc3fa880501e215fc795855710b923ce17d80291a06200a42ec07f283d1d863b0830b1e511d86003814b0482090c9538f29243602042908eb11ed604ce2bf91e0819b122c24b837502e642642be8af6800f001c09982fb1d223dd43248655114e193c3299185092e124447983ad000e04cc17882ff05f6266c1d880290022004c245837502961d8478980cd0afe552c9ed8f78819b1bfc1a38af71ed60d1c11f8c73047a301411986c525fa23d447b8809241e217427f84fb019a14849008e568ec31d847c086c525fa15fc29488ef91ea483c27d47618dde13841a3872d0dfe3ca47b586d50d8a4bf42bf86b911de27a43b087d8933701447944133800e229c4cd813309de280c1e6c2ef1cdd04ce4cd8e5f068e3934245849706ea229c24888f307623c640148233047a090c11f8e710d8a4bf42bf88f511ee30146398809241e217427f8133019b198c087837b027a03c41e680cd0976128433f8267104e206c40885d70495266e245849706ea229c24888f307620114021953b1336058caa58d449337090c11f8497092223cc09983b0800f125c24888f307620dec453848b06ea090c11f8007133600a44ed8f351cbe01140218e932a763a2c36283cb24663d3690688569e6b0d1c1e5885711e2483497e82911407280c02880451cd1280e73880431e55276e74f8e7d068e01147c2857f198202a457b4007892e124447983ad07620dec4538029000e54ec4ed86c7246620cc42c83cb092e1244a9c83b0800f125c24888f3075a0ec4453848b06ea090c11f8007133704f40994007809a090c120921b06f600a40038a0313363cd41a383cb10ae216c478845525fa023c76782171ed53cd674985291e99266e12182412436266c0494a0386f63a7c7c283470afe33041858fad0a8223a2003c2430482486c5018007012e266e3fa87f723be21641e583471d263a14362899a800f090c120921b000e3cd27b0c2171ed9001e0038217043a3b52003c72d1d223dac1a3857f000d3cd676c82171ee9280e02e85211e9a3cd45018f929e9b14845018e949e6b0d1c1e5885711e24bf47bc8a038e1648aa4edc0290caa193c32486532a763a2c79b814b13b60f2c42b885b11e2115497e8f2b009e3b1c4898005011e148402e8a029227085c79448f3922623cc7794ebd8cea11ca681c21d1e5d280e915933c93b71b8c38586ff1e5a3ccc02e86bb0a6a5032479ca03122623cc16c8f9d05e20bcc16986ff1cf123ce47989131e3254ec148883310b23a74121823f02763aa2479ca030916125c1ba88a712263c64a9d86490c9e1954329918500523a2c72f86c705e248cc417875f11e63a3402d890e91e71cb474586c700520bc4919883311e61cfc90688e7106e115441782790022004c24584951d7a3a6c37f8e9113b63a4caa584df1a061f643b086b90da23a8420e84011a3d340e3778e9527b63a64741821d1005276e7488e8b04f20044009848b092a013c3698e8508361ae41ff876113b6340c3ec87511a413af637287150a923a62501ca031d1139ee121823f2a91280e45380450916125c1ba89131e321cb4a9d8243047e280c73d86c70522)))) (q (q (ReplayFast.packedGroup 6 0x174121824124363c040188497092208fc10480910fea477c09d83ad06163c3c9638231284e3c723f1c5db0fc51cae5868b2b0b0b0ee457d4053aafa001c72b872b1dee014c16c8b6f2459014e00386492afa090c12086cf0e921acc35a80270052395c395928b0b4a3bdc39c8497047a124432980531a2e01345b7829d075a17e4a0f87bd237655546bb8d11183a356c6bf85851b0d507e29085512a8e554caac957b0fea477ca34941f2a6b54d47bf557b812655ec02e8f6caab3025c3fa91df28d2507c7c2956d1ef151a67ca8fb50b3a3b02a0fd353258e3b52029c0070c92122cabe824304821b3c3a486b30d6a009c0148e570e563bdc11e84950ca6014c20e941f0be20314104852128d23a2c7958f2f1e72001492392c6a8d35564a34541f800e395c12182410d9e1d2435986b5004e00a43958ef70f7a46eca0f54698aa251a4abd87f5241a4fb47c3945f1d4155f63e48006aaf7024c04b805d043a3e32a34d22d1d223db47b58f2900ba4d863669452a45b0bc417d8f28a3774f6c45f922d237637e2916c13d1e423c149208f0e9caf1b3c32486530aae51a472b85028e573bdc94580070e56397a6acd22d01e11cae7388e7d092e12443958d17075a345c73583830f9239bc13f8e710c92194c73f8b6f26c2013414e8e630bf2177c2018d58a6c309041218a0d004d2dbe245849528c62dbc4bc4d1789161254185946312f21e4c5b7c04d083d1cae73e8e69079a1b3c73493610e921cac366834304f200dc26f848b092a517c4178e6f0f9255ec73f841d0fb210043778b6f1ce613c42a88d16aaf71f2473f87632af31ef474053618d9a4d84a2d8e6ea6c31b341a18037106620dc403920f1ec213ec73093db26c239caabbc02f00563a2aab7c2f128bd5476026951ca517064cab78f12a4830174920928aaaeb0bec7b8556f8df247e400353618a4a39da45fc8bf0a5214fc7c648bf9ef214cc7bf4193800e125c120848b04864d840c988bf24360dbcab148bf8a4222fcab795738a9215047bf556f9ce6149c738541da83a15042a38f7aa83b39d429c8e70941715242a38f9883274d842908ef7032655bc2a485351d3255c47d28a0b05fe3cbc75c8343283a3d3474e557185fe195432786490ca64cf47c986c1283a1b949ca556f83263bdc72f8e7d1cd21b9436082f3272a50720c9d3610482090c90d81931ce214f473b51f781d62bb20c9c2430482486c13f85211dee0bfc2a085351d263de427480270326282e24b8491048608fc09d91f72455064e0268ecf029600ac7c28497047a12441d88eb30192015c1c28a0b19a63074503829d1ab6064c0cb85eb0fea023aab6c59d1d654d869b08f0eaad73e949888f7eaad3015c75c55678ebe23f2ab2d2412a75558e36c8098aac30decaa3555f96fa2f245ab829901d62e2aaaecf79282e3caaaadc15102963a5aaacc14b1d11505e02e9416aaa705140a58e82aaa305dc8e5554b9ce639f42c78e74aa931c048fc553785e650729b0cef70482090ca9b93611cbe39c490d8e6905e6507490688e70486090490d8e6905e61c629b0cef705fe4d84749871900560bfc4758455000a54d610e8f6aa6c33bdc17f8241047a090c90d93611d161b04017871911ce23ac9068455052654d41fa8209042608647438e852a83013c948536185fe5504a0e920d26c15506121824124360bfc9ad802b000a0874794553f812e00140a88e96aa6f54dc77b553daa7a1c143808f52aa7b3edc3848f4eaa7701742885537aa6e3beaa9cc241047a01340df55378d7e090411e82fd2a6e1c5c8e688e711d6477c9068455288e397c731803728be13f43108e690ba639fc0268419038954de17e93610dd61ba417e82410486477c90688870e3223ac22a94471cbe39cc7358e6328be0a04734804d09d2009aa23c031043a0014a9a54118e5e493a96fc6a90e91478635f86c11eae0144793518585420dba7d5c05d05ea3eaa7d9c2e91f57087404a4f9d880210c45084f918482090c96f4f838b3a3aba677c5db19dd3cd67ac858f1eb5395e3c885f49c4320c4047485d90ba0a42453c53f1eb9001e0038ef69073053c2bd8af6800f001c78a40cd891608f424a8c051a7e067420d8d18800f229c245849706ea19243298007019a38841a38e57008a01042f98f3501563e0c5018f7f10723decaa5814f15ed20e62ae85531f0220e47bc4f83868e15fc69f8af71f2205040a78ea513ae3b4a79ac6530c92011402085f31c420d1c7c1857f1a7e3e4476a8f35117e3b427c8c5db1e1d3e0e0228f0090731b1c17986e90a6220e27b0c0c9028203c279ac5251a71395e0668e669c9b3c142938f129c4300a472f804500860104749953b1d163a147268e9b1c42552c7428e930c92194c74c85f30bb634fa710ce851d261924329855d24163a5474c85f30a4a176c7104e4d85e6231c41b920f25523a6268dc527251d27a62908718819b0334744476180ba090c11f813b07523a340c8c2e50dee4f7a066c007114e00a4245849706ea052c066876113d201740c88d031d76551c1bd83a91e960b9437b82b927be20f4294920d1f020a440288f329a07017435d82ff0a6a511a0c8c05d09c2052c1a380290192340c68d8f8100a2013c7998ed704f20bc4148882f106620dc3eb880708aa03b40c8808e9a37052c29481329a07) (q (ReplayFast.packedGroup 6 0x1bdc9ef8eb09b573bdc02980070326223c52583371b564bd47ba858f1ed936ae6d587f30ebe1fd477b8343066e00ac02980070326223c52582fb1daa3e542c78ed71f6b4bd479b4fa189ce12543299561249d3b5e2c784e123be0cdc0158655048208f432786490ca6090c90d92f51f0a13ec34986990d923ed42c8951d242a3b649ef8f4f06163b5a7cad1df06860cdc120823d04863cb490d8f7925ea137c27d8f930d321b244878f951e8a54741858ed11daf2fcc06e8f769dab3bdc17d80532ab6064c4478a4b00ba016c7a28f2d061650f26d5cef706860cdc029955b0326223c5258dab00ba016c7a28f2d061625e40268f6d1da20bec10b80969b573bdc01580532ab6223c04982fb1eda3bdc17d858f1dee0cdc0c98053111e292c00392f51ee9292e120823d04863a6c73c8f9b1f1e00acaad852f09c2017476a8dab06863ccc13f921b0ac63e046208a4b149a0374013804d1dae3ddc3fa893501253dde8ef85eb032a13e26d5ce9b1cf23e6c7c7955b1daa0174297802b048208f41218f771e6609fc90d85631f02310469c8a4d004e01341508ed71b56065c0ce8091248e13e27bbced500ba14bc0158243047e0bc42c7809328a63eb43fa8693100a3d8475d93df02760ea47a54ed580ba14bc0158241048608fc2bd8f8124363ccc178834301261fdc42c859125f23aea750c5451f45223e0c9888f1e25276e29d95532add223e4ed8007092e122c367888f0e5e3a8418595889d431b3c274872f249e125432988c10f5e34263c28774911f4c0c4474cc7998e3dfc29d8f98998f14fc2a28f7a911f223c90b8243048213a44ed8281004e00a477b8cc71d223a4c74c82fb288e1fd48ef86210f7e3a82663c88f242e090c12084e913b60a04013802900a63bdc6638f7b1ede3e6417d94470fea477c31087bf1f41331e77b8053111e482490b8243048213a44ed8281004e00a4003823d1a123daca9a82fb2a7e1fd49068ed506160134aaf88c1198e479276acf2b27da1f247c34d099dee125c245857b1a1255d4679830b06de3cbc1a18d449a1315ec77b86490ca61c9c3df8cf30be20bec71685d91eed223e904921713b639f47388e77048609042748281004e00a439387bd0f7e23048f28e811cfe109c2fe86ed111d33be76a821d1d99331e0f8822c93b7276c981958700a6331c73a8e5f13b6001c36784e90482192432982431a121cbcac5827f2436009c738804d0e9215ec73182991cee17cc677558b800e276c684872f0d9e125c245958986de1d22684ccc71cd6014c72f89db1dee125c120848b0922090c1d68e7d0706562490d854d06de39a41a18d08ab1339d472f8e710af635faac3ccc71cd63bdcac1c2e31cdd331e77b8cc705ca51a617d8f40998f3bdc029955b13b61bf400386cf09d2125c24594691d1a016cac18cc723763a4c04987f50fe6477c3af890f1d3e1cbc3a4836f1d3209fc31086b90f0a3a82ac2c0932496243aac1d46900a63a5c2a28e98a8d3276c9819468ab03013c76953f9a7f23caaabcced3042e3dba982c05b260a243aa34cef700a6556c4ed86fd000e1b3c2748497091612543298cc728d21cbc3a4836f04fe1ae4ab0c7850f7a1dd2a34c02b09d20904121946904fe009c026956100b6024c3fa87f323be1d7c4878f9f1f0a3b642bd936d1f495586a348243048213a413f8027009a3d1c7a18ec90af655843fa91df26da3d22ab0c0972ab308647a45469805651a47a38f431e4a517caa9d1d9267551a6015805b01261fd43f9920d0ebe243c79b945f1f09395e7a38f431e4a15ec1a18d38998f485c4edc50d00a6064c77b84970482122c1218e9b1cf23e6c7a5802b02960b9402d8cc71f5a395c7c0921b06de3ccc18f834315ba05cc4ed94530d264f7a72bc05b05ca052c015857b0a76024c3fa87f323be1d7c27d869311c60ae4ab08eba998f016c172814b005609041218383121e20fc421885908aa0f2c04983430a763ccc90d8f80937314fc7d140538326014c789493585f63dca029d28b1dee001c24b848b09221b3c029836f126a397c73e89b928d239cc663830b075a1674aa38e60998f39f437782430482486c7388037092e12442ce8e771cc2551c1d682d5084e55e439485210c06223c73f94271cde222c73149b99cfa090c120921b092e124437f86fd0df63e4473583ad009a0e0c7318e811ce639c432786490ca639dc30c85f30bb6180c6c149359dee395c24b928b09220ec44dc86ff0dfa5554abf893505ca334a4dcd5591dee395caa98497251612441d882430482122c029836f243646ec13f80070d9e08f4324865328d224d416995551372009c150804d0be655fc172805b17de331c0498ccd0fe606743af8ed927e23a924dcd55513720b94abfcf4f1e8a55f62ce8eac926b4a2c72b8ef72aa6125c24883b104860904245805306de09fc14c830b004e555449a546984fe090412184e90aa251a2aacc2430482122c24b805306de486c13f80070d9e148445f84e90dfa51a601382990e5124d60b789349caf122c24b805306de4a2c2488e570a420204a0fc3ad2a8d46ee01580311d25395e9ed82430482122c24b805306de486c9458ef71e023c14744803100ba052c72b91bb113a1ff404982fb1df546ee78c93db1e0a1bbc120823f2a7617f41018edb0c0a3c3a72bd3db1e0a) (ReplayFast.packedGroup 6 0x3c047898539127d03ce32a864f0c92194c74a83432679014e2458497019a0dbc78480031dee001c24883ab0ec203ccaaa93711cb625ec1a189b52a6e20dc907805325d248c2029c14f0db201144ed892d00a602dc28349b59d760e047a5497b9e4a0e0475540f38ec2124424b83ab091603341b7823d01e627544bd80eb1401216e7928e5b26163cca079cf091dee1d840a78491092e0eac076848b019a0dbc00182410486276c42d80810a42009c0798e5b136a0d0c79585391e6526d657680a9197503ce32a864f0c92194c07992091369276e120824309ce0114013485b9e123bdc3b0814f0922125c1d580ed091603341b780030caa090411e864f0c92194c1218081004e216c72d89db0aaa26d64da8f4493b7396c32a864f0c92194c9048e57136b0b6c99e485b936a27240548cc88ec3124424b83ab01da033478480031dee3a547468e831d160b6c0a4838109d2090412180f31f22009c90089b7016e24ca079c0f3160e2b7c2d380b1160903ce05580a91992169c66540ed9e12216c0768491092e216c1d58761091603341b78f0900063bdc4ed89e501e615ec52589ed068634e405588389497292caa649e58922125c1d589db029e090412180451f22009c35a89e50eb65552525c34313db164475549e5926627f405b9543136d276e12082430a4603cc0228f91004e1ad43ad955513aa0d0c82b485b8ec2122c24b80cd06de3c240018ef71d121fec42b885b127e14b42918f80927f396c0a7823d127e26d44e480a9279e3c024e4cb2f157a03ac57a49b5816202ac5588ae501d62b7249fce5b029e0904121893f004d216e72d814f0482090c022802710b624fe49f8ef30686014c05b892c927f2794447c3431de5216e296852b1f45215e003848b092e03341b792f48ff7125c248941e8ec3122c24b80cd06de001c0c9c6a50d661d220c8c3431e5503ce2c88eb281db164474140cd9e12090c120827f0006010c01380811dee3a24121824104fe010c013921b1e02053c2bd8523127e293405b89c91dea0b8c77d408189d23c12029c241048626cc4da80268007125c2488243047e014c44780031f164a2c7cf8081075a04ec2ce8eb68103014c0018e75111e3e2c02e89db1dee556c74b824104860a0404080cd21320d0c7b780f301da009c2738f7b0a524d82076c05d01da013c2948f7a81e73dbc76995791c4250ca076c3430126514c3fa86cd241a3deca199580819b3bdc0298193111e292c37f928b092e124418582d32aa20ec2040c2fb1edd000e3b089db01023bdc0c98053111e292c00385a7000603342bd8e9501e613e2066cf7900ba163c2c88f851d661cbc37c875b075206447a1400381021d844ed85a71dee014caad8193111e292c0038655092e0904245864f092219243298243047e139c90d836f25ea13e43fd933d1f260bc41a180cd0b26215c42d8eb5100a483422a813b051a024ca9f83ad00060a040768027032e013c76847fb8caa193c3248653048608fc02e858f0b223cdc90a82f1068604ec049837b0ff513e627c8e9493b709041219577243646ea3b0c0811dee064c029888f1496001c24b82410916090c72f8e730af639c490d836f25ea276a040c0071dee064c029888f149602043b08e6913da4bd437c872f04fe39cc12082430eb6164473083a91cd6297c01382992b0633ca3b0c0810ec127b64ed8e728ec3223c739876113b7163c73e47618916125c143836f1dee001c0c98053111e4bd4525408180a6223c4cd8080819b090c11f8e9d07964b0475a40819dee014caad8193111e292c120824301023a5406682e505e23a3476b8e8a89f3163c74f40cd9dee090412180cd1d16486c8dd858f1d3e03ce2c887611d05033602e80070d9e00bc04987f523be4fbc749858f1d3e1cbc7d08e8d0b221bdc9ef8e8281033bdc0c98053111e292c0038497091600ac040828713b60dbc0668f7925ea3b32066c0531b563bdc04082f10916125c143836f1982556c447823d180a2bdcaa68d3902e6013c2808d3f019a3b44178802b048608fc02e858f28a6024c34987f5241a0a3409d93df033a3b2476c82bd26fd020677b80530326223c52580070caa125c245864f0c92194c040836f267a163c7da40819b5600ac77b80532ab6001c0c9888f149603cc04082d906163d1402d80930fea1fcc402875f1ec2243c4f640818486090490d80810ac233a2040c2430482486c17280811e8903ce02982430482486c6d5802b1dee556c02e8cd5112e22748ef88050ffa3d84079809301220b6417282fb0412163c76a84f90ba60664a9c8ee29dab3e1476a8eb29dc73dd476492a71d49335602e80531b5600ac77b955b0326223c525800719aa0bec049858f0fea1fdc40288591ec23b8c4f6c30b04fe090412189ed25ea0a64013872714993b8e0298ef7048608fc57292f902e53b569538f4299ab00ac76a8cd493db195424b864f092219243298243047e0eb44f64ed7a4360202766c58f1f0902062b0808099ab01740158cd505ca3d047ca87f501223b3444688071dad3b3610482430482486c7b5823f09f613e434985d32a7654e42fe8ecd0406082c7714f95900a3b5e7b08eb1254e163c7ba4cd58486090490d8f6b04fe08f40498cc117e627243fa802723be013415084f91d9a067466a4ed580ba0b641858f410b22))) (q (ReplayFast.packedGroup 6 0x226490192190a1539e6130937f1cf24aa47b94e799cde4b0473c537f85b21b6c5e68367009a0aac24584950f26107a68bc3671a2d4d867a08e691cd60b7473752fb808e05c2484c9db1ee91f9e3f38908a5f31c141ce92cea5df0e749774f419e820bd41748f249e833d0416f8f289ee73dcc17c8f28a5530c0495452ef8b3a39f2960c2f7060239a2954ce7905ea3cca76dc1f10455276e2ce8eb092f3089405d49398db60db41564761925624e42ce8f9e84c31d8497d826100d60b64120823f1db60a0438386ff268a276c79082d5266a3c6478086ed084e14842aa92a91e1e3c1410192870c0608249778ec484c34bec3b0826105b225e476dd2f91de925e696080410482122c11e84910c921254329828100da1bfc4ed82d508a21eec20e85f10389098616c92fb1db64be477a828100da1bfc4ed93350aaa08ac1304761a5f23bd403682d91dee000c4bc8760a5f33bec16c82e305ba4be297dc2d91df63c4c17b82fd25f33bcc9608ef6a5ab056c0b0800292f30db44bc52c180862f32954c64f0ca6155430c528b8d9e4f62924c5911d51098632786530392186c32485f31e0a098478752458482090c35986b5004d48c6380875a84c33b141308f00979b0d9ca6642618c0a176c1078bcc84bf097c13088caa0af0dec82b51e58dfa4b5282bc75f05713ed6015931b019207560ea87f29f430b941c08211085e200c92582b69f2b1b5418a87289e9b05b42dc4ee3809649a276bc497091608f41218105021201241b84ed5808e040a766c169007e02fa74ec24104860a0403d80269d271b3401e924924653a1603a85669b570e6c6d5469b85be024a0eac27b10161d7c15c82b702421a6c0ea87d69cf70b7c2a386eb2829397e2c88f049cb70e045834e578d02099a726c0752a8d388635d82ed0e2936ae121823f00e604ea674d41d28463dea66acf5b1f3e243c7a34cd39f26332e7778f4f00a63e92525d19509ad28067af85351eb127fe49c892a93db01ec9e949d790fa134a4b9c5470d820be4a07484d909a220249cc593126316447c9492b8caa193c32486531d6e48542c78eb4922318ac0e88eea90ab54dc7a683ca89f30e0c97d890e81db1c0c96740b18e5e124424a86cf249e1ebc22840a98a662442029c2130c0a5182003c0031dee3a240a0814b1d5201a47334003800e000c0298ef71d12050442a4007800e000c029883909f202a405b80b11dee125c120848b048624ac013827f06de03b4496492b80a6000c0548553000e20e427c80b9016e157429082d91dee125c245823d125224ac7448f011e263c1435f893906de25cc075893092730b641848ef51df6019c49c8461057525ce7798f01032700f4366819328bd21564eb8ea88153001c001885500a620e427c80a90b712156120824310aa1a94353802690ab001c0018053107213e424b82410916090c4b980270d66215418b958890ab090c1208973004e1acc00388550e91271e79b859d1d5521567448243048225cc01384e91f22001c0018053107213e416c8ef7092e122c248833706de0c244e388551ef227b41d68f851cf655b24e3c4970922271c2748f8f092e12441d68fad1cf6167475d485589d2125c2488a01075a39ecaaa89ff0a4e3d1475a8f932616215474e4a019f2227b624b8491138f275c1d592ce92e7001c24b848b04fe1ad4ac448398db201142ac850689f313e402980031dee125c245883904fe0a041b78e5b136625cc1a189d705023a3424895271d060e044db4973847a25cc13f8e8b01d6271a41cc00313da010401488391dee28047448f011d8a54dc41b920f25523c3a500c0431de527b641c8ef70486090401389d305fa3bea4f2ce4d1e0120e678984f980a6000c77b8007092e122c24886cf0aba1ca437c86ff1f220eb40218e7b06de5554669849709220eb468883c31ae5064e8ec84fa81034e5ca9b4053800e014c04080ab8e0a47e2040c00300a60a044ed8ef7048208f404080ab05b20c2441c81931d163a6c74f8e931d2200f436085392622239c8ef920d09fa0a4c8fa85d307ea3a1402081c483273bdc00180530502276c04080ab05b20c2441c89e5032627b407941939dee000c029828113b60204055848b092e0c241b782d91072279400384f9032527961408241048613a438580270162480241cce971ef63e7c7cd909928be1b9435f939481573c2400180530502090412180ab0086009c274888e81573bdc00180530102279414089db000e125c245836f0326010427c870b27a60dec525814f140220e4055920094033e047958a0127f23d34a9b4a4b9d363a4c29c8a4a94033e041798f2a89f313e4500857b107202ac69c85230a723e3a500cecd1ef1064e12082430326009a4f2c33712f228044f24979808625e2500c28113b606445008539157b3a6c1a18f3294030a044ed81910482090c50080f309d2009c0208a4b06863ccc79b86e525660bf47944a4b9d163a6c74f8e8505e61b9498b85db1d31280628684f913db0d0c2c78f3693cb3a5c1a1909883230644749493f8dfe4cd2040c4970922014c37f800306220b4c1d88081111f3c2478288578b1e3c623b0cef305de3bea040c5552489014e02980810ff503b64478e888103014c076800301023c14066c54f2889020677b80031e120334245849706de03b442b80811d12) (q (ReplayFast.packedGroup 6 0x2c47418e870e0e1fcc85892af1d3126fe37485350006015478a849709220eac4df802b1d1e3a0c74688fd0b3a210c74f889b0e5e14449188e990c063a8a4dfc491092e0eac001853500aa001c0588f150caa193c324865301261fcc3af89bf1d5e3ab448792150e5e276c9188ec293b7490475c49bf8a6a000c02a80070162024c3f9875f0922125c1d58f150b3a26fc7b2872f24623da49208f5c937f02c429a8f15261655fc397875b2a7a49047a448e38d7e13ea1e6c00300aa001c0588f5f1d363aec01587e301261fcc3af83cd1dda01dc7a5880b8dee238a1e6cebb0006064403f81c900fa16747d68705063f47e478a41218322000c02a800701623c5424b8491047e494cabb89b901261fd43f9920d21620f34270831f06f60eac1648077057e04847af8f331d363aec776827928a60d0c06485eb0d26318c0eb851082431384003800300aa02c4abb80930fe6202c85886e90a22276c7558e8b1dba032409081d703b626fc3eb49db800e02c4a0b43cd9f1e3d6407988c71e590c7e00183cd00fe0c7c16380070162276c5009417138d28069678f1493b7000c03f831f058e01dc0038055016255dc78a81911372024c3f990b10fea483400c8f5f1e663a6c75d8eed28be514c2ce88cd1f021b2c7d68fb126ba3eba4dcd25314021f8c7c78e950a823de4ab195708fc714d42998fa2879b02c4003807f02de2ba20c8c007000601fc058807b00ea0f3418f819102e62ba20c8c07f000601ec1e6831f092201d424b83ab00aa002c0588f1501da23640c88f4b1e4a3cfc74687e31e8523662a592da8323000c02a81911eca3eb479b8e9f1f0a1f8e2a0944a832355dc929800300aa001c46c884308aa024c3f1838f197626e40c88541157926e67af85411ead2366378890f05720e3c75743cd8922000c03a849700f60eac02a80b11e2a0f34076893511b23d947ab8f3f1d5e3d7c747854127c1236605888d913723afc75d8ead269e3aca4dcc7070fe611543af88eb127223f49f88fac92733d2c7a793111e8524d62a5921091b314849089573111726e47c047e39d76150475943cd80fe000c03d849100ea125c1d5800702e60f343f18a0b1d423e6a3f1c07500f201ec02a80b10fc63a6c7768ebb1e9626d47da47e38162015403d807900ea075411f87e32aaa2b2c58285151616222c7568ea71d7e3a0c0e8802b2609222e38385930fe6559c7a741d59d6e3ba474b8f470e0e00ac064838103a91f8e00c8f150e5e1b6c00d87030d7201d403c807b00aa02c43f18ead1d4e3a0c375802b01261fcc22a875f11d64a6c38a8ec30d7a1dbc76047e380f602c438387f30ebe4c2c77a4707a6363a221e6c00300ea01ec03c801901623c5479f8eaf1ebe3a3c7708f5b0dd600ac2a393e326363d943fa87f308aa1cbc38191df0ebe23ac974929b1eae3da446c93551ecd09867a383811d6d02c678a80b104c248641e6830105fe3d521e6c9351ebd09863f186fb23f2098473383cd1eca0bec7ba43cd84c20b641e686f51cce000c383807b127201cc2ce888a92733d6417d8f6c91173ac417d8eae8fc71f8c13082d9079a1bd4733800300ee1c1a3f1c7e304c2399c37f87068fc70b6436783cd0dea000c00582af00360984733827f092e124424a865308a21c1c03982d107621cbc35c87890ee91c1e38394691e7d1c1e17282e91ea91bd60248938879b098437a8e6d079a39a237ac6f5245a3c9a37ac2f505e23d52058cf151cf21bd40588f4101620b645e6804d25521b3c1b38793055502c637a82d90e0e02c444587e300f63dd417a8d171e6d222e16c80b10e0e1bd43dd89db179a0d9c0058b6e8fc71c1c16c80b10dea1f8c4ed40b18dfe4aac1ce801b00ee02c416847e3927e14846d586550c9e19243298bcd009a222c00592bb242a3e947c98fb71db23e147ba8057043a1f8a383c2d90e0e2f340058d168e0f0b6449f8dab0caa193c32486530e0e3aac5018eab0aa2164c84c470785b224fc6d586f505ea1c1c2a88eb10b263dba383c6f505ea36ac3834a038b3a4cf24edcf3705ea3dd2383c9db1ed91bd616c86f5127e09846d58e610c9e194c5018e6500ee1c1c95d8e7d173a18642a885931ce92e7673086ff23ce4aec73e859d1ce5280e13082d90dea1bfc6d58e611406109c7314a0385b21bd437f82611b5639845018b9d1cc7230416892ef1ce52e7613082d91d0239a40e48e6f1cee0904245823d0922125422887bb1cfe10742008b9d038a013c73885d91b752e7616c86f5127e098432486530be215342ab80ab2a95280e7378e77042a072424584910c9212543298e63045a280c22887bb1cfe17d420f85dd08062e72501c1c91cee193c32988c11ce6186c3028ba88deb098473b82d90922192424a86531cd61bd4732928b1cc6083c7379361089a08b416e842f179a222c50185f30bb62e9a945c26105b24a2a37ac26105b21bd4945d3611d0301345e646f584c20b6437a9361111701445e646f584c2398c73b82d91ce24a2c9549361179a002c3dd8e6f1cd609042488495047e113c740820708621bd42fe888aa553098416c848b092a4d8420f836728c54a2e1308e7705b21484292928b1ce539e673c8f14a43309847334f738db2139c797854905021954120864f0c92194c121804f1d3a009c99e80770dd23b741098605255e) (ReplayFast.packedGroup 6 0x231c98892f11d8e1b9c9a988fe925f024c02b8ea8889708fc44991df0ffa239c049809725e2015c02c82090dce3a9c761844b253d240e0cd829291ff3cdc79e8f390edf1cbc3b786d7249d23a611f813d02a2051c9328eae905b1f8c00588e9027a05440a3882c91d304843f180470e3602c44748093012e016caac8ec891d304843f18049008e012c008871b032202c422a88eb11d223fc02d8e7a91ff115447587f523be13a40588f151e8624e4764872f0e064d4c9788f510dce1b5c7a9876f0d7123a67958f25119f1afca1d47e3832213a474e871b024202c411e8243021649a419b813d0fc6231c41b84550126216e02d8ef48fc749a409e8f15048608f4085836d09d23a740588f271e4a016c04987f30ebe23f442d93848e370644274812101623c5411e8243005200bc3f18e9d02a2042c19b836d1e4a1c6c474885b919e0dec72647c79e560c8c37a4191824201fc78a819112061f1c0148031005e00b44dc885b0b4a08f4121810b06da26fc795485b81623c5411e82431406042c1b68f2b1d8e1b6428585ef1e5e3dcc79c885b248623fa3e3c23d048624bc3e3813d02091f1e505892f01623c5411e8243157a017404987f5241a042c3e38337118e280a3e3c0b100ba024c3f9875f0fea48348ef8f150e5e036c11e86490ca6090c085833706da231c3e3885b1e560a0438284e70db2142c7b987990be92af60588f15047a090c7c5926902be042c75a833706da015c79680931062231a505c92f0162054450587f52af5282e0a880db01623c5432a823d0c9e1924329824323be48345058f0102160cdc1b688c70f8e4cf2505c5a500fe3c544dfc567265924be78a872f125e0124023800b01620cdc07e89bf241a231c77949bf937e090411f87f5112e024c04a814504123c1437485110bfa472c1018ea504163a9a4dfc243047e017402d80571e8a3ad41d48130925f0124023804b01b602c411e8109027a24bc3fa809300ba3de47688f2d0d7e15bc7b6492f81623c54906892f1d9e3cac36082930e92101436b8f86925f477c3e38ed1110e3e323e3c6bf09be02c4119805d0dd2024c3f98455216223ac2888abd0f8a1f1c72882790fb1240e0588f15047a090c7ac805d12061f8c04987f508aa4834475892f02164784947492f81623c5419b836d118e3c9a3f1c23d04861f8a481c05d047a090c09e890300520412481c13d047a090c082813d0dd2394c06d80b1046608f4025804923c23d5c7938109066e231c41788372162483c28884fb0ad619dc2d59406832304840c8813d12063d647b2805d24d200a43748e5301b602c4119823d009601247ab8f270b1e042419b88c7105e20dc858920f0a2216642ca9406920704f432a864f0c92194c0a28151125e240c90a92690016472a481c6e9016208f44df9269021200a40258049066e3cac3608902937f1ba402e80db016208cc11f80312622239c47291df216214442cc859524d2501c00592651c9d24be058823d1f2649a47718109005201247bc83371e5a4c4490988c683230484058823d03220a044df892f1f261b9450593110d7e239c47591df08aa13f404980970ba601641048ee71eda085c95f8ed0941702c478a824104863de4273804b004e26e402a9414925f02c478a823d0486017437480930fea1fcc22a91df241a42c4475851114162dbc49788c7173b0cdc0854abd8cee1ba435f93d1157a13ea5b7ce5d0cee1ba406d80b10466012c0248f851e6e1afc9f793d1157b15ac9fe4a0b81623c542ce858f2622505c501804b00925572501c23d0486233c082810b02be276e1b69098937f0a040588f15048208f41218029006200bc49789b90b3a233c039802709ce1c1caae49b98caa08f432786490ca6090c383933c925f08f412187071e6d233e11e82430e0e3aaa3f1c0290fc50f360af91ca8323048424b8491075a06447ac8f650b3a0f3475747e3805e3c9c383c36d02150f3611f8f3502be04da0c8c19102423c6402d80b1047a090c48784f910860cdc22a80930052042a0c8c12101623c5411e82431e8a505c792836d0092042a090c0b11e2a000c0038055032204840398071079a1c1c3f188cf1d1a3d1476f802b0dd2024c3f990b1255e3d22467c0b10006048403983cd1e2a064438387e300e2015400386eb119e00ac74390ab1d21233e001807100aa001c05880930fe61d7c9c288cf07063d6477080531eb9233e00180b100e601c466947e3800601540038f5f1d363d2c7d6802b2b090f360c88f15079a1c1e4dc87e3125e3e3a1e6c1211e2a1cbc001807100e6064402a800701620f343838e951e8a3b9c01580930fe61d7c9c2929b06f648c47cb47078162001c00180550322048403980711e2a1cbc1e68e891e2a1cbc058802b01261fcc3af90b10e0e3b7c9c2837b24623bc49208eea8e0f1ba478a872f119a4abc7a4938506f648c47d443cd9f1e3a6c7a58eed00561bdc46780931f621fcc82b92308243064409083cd1f1e3a5475a8707125f14842a092111ef11c1e058892e879b04840c8800300aa001c05883cd0a6a1ba44df80770e0e00ac04987f30fee42c442c89db1d4e4abc75c49db800601dc78a86db0016001c058859d13b63b84777872f0e0a1d6c1bd82bf055a280619b83ca93b71ba402a82b31e2a2334957953d23f23e92383c6e90a6a))))) (q (q (q (ReplayFast.packedGroup 6 0x1cc7a2890f08963e4a2ccc44b13fd11b605881911dee08cc001800703aa015400d8f1502421b3c03f849709223a7403c807527aa0eac0b991bb01261fd42368e8d1d0e3a0c7d08e9088db1254248844d047e11b47a18edf1d5a137c2bd80c912762b54a1b8b1e88db1bec2368ee50b323a9a37dcf6b1d6216662bd8e5a88db124424a842f1f421134759857b163d075602a801b1f163a7403c807503a908ce0c8812101623c5402e823300560f3423680071d2e3a64748821d012e1fcc85892bd1d461bec2c791f91d3d11b6119802f1de63c540c8823d04861c1a1e6c02f006208f4121831f23761c1c795423380ba064409080b11e2a08f4121846d0f8e08cc18f926902be042c09e833706da271c749882c84671f1c236850d1dee064409080b1079a1d8478a876f0502036c1208243047e01cc9328027027a139c42b805d0162024c3f990b10fea477c1198f9f1cb23dec84c86ef27de1b34288856b0b324ff23b7c30b0de90f3602e8497092208fc1d683cd026e04f404987f30ebe1dba1e6c50d125627fc1e68f468ff7054448947c78242112c78a446d9e2a0484225805d0162001c04987f910da1fcc3af80031dee064478a81210d9e125c24887fb07621f1c37f807711161a4c3778e9f1dde514c4e3830b285a0b441fa8f75084e0844236488b80ba024c3f990b10a22222c77786051f49222e2ce8ea70c0a3ae23fdc05d000e024c3f990b10ebe000c03980710ff61444445890f1dbe18147a4488b800601cc0388cca8ff71bbc37b8f4e8f8f1434abf955528a91dbe78c890f1de915be27d91d924650c7e2ab92da8323002c001804b03223d5c453800b0006011c0c88ecb00923c9c0258f5701623d543f48f5c8323002c0018049008e012c01480b103220c7c3b787c70ade017448487fb105a1f8c4e3482daada3e123fdc00b0006011c76c859d1d491f8e3738217254620da2b7cf791da23cb475a8f6d0d9a05142b747c78016000c0c8831f0f8e08fc93247c782be223a3b7c00b0006012c45f431f82421dbc37f831e8edf1dbc0c88f150242112c0058f451e9e1fecabe476f8322002c001804b024202c478a82b300b622fc22587fb2aaa1dbc3f9875f121e0ae437b8f928edf00a404981451d51112e37c91f8879b016c159814501261fcc3af890f126233520c8c1210016482c0c8800b00060124023804b0162112c0a883cc8897048400580030092064402580290162112c3b78219012e1fd48ef920d0f8e3daca028f288f8f002c001804b009200a43e38f2b26a61efc79c47c781621b9c9f687bf1f0d1dbe7bf8f2f1ee21c6e366856e8dcf1b349e446558caa2a740cc8ab68cab06740cd8a928897002c00180471d890f367bd8ed321323dbc3f48f988323002c98181219e2a04840c88521265a55cc0c881211e2a1484996888a83233c4c090807f1e2a08f4121819109d2112c1e68029006200bc74e87c7021623644ed43cd889606440908f150caa1c6c37383cd0e363c5427480b11d3a23cc025804700923acc7ab8ecf1e56015c0a28f7f012608643fa9431241a23a47c346e78242064432a84e901621dbc74e804b008e0124373476f8242064422586550e3602c478a824104861dbc90d88d921323e7c7ad8f470d821f8a3b7cf430ede016c7ab8eb3028a20b404948d98db25022416cf572aaa20b238dcf1501b602c4119823d0486002c02a807b00ea042c93488fd06da04f446c8f2b012639547a194351d6519560c8812101623c5424b823d0922090c277871b0caa002c02a8075075603b4934810b027a0cdc1b680931d263c9c4bd882c91fb3d6c47e8f468cab1c6c225819102423c5432a83cd879a3d1c02d8902879b125c24880ed079a0eaa481c6eb120523f675b81452aae23f2481c0b11e2a125c24880ed27be0eaa32ac71b0d7e13bc225819109d2048405886551e7e016c497804712063b2a497c0b1048208f41219269004e042c09e827f066e3a4c79346558ede555432a8057105a23fe0a28092905b1fcc22a875f11d64e1449c46559d5a19543f1c05b12291dbe03f810f2396195409e815f0dca3d1c02d8ce88e37112c0c884e9024201ec74e80470fc604f477b81450e36472c752471b905a04f42748e9d009201ec35f80b1028a195438d86e511ce23ac98b920d08aa176c3b78095239655a2416c4e91d3a0124023807b11e623fc4164913828a3ada47fc13d016208f4084833711fe015c0a28903a87e3d7247fceab27ce3ae2416cecb028a3a923f1c121032213a474e8049008e1c2c35f80b11e2a23fc3f1931123f23b623f1c0b1032213a474e8121008e012435f88ff08961f8c3fa91df241a4d4c443882d01623c547978fa711d3231c36b8337013120b6277956a8fc713a474e804700921afc47f807b0126025c02b82192ad223cc38dd3110cab195432786490ca648541e68f9e8897064409080b10e361f8c005804b008e012441688e9089623cc37386bf0e3223fe47388eb23be483422a84fd012e33bc3b7c90312251b9e7958ecf0d823e14372871511ce48348fa8f6a8897002c02588e90092011c27480b11e2a112c7958ecf1d661b0402b80930fea115490688eb05261c5420286e70dca3e1c7c4876f1f09112e00588e90092011c2d284e900fe02c478a823d089605d40848337125e1fd422a920d11d6) (ReplayFast.packedGroup 6 0x1b74a1541398f8604e237dc5270df5398e2ae933e84671bdc1194e6180b63e82710c6eb1c41397e02d8fb29cbb14cc7d5485d806a217272dc2f32895396601e93ae9cab1ba49e84e5386164f5a728c5392565393e29c9330936b1e5c4da488b8cde222a726c6e526c9048636581208b0b0f042c24dab8b92538a68bc5a92a3133be33e9506826705040994ce98d02522266ac4a529050016015800499a70bac9144ccb89525262664c5492705331e01c943299771b4c9f54c67806a4cea3ffc03d27551f1601d93b28edb012c95a423980c24d320bfc23902fd08ee3e2876c819f08ec06747e184761f821f3c23b0ffd09f613e83e693fb129c4fe499b8d02266a498c4c3126112460378490973b00f49f7493f861e24fa5b7c06728a92cce29f92c6961700ec9a94ae780d64a1a55ec4af28d92a76334947a919b0b9c985456f80ca2332158c6db0561104e209856e88971b742254a9b89d23a72505c0512745280e18b945c9403156c9a549ff80f64a7228fc0510a3d27f6332953093cb1994990953093b7199426b91b72a61271e908932d06dd26fe12c9523020d26e626d825901a247aa4dbc1b704b526d61f4927c933713243e8497b895a24ee0d9879d083d24e615e9288926319e4a39492f8cc645ea495c6812326245c13284330fa11d863328760922719cc345491187d61fda484c0ff299d240e0e7869091fb19bc32f868a91e7117c23748e98956095a46cc67b03a2099245fc6290c71229e345888f810a1f42445c623236121b6265946490b715ac330864090af190c3258797294920b60f484cd08991fee2498487052e0dc23fbc3ad07620344a4547c789520a5ca3e94988ec3038c126475580860c4c5e642b180920db415847078dae504237dc0310d7e469c37486bf251e00c447388e523be42c427e86252a751b3e39687548c9f00bc36091a68b33011c12892d3259115be0c18770892b016c9c244918aa63b32236d1df241a4ca2225c04f26e50f362ad851a857700f436684fc84c301ac0c08225040908ce95792b7278d07568f983d305a90486202829281e73c5400183670db6122c24a8e81083e0aaa04fd3250571015621782ba800f1afc29e8914800701547338007000601a496a40039e2a027c001806f01e63c5404f800300de04847c68eb91efe20e42c88f9882433c54003809f000601b404e806b00de075441c812083ab193c329861b0922125c1d580b103aa3e2c1308ee90c0a333a0eacf150a56150c75a8f8f0896164c7c940038a4215bc0018f9103aa4cb490082331f1a3e2c29b8f78846708cc7bf852b1ef508ce29285231f31048678080f39e1e1494782409f800e15bc05882410486027c00181d501e63aa47848121004e13a472f41219dee3aa424882812a4e27f41c08ef481e715bc1208243016e03cc01384e908d903ce24882812a4e26dc77a8ea907023bda04fc4970c9e1244329823f00de027c036806b013a026c1d5861b1992319c07940078ade001c9348002800f001c2b780b10c9e194c037806d014a028c034806b0c3608cc2488497075608fc56f8a97158e2b9c0e880f38d9e3b82003c0b11e2a125c32784910ca61664001800700de01b4034806b0756186c07981210df63d7c7ac8ee11eba0f343028b328df702c42cc8003000e1244036849700d20eac09080f300de193c329806b0c363c5411f89b5079a1b3c57180a127491b3e76f83811d4d0f364f2883904c214b42a18f8c824301bc327865300d6186c11f8b0515be2c2c56580a112222a6a079c599000601bc327865300d6186c248806d092e01a41d5800701623c5422581212aaa03cc18b8ade824301bc09040f3800601bc034849100da125c1d580072aaa0f345828b0b0a1e03ca27cc6cd09f11666934856f801600fc00144f9807a15ba130c2611eb511b678492491e090f36003849709162bb456f831706dd07560b49268832300f4366923282433d647b280691f05015678a819103aa015409088bf063e266a119d269000d015677b8191024201fc78a8497092213a474e82330006001c03a83ab0b3201540b995551619015627481911d3a3c5409081d5063e01547a1853f1e91015605881211dee075427481911d3a08cc003800300f201d478a8491092e0eac2cc831f079a11b402a84f90a7e3e14a9a930489f33bac7d08f7088db3acc29f8eb8846706440ea8521024211b41198055241111b609e9268846707542908f15265a048411993db198d08ce78a84e903223a74090849709220eac2cc81d50a423c5499684e903223a7477b80b1047a090c08583371e0214fc7a484f91f49075677b81911e2a048424b849103aa08cc2748e9d0aa24f6c1d580ed2aaa35da0eac1d5046708cc78241d583aa3bdc0c8812101623c542748e9d25b21b3c23691cb027a216c7808243047a00c404987f710b239341bd8a01021511b627481911d3a11b402d80571d5911b624884e903223a7424b83ab1dee090c12086cf004e09fc92281d502423c5496c86fd01621d6c23646cf83aa048478a92d909d2064474e8ef70162125c11e84910486015403a83ab0b321c1c23645998dfa4b3a236c7fb08da08f41218f371f0a2e74749446d847a090c5ce84f91e4a3a4c7a141d588da02c40c88ef70466000c00381d500aa3c540908e950056024c3f9875f0b32)) (q (ReplayFast.packedGroup 6 0xfa4265841d1dd20d9c0e040b197723edc67284a9235e19244b380b09def3e440e74ea78cc612841aec1990495073e254835d039e3a768d786490006259e39c87930f99073e09e835d039e03cc74e896719ca2ee47cc8dce9d3b0cac7d28cd180d201b41d54c9d8b7642f20e7c35d091a133c26580f3039e259e3a08e9d2171073e09e8ce51772373c0e78c9c81e703cc70a43bf83da53021aec4a9077e3a9c70a90b91dee03cc4b38cd1237e0fa43c984991e7a0a8c20e841f1e5e1ecc150835d038211448e491a28823124c20883709e5f12a424c835f08393a9e1df90b91d4e38545ec8eb788d633f2753c3bf21723344266813d01e635c464e81111e5d334666880f30e8133461df8ce51ae2373c7538eb6877f334467283bf1ae13f3e167912a80430eac01094109f9b12a41508d7c9e3312a41508f189ea71e7c0e48f528ff7038c12441cf8112073c231907d0ff63f4a7e1c64d01f203627dec2fb05fe0b9489c4fb788c6373a76ec5cf0f5a1e2476e4fb3a36a3afa7d2c4a91f4a3eca7dac527202539d62648e749f67461405d4fb189e245c27d7c27100e209ca7d6c4a9036a04041294fab922e24c27d4d0a5208e0e3c8614fa7870644327d2c03f01753e8e7e1901b029a41627d0cfc31f7a050c8004ea785660b4475386ff060243027cfc03f01793e6e384807305a53e6604484631fa53d4633d84c91262076c7a84f979f2e0bd417490909f2f3f3c16e8fcc9f27103c24c4f91827a0f623fdc4a900d602ec15087fa9f1f12a415081b508353e3615a84631fdd3e2e03582049e3300fc1b74eb180ee4aaa73ac32b0756471c087874b1cea395a750c06d05a93a7e02084209ceb4644a684e6d83f252aa4e7c4cf2359259e4b3846b139d35f6080836e99e318948d84cdd8f6a07f42284c518cd23a7a5f3c68120912eaea6a91e3059e01dc30f4b7b896e118426b47fb8082106a3a0c74108d6118466e47419756117c5bd40f3a9da03cc75080f31c9612f43a084d91cea21f23a1c79f13351d06250849f181503ce07983b71dd63a747368c5d06561ce425091b51c6e036c3b086651d9103ce3c98f27095a04f43a0832b01e60a5c66583cf091a0fb43fd836f0e8e1d14082926b0042546c92783aa81e71d043c984ad1c962f9c1f491af083a1924a6180f28e831e4c7258743052e10840c781b3194e12f426c887d103631443a08c5c8e87392c5f38ca70f2612b41f4841d097a136443d887d2326206c6be8eb119e21ce41af80f3093213343a14cf18f2612b41f4841f031e1f3432c824b18b92f9e5f38ca7894231725f3c4bd09b221f440d8f1919e2117c7ba4743994e1d845f347418cc6092a34ac7430d2a1d0278ccc3109423c627bacf7518b93e260f5822a9f0f1e5c7c2c1b3084139de2548e7708353b26764881e86ab1ce41aa4f8382263cd27c0c84d29d13dfe78287609ef74b343b04f7981c240927b9c29d08353dbe14e84209ceb212c40d84ad1d42354c62e8f7301c23dbc3ce81b31ce93dd62508def1c6e12dc99087609ee7354c4978e409edf199c7b74e758f9a108439c8e749ee3044c80c4f6f894231443b0892f1a853db625087609ed719f4a424f6980d201c41144f67866212627b2ce9912453d7e460861e9ebb07bc28a861e9eb713647acc87b1eaf464c7514911891a124c4884f5589763a8a7a9c99b1ea346441324f4f9336519c1324f4b899e04327a4c81b078e3d127a3c1b307d63cca7a2c87d09b13d0e1428ece9e8353448ff8e569e7f036c39c93be9e7b0cbc24c42a389520a8c3ca841c9d631a047584f3983ce4cda79bc069017d3cd68dc88289e670784a504f2f826e411a796c5c925293cae26282669e5309041f591ac9dc704bc7714f27854206bc2104f25863a01b41924e958222131474a4f1998621d846ee4d7d98361d846be4f1598360ad45fb4f13854249aa787c07705a53c260d281b5004d3c168db84d89e03465426c4ef5895649f2779d19504cd3bc639393b69ddf21ec776d19320853bae1e08d909dd3107c20e953909313b9e2498489092e3b0a052c2bf014a0c82772c49309121072771c12d004d3b860d080269dbf09c40c482049dbb0fb43ba47e78fce2c2a76cc41d083e01341564ed397b211846f74ed1950a2a0435c4ecf87d6009a765c4a9235a46fc1f686b89d93228c74d4ec78dea108a762c2bf025e0eba75fc3ad1d7e0ec2761d1bf26ea1262760c049276d359625c8d649d7f01cc16a4ebb84b2136c02392789d7346dc2374eb7856a0efc8524eb58226412a6b2c4b71ac93ace1f684989d6304441334c5198a21d847154eaf9cee108a678ccf10ec22fda756ca4b20913a1693a8e8500d249d2755c04b0a153aa600e820499a30f241e08cd09d4f3f448528ea580da0b3a751c1130cfe099a750c3c71aa539b625483b707823a746c882971cd93a7e0dc825a9d3b0f2467e49b98cd226e274dc5ab29893a6644284d69d2f468498e4e958cf6099a748c4bb04cd3a3e26684989d1b0cbc39b4e8b80924e8254ec4ab15393a1e0ed867b04c93a0e0d985f69cff11ac2374e7d8d721ecc165844e9cf70a7c35c4e7987d2332a73bc49306ed39d614383528f671ebc3d986b89ce70f7420f4e718956136a737c297064939b619583709cd70394a8b41dd80c60772734c2f128a5399e01c94309ccb) (q (ReplayFast.packedGroup 6 0x2c288bd13905be40327f4d121222e0ba47f44eaf8952012c0278eae9ff73fec895912f06023fb27fdd14b200a0bac7fd514b85da0ba48a553d383d6186a631c3c718c546fe16e90929d9f46fc7678498a7a30e141c090b2a79f21e434653c9828a052480a4acb959631bc1e08ac895970ee41e38acaa78b19d425d93bf8d1a20941334c7181a200fc0834c6598ca31c41e28ad0a767131475e516da29244dc1c1916ca75f19140c644738cea12ec239508d88d611845705077a11a400c1059076a75721e431c4b318c5e2cc29d2c66f0c1d3aa600a8ea89d93245c8c9832b07a2132c76453a38cd22af29d0c9fd236e41629cbc0b329ed32de25e84bb196d4e168f482308883219c220538387be4b629bfc1ed0592114a9bac1ad04b536ae3348daa8fc700c43f14831812a20c491953738cd209629b2c2bd267221b26bec2991af94d8633485f2a6bb04040d482529a8700346a153538efa3e2a9a7c04301754b5630190cea4df19f408a92d48fab130c3d487d524de524a981d4d7033e4c0ca86534d8cce17c29a5c1e325014cfe46f8930a67b07bc034822e936f19a42578101136d4ab634192ac9e9f132c7a7533b99fa0a246a9533785ea056298bc0db2391218e1ef8862a61712742055305809a0dba981d5231dc54bc61b483d6a5df066ca7a52d98652128c40052d58ea6168a969d4d72a46070a7a9c4cb057a132434089391ea6113a1a8c84b10020fec1a84f7b9ef63a8a964c4b10931218e25288631e8104c600f801902614b1e3b985d107e547fe26491fea5830f3c15e84cb1ce94afe1e782bd0996471a8f0c4bd23c147768ee831aa57b464c48b8ec8a5771d2c3e747d58cf21f527bfc4a11efd4ade2338f2f19a94ad613f82810639168e2b585ab0b454ace9598e4a90c7067443152b38ea63642954c1d324e14a8e1f78450a4a7494c43d529f9262391a94dd193122e395ca68810f25354a762dd902aa5371d2c1da4eeb899a3baa945c2bd23854a1e3938322a50b4a144364409867e1022942c4931271415e82b881ca5030fbc49c527d8b9a172c1f9527189861ea49388930922354340f48911105949d62648ea2a4d30fbc24c52678daa0aba3c3c78724cd494e8c98e569e9f464c48b8f4f09263b227e8c7b503e222f44f6861e9ee7010c1164f41894a198c0ce824a9da712dc26b4ec989923d02743c0410379302e2608e869503172494b486390c6102a3bec00f002e02ea079c37506e201249e24021895a1df476480f309960fa411e92cb00420af42278793083a0a7c3d78a80804300843be866b01e60fa4409c79324891e0e27684e70be11df62568ec901e6132c09e802107d2302c3be81031ee6090c409477d8092011c20d40f381e653b470a8ed3027a1e0a079c77d004203ca605c021027a302c2dd9281205503ce0798c0b204e3b4c70a4f67828e3f423c1c5bb250243323bec13d0042042234bc7830d2e1df2409cf671025493e24f8350a4930c1c1da5245895a3e643e651cba346472a76ac41f009a1072409ced51025490e020831aa48300540058106a463107414f87489ee73dcc0818243093148b6261892b103148a634084c904c9486e256879d0cce1f3290cc4c91255395e2648e56a42b01ac1365213835646aca67864304e64a84118520fa396010c20d51ff89ae46545f3474187b642e2231c7411b9e2ee42318ce49503132c5428a811cf90a9e3a5810f075d06d60da82a7084147ce03b83aea3c33d943e951d985060a041d651cb88363f8415647d58f521f528ddc3e90f2a1e2473e51b983f207cc01351b19f4601dc1d5443989861a044cd843904c94306023804908413dce24983310206011c7b94fa387620eac38282d49a87002c09a4c0ba182302c0718d429f433e847d1813f028e40e27c0cf8120b143060709284a15712ac0da8f72843f10cc10f5059893e136282bc08304413b266c88ec919de392a80dc777031e53d266ec4cd19b9404e3cb8ef4a00320844984f9b8f2e19a47cd48139fc2204c20d4f4f8d0213248c989171e9d3f8620d86df083d3ede266844e9cdb13347364e8f87d23a3a7d2c221031e535a73dc1b91dea10841f68e7a9f3706e48cb4f99883a1b6c76c4f6f835e3dba1a7c329069d3e4603480ba9eeb1a0c13a4f258af22e72775c68303fa09d2765c4bf098e37c23f7c7ef12413b260108d528e6b1cd404a49119f361142058cfef1fc20bdc7fb402189523bac05880210cd61e4c3e687450e8e332c54283eb091a0a1419583cf1f9a12a414b836f047a3b2448886f91d953bae010879301620a5ca788ccb07d238546b28eeb1da611bc43d89171b223dac7254ec981f20da47928026804331747c887470f2602c409e8ec91eea12a41958297079e0dbc6658425091a0fb49358105004247c27bacec901620f3c254832b052e0dbc3c980f3052e332c21083eb1ee93b267648eeb09421e4c0588ccb07d2359426c887d10361d8471b4ec99f221ce43c980b1052e380433280e31d92523c3fd4f918f2603cc05884a90f9a199c14b84a91996108477283eb06ee3dd602381be9e5f46dc26b4efb822a055277bc32b079e0dc2774c7391d350d76331835c839f19f4a4040b1839e3bdc07980b11c2a3bec8d783b709521e4c7ba89678cd647241b487cc8163259c3a080b119c9259e3c9832b0952) (ReplayFast.packedGroup 6 0x1b2c01e92570efd559e09f808eaac3015c0a3854701253ff602c8ffca6a31d7c858935126393ff6017821105ea0252757ceaf1ff952363ce948c832715ec0c9553d86e634f283fc6c52a791816302907f0c0e43ba302c6050c06421aaafc59120a545a61799168aabb1b1caae5169a2b60bdc8a3515ba2d20bbc8ad555d868a0bbc919555b80a22a6ca99530985da1bac0a8930892f301ac4bc54cd85da016c04f53dd85ca052c02d93dd29994d669ac8620aab3154c0b69116aa7b00dca9e539d842a4e72aabc4270bfa098245bc8e711ca23ac8ef90b108aa1ba401892d12a9a54ec27d85c30cee15ac33088b6aaab017401682170129554e2ca885ea6f715ac9bd55518ea6389aaa6c0590422504aaa5ce130ea635baaa3c41905614c2638a930929994bae975925caa87057493c51a78d76469aa9fc02b029a024aa9ec57f09f5504e2a09412aa731ec430c4635843618d2361c6c30bb215e427b55358dee0b6c11c91a1032154c61a29232908b2114466552780c20b9c1c0809eaa4b01b40218309017d346e35f8d1a8eff1764364877e8e7f180c37987aa85571b5418a836705551cb6396834d0e7d546657d8ae907862caa04fc6eb013d4bee02092faa0af066482b835caa2f12ec33a8816aa0f044c2d793c4a9ef00c436284fc89ff1b3427f4831868a0bc441849c585ba08ca2fdc06b008217ea4e0c1630b7121a64349298937727044e2845913754c3601582e526193b0618a8ec08d3700bc34d54f586ca282aa71c2130c0a18d2a66c05b05ca024a760c3651d814bfe2ae92fea4bb1bdc92e48ef8afe00dc47792fca98b10041a2828ea987449c8b59181007a4fb292bd257052553062009176a957425485382df1fa552a601e8294a24745342ec9142a23b448c88e85d9223d3c167829188a94b188c47e53cf8ce64f3ca5f533ba9f64622807d33b1b89401e80385d9201d3fce16e8ff2a897512c59a85b11671512e2da85b31c3548f6339944a89ff48f427f46378bb218daa51c249293b476c3445499a6461a22954c3df2551494e929846ea91b0fa4a4654938f26514aa47c65f1585522e252824aa91301cc4f35151898e229a757ceaf0a8214d48a849678962259a3fdc6650ff5193e17c864e9cbb00bc72e4e4f85ce393a799c1a31e653dae2638f6a936b12ac4da41218072048224bc4a52a49122e24b80030e72122c1ba41d980ce0762a24c2ed28915136176944c9077019c41d425f846e097a7bbc4df1eed4d5e0389356a80700f4a0147f7a3b21fda939c4c324e54cce254949c99b7072466d4bb580e24cca444c4df11112ec65da8df70c5e2ec25dac6330c5a2ed2a42ce0d0c5e2ef2a41c4c31abd51a62509468a9031ed430c54478ce6511c345547f897a12e425b8d6894a7197432d8a52a8fb129c12652ed83e24bb2a3dc81b28291fbe3f79188a8e71edc3e04c89991224c4650546da8da29443118a4ea8db189c3168a66a8d33cbc12653bb83424eeaa33c6730cea19bc65954658dba142aa07c11127654f26339867515b548de25d88d8a2af12ec91b51559abe35d47a88d6e9e570444795514b9f4205140a081491f7d417e469868c9f7305440a78fb8a08f411c346504b8cea206440d919311a6099c0a4868c9f83417c8ac4b31a81e2cc27b3cf6722963f040a8904a9f8f4f2482f81511f8d3abe8aa852922ad14167578504a0bf4f2482f50058ce6205a7ffc4a1102d3ff68028ffd0a4e3ffaa31c6510c8e17d2a2ec6d90ad15156253824aa8a712b43e653cfa79e2482a25c88f0d19511ea5188d0a87f0eec69b543d87820f1c68954379bf618b47065435891a121420e5433897a205aa18c01d001e041a89cc27f22713c4e25483711e260dd2a16c66b0f9950ae25e8138a84743049354ebf89260fa475f4c5189563142747c23f1d1d276e25389da96632cc4551541f86da53c2a0ec2010c353fee78484da9f7b3ef47fd541781b65056250824ca2730a0c1b84d798cba196c6fe4c658cba196c6bc4c6398ca318c1e4913898c7318c563540f8c6618b45535409a18249e2a03c73900054eee2e893baa80b501460183c117f950161e383bb18254ff632e865b166d1f6e90885030fb61b742104ebb8cd63aea9fcc6d10daa10729f8c04f0841111626194a908894fbe8ca9058a7d730fc70280e316594f9e9f38bb50c52381a9f3c62f0c462eda9f0c9311b99403657e8b0f07722cb27fbc65f0cba196c6234eaf80a23aba208c4a90821295e32e865b14ad279625383c313c93fbe54a862f15ad229e33988a69f7b3ef47fb82e705fa3fba7fbcfbd1fee0b8c80653df89563d0c20f841d04fe3c229ecc27f05020c829ebc1b30d1d2b269eb8ac8a25f09fc89753d7955e27f456a53d581c62f7a499c6750fe2098a496d3d512660ee449653d5878e0f044ea53bb87d64eea8a5cf67028a05247ec4b039ad6304c3b08b02a2732b241e18c649dc3011c770512f85020c6a890c4a928fd406636c85029d571b647554fbba0323eec815813f1fb13eee0a181471f75445e0378043017d411e4128264a033412c80c814d1f813d9e8238f6721790d5e33a835704c9444607280e117c93fa625d8ef29857348c58d950318553f8e031805481633fa48888fe305c20be405851119fd20c0417580b09fc73f8c17691109fd33fa488b82dd05ea)))) (q (q (ReplayFast.packedGroup 6 0x2852494c32b12e122be095950c914322bc45047838cf21f0c2e1865b0d0e234448b88b30fa21f3c307847d2aa50096071929c80372a144948993003600943c19260804b1e4c01280131fae070ca6b494d90f6553a00dca491522006c4a684bd0ce6253c4f983c7093e25f43ee494f929e0f041e486731252006c506895b11a2464c48b899326c2446c4b789d3257e28ec498904914f61a0c4d7494f897a24a400d8953141a256c46e888509b212744a7823d12de11bc8c3846b12c226f48d789c292c34d8495f8a3a929f11bc9b0894f230e11ac4c092bf12e9256e854863892a7006c854863911a2254648b8f6a8b13197c48985892a6124a6122802500263f5c0df892912c228fc0cc862f20d924a67eb926115221284122802500263f5c0df865f003619cc25e89130fba234c46e881b110a2594a988a331252256ca8183c90f2610844a9829712a128ce250835d08c2287443a8a3294df4da44694a5f8256133c52bc32b07a20ec24c3c49d130d28168c989170d2242bca5f4997876e0ec24c3c46709ad25c6267947692af1ed4a7246b388e64a4c1c294468d0b1a0c3bf401b950a29244ab8fd714ae26c4342801b0c86261c4689193122e25c4359498794ae45824b8c4e9297e1e7c30f81c926991a164d886852236261a4abc9570c8619b450246b39fae29cc4b888d310361acc7538996940b3f5c4be86b3130f297c34688d3103625bc4c98ea714dd1ace0128abd0d664b4a4becfd714ad255e3bf823f223646cc3338671130e234446989171036255c4be8ea714e63dac5024987930e458652f868c8d671acc3529160aa631284ab647e385ea1f8a9e8c10f27a1531685b910d071e414a9e8d3d11f51530e07f836ea0ab19cc82a54c1894e0d724b2c4971e822592a55ca7314ce24c451954a3a062427c1a69106a93b19cc3378a7ca3f74af48fd497d932e3dac4be495792e23dac4ab48ef8d8a23ba0e7c4c70ea604540e74a4d8b5216b45265481898604e23e3c0e30c5e1f1a27cc34509f11dfe095877ea83b12e426c53d3831e036c124537b83321fea4d8c6730cea26c29b0c6b30d5a1d5a3c1c6690f05465691b91952a9d4d3634889ae930f19644c3823d236549864b7862f14dd46de32f84a12a2d46862d295712151460ea4e8f40a303197c32d8988a02314d480851778b864dea8b2c62922ca48da8b6c3c320b145ae2c484d6a2d316a434645f98c8617e28add16922b545964128688a2c7065c11049878cbe19744c351618e92524a8a0c4cd03d24fa2741c7971d05449e0d6914089db13a42769126a2a71a1488d51498f3e4fa243ac3e9227d006e2748025003613b443a941ca283139c2769360a27f1e4c894c4ad083d449e34193d2a24b02d4118511b847a19ac8d950ffa36e092a87dc8d3113e345a876c297084143a6469889f294d437e2639446a13743fc8678401213542be0e4879f0c3d3e5e7cb94aaa15316bc4a65097aad61a2a82ac5b30d193f560e48690944f1e7c420c673297d1f1e0cc94a28eb7021434346f3862e0aba293c5270f8e14c43ad84e70de6437a3e3c4e70eb613a486c475b8a4e149429e84e90de643a2394c6c72a61149e27390dd2152149c29190f08a4f1ca47ea909706220c5c18c90a905b2139c3df87bd0a4e454c8a4911b225a45848b1803d00ce2102293d0970f7a1efc3948fd506220c5c18c852721520b6427387c70dee019c857875b107a4834513912522ca45dc36394c4944f1ca416c8fd5212e0c6418885210f7a42a429383170f7e1f1c37b8a2700ce1d6c41e920d09ce42bc87189c120a9438e1a281908eb71acc356890f05720dec87192610eb645b2871c6b30d5a1d6c8c150afa2ea449c884916b230200f4420c84124c1289e85487290a4e3f5484b8319062e0c443df87c70dee0b642738239107a483451394c322e9289e85487290a4e3f5484b8319062e0c443df87c70dee0b6411c883d241a139c2ce90af0d8e0d141478a2729824592857c7291faa425c18b86ad0d661d5c8944a27868a54d23e3d137222a44fc8a08345080227cc3e38a26a12f139c84b90a8a09b133ca8450478c86136a293c5270a4216fa293d0a90e523f54273904721ba426c293831721f5411e7ea816d217e42a427390471faa1acc352874902c61ca419b90a909ce43ec86e904d062254d485750a989d2439a394c4e921ce148435686a50e52139c84bd0fb208f149c86e4fdb906a24043bd4fd78f223f5a27fc03d09fd3f5e27384ed26993f562738fdb1fae14cc2928fd49faf13a47eb8fdb09ce13a429f90d89fb713a427390dd21ce14a47ed4e978cea1304823487589d213b4a40477f899e09ca39fc58f22191bce29086ad0d4a13a439f86f30e521efc16c87bd21da43bc87390cb0ec614fc7eb8317212e10043bf4841a3424fb2379c73f0a4a14a429086ad0d4a1ef43df8fdb21fe440486786f30e520b6418b8311213642bc01e806708623a5c9f6473f8a421ab435284e909ce436439487bf05b21ef487190e521ba43243b186f30a663f5418890a900ce10c498e884110ea1cfa7dac5411f69175e2eb885eaae302d42b0556f89d2139c39380b90ac955b625e84d6aad729ec3118a6e94bf16a452f55699046216a45bc5410d7e22da418c6c710612246974853911214b7e39787330761495e34f92de8eff) (q (ReplayFast.packedGroup 6 0x3e0e75185af1f0516d631385b50c714a0e32e85b32a2d498e0e8862906ad3bee1e08efaa32b133c095826c905337bc6e8867110524654695849f1bbe37cc32e85a92865491e25e8df2a32b20a48ca8d6701b637bc6e880ff1646377c2dd85af0cba42f426e83cf06ca235c46e8cdf213220344429337003520a64148c91232a359c26780db1bde374411e924716460f1c69584af0656377c32e84dd0932234c44f8d170e7219aca6b84130f99491e1db8829192246546b384cf1bde374451c80ff02561dfc6958ddf1be609b432183c30cba16a466f942b0e960ec4762848912de060426d51959ba246541e083b9164603fc69551959bde377c32e8dd10972465459180ff1a56127c6f986730b52205a8cacddf232a3742414c0db1bde374433a924724c62c8c1e081111e5620a440681550b66377a931cdd11bde03fc6958ddf248e0ee432e849f0b52545a923c66b0966359c9239263164634ac6f98def1bbe16a46f78ddf0cba03d46e8849f09b619d425d8a390d1a4f14a8b942b11ba043c1db83c30e9622141d78cdf057e25bc7d9819f1b3a261c5d652639ba234ac930c49f09760f1c7ad52479bde377c32e8abd1646541c6e8522f877248ea412d275104a1372900c6290d1547fe337903ca3d7188c33788d3207947a62e881f50c39474e00e80171e8546ee31488fc8f9f1f0c2c5858f1022246c3e751b98cbe244a7a4c4a101c23d24a3e51b38c46170c34493230bc925861958960a3430cac52b83d112c30eac8de896106dd43fe25090ff2a6146662fa95410be146566f984bd1bde19742d991918ea604e24a8c95110f546068c98690a2ff12f445351758a76270a1b5c35f06d612628b0c02f02a214bcab24905a7da1d8c41789050f5544c6219842f2261454e84784312111028e05780a3004d449e172890ea23700dc27e48f7806214ec02d88f6a1fb03440238012a15f0c04854c53f28152a16139848504b11aa635483e90d561a7c5424eb9878e3ae48bd5097832e119c75c8246a0db0184487478b8f161c1a47fc05711fd412e466924b1005410602b802b2acd40fe87c9053028e3f7a81ec65b0d153fee2e1866f0c211de636484df03220a4c3bc918c9faf057c93c457380963aac28586dd0f99035639880d50ae5004e00991989f67004c7fd4f4380264f7a79cc0131e853c9600993849d9f004c7674ee180263b82784c0131e113b9e00991b89dc7004c79c4ec380264c0a73ec013237539ee0098e7a9c13004c7714bb980263b0a5dac0131dcd26e600989b88fef004c3fb4a9180265042383c0130e0d2a160098e7c8f67004c3d94a7d8026548253dc01323d11e6e009879a94e7004c8f54a67802650e2528c0132961293e0098bb4949b004c931479980261e6235cc0130d71009e0098026949314ec7924a3f8dd6016c36082f5005e28fc98e8a49012a11749c9943a94931b049414a3f8dd61b0417a93248c2b0da4aa145e7a402146435486150a0e406400685730bcd28ee02d944d0d3528ce0b18f36943f01bc8e94a1d809a4ea250ac3072a6528360a8941893f30c4caac46f380861bca4f9c6f7245e4e1a4f7c4fb29c213f2236c181044a010423649cd8dca27324f0c0472805277644289d388b23b4a4e6d20d11ce4a924e5c46123fd270e63392472a7d1a6e02d869a937b4b6443e49b18d8a00f41a29544935f36343a98e48932755446bb498b82d23e7a4c4c14110a906260c28189090a136a26ec5af09b9261625d84a10cbe093440d904b1e892606233919492fb066412449758926122420d485585e60d0c42a496f802603ec961496580264bec01380f503791ab69f386ac92c3004c36d941092b716b470d495392a6256c81f85792079256e2be857f22e1254e8bf90410af645d2356ce091c1e18945dc452788ca0f0c23744ed831e4622274cf6b2322410a273c3b71e9d006e1e4846e80272a144be801b0a4e13b44688a85002626c427484e723421a32293c4ed11a2149c54280131362006c4a98985224e293c32d86ac92a713b44688a85002626c432f86ad949a1a32276ca85149213b432f84e900362a4448b88410f3e464c35686910392187c00989b11fae425c469881b26564622276c4e914922a14548891710821e7c8c986ad0d22072430f8fd712a613b44c5860d21cd254e2748a49150a2a4448b88410f3e464c35686910392187c0099152929f1e4ca7846ad802626ba352c3c720b1004e7eb80128b2b16bc40b44ed9312188c4c540138b2a264c542801b09da52742ca9181212e234448b8a4911a6206c46e8885152252fc3cf84bd0fa61f0c11a84a12312093426c818f01b60edc35684cd03d2114411393e908a60f74243849310ee0cec009836f13ba3d044f740138d4a004c18482ae8d5b292444284bd094213641db80db046a1f0c9b086ad29563d044a7913f07ba1234249887706fe0cec53d893113c23ecc4fc459580362a1427684e90b2a55ac873459580362a14276895329da5274524859514ce29f450f865b097a1274ab79097139a23742328e988b2b006c54284ed12a653b4a4e8a490b2a29cc50e84bd093a55bc4e5846509ae21ec48b92d5297d165600d84ed293a4d8432d86230b8643f47888f0d0b29254e293949d26c213a4a368a51149e43f48738f111e1a170c32d85958b2a4df24a7ca1f1262) (ReplayFast.packedGroup 6 0xa0c14280231e3a4ccc28e4937933242d44fa4905931e296c46fc66528d11346140827f26d246fc17782e32121126e7a091891446063c51042a79292040e0818a44826311641ef930a82073edc09889f7096a0a0408183b707822824267890514b62a344d5865d278a0a9c09c41038262472406d89f70206127c24d813113ee24dc46f449b8262472406d89f7096a04f42d78f831332134464e4103896a136443d9193020612d44a241039102203443d8917099e040c4ef4131931e0a0c4ca8a29099e0a1411f8499096204c409e849b1f6e257432f898312fe0934543c81b11a613724bfc65f12fe16bc530c4b70ce2205a514ca451356263c25d84a11ef6296a508c4a1097619d48db84d902863bca4d3c65f09423a224cac98f1f6e04f44ae8995134e29124cac905148a197c2508e8914c23dfc4ca4a0f89423c12495c6750d1a237444288d1102e11bc24e8a29125628424efca87141e16bc77d4983930653fc4f1497f92fe03844ef4e89897a4012520c4a50ec12886142827f25e5269e25e84b9141d2576008801f020a0a0c13f83b712ba12c41b749459d4626aa49bc937148a0f0454686730b5e27dc2668a39096a205c346849d11ba288c44294ed230e25aa49bc65d14b5237e2678a0889a310f435a86af076e1a9c35b84d10996291476889ab1412252433a8f010942263c8e4890501b6237a268c4d1087a0edc49b8485079e252452289ab128a28e24acc49d25052516142827f128a117ca6589ba928b19d40898fe8926f12d41db89a7148225140108a21093a3d6a482c5b314b5237e79581111e6910f621e83d1096a0edca4a898f148a128426c887b2326282482189aa8bbb1284332824a889b188c1ab443d87a20f541db9495131e29144e88a8d0942133425a8a0914723dac22f88de882f206c46991ba8407189c47e4201a80e44e2081cf6b1411008e140801100320a1413f801f00463c7495a912f12ba08043df8f43286a1084112844d02061ef421e41038022007c081897f126e3de44ef420180463c7495a895d05b209fc3df8203031e1ef41004203a56a1ef40118f1d256a2574897828120ce0894229843d1f3a24da011ce892042105c95a82030045080684990c5218e42fc83386cb0ec6177420292590241008e28e8023002206f400c827f0f7e42e4832902f040241a4830909521aa10144ac4203804600440de82d90d6a1abc140827f084e4ad43df87bd2046114c83287590406419c86185fd2172424c86290c700721bb44824417a04212b420b50218022006400f90210f263d0a810d13122a619a48ee4347868e40841a29024a3bb1ad435384b30e921f328a9c02325a544c63df92b49cb30d0c72c4f2f89423cbc75350b59cae0a9ca6850a78cea197c26b946910f6220c06d919310f2099c346810f0b4a05ca850c267021e05ca817c2810506133c81749d9893a127c4ec508f8ce61f4a837c62f207940a6441887909b928ae335825492bb291481489488a3b14745088a2b08ce2572832ca0913e20ee4522443da0ca10f48a9908a887b10f4898912aa0cb453c898908ea0a3245c437837f0fa53cae33a8f2aa067246c7b5502f82560eaa816c539239d3ede35a86af0d4e1adc768420385020064011828504063edc1024f9d850209fc09890b9214a424c3df87bd218a3e748635029878e27c2811c281050a4b5a80fc95124753c76059912e9d130a04008801904fe477495a4a178e4e1f024cec1f11179257e330856b27f524b63c8919690d320044eb47bb894a4ada28ec51d08ba11644af451d92b2118450b44178022008c142827f083a106c3cb81be82630a1413f81310eee105c256841c882f288c0989385027a004413f801f020e408420090268263408c09e828104fe105c2658e89204624b420b84cb027a0a0409884530f763c72098d02d027a004400c80bd0412109c9c29023082e1334265848505b21abc142827f044a07c420d851d02624ef4813901f205240841ff8868826304f4098828104fe429c8489045133a4192816c13d082e132c81187271e3b0f5c95a4e8987ae0c6a4cec3ff1339105e4969023270a04f4140801105060a1400f8427089e11344fb81031d121264813827f20420b6400887bb205a4f64817886b203e105c112929090d70ffc8fa821b10d527de1428283047a12cc24c492da70a04f4008828300320a1413f801f20663c7486a90a102063d0c4fb90c5125a1264128906f07fe27641e38a16925b0a0485a84cd099604c4496905093ef007c0088019027a4e1481981031e8643541eb827f21423c74141828509961264128906f07fe288a4cec99d022227da496c92d070227ea811c13d270a4e4c4d99023277b004400f8106a727274409e83c507b646fe8df9368a0470a0413f902120460b748134fe99fd211ba9c2d38513e10d1e1a6834721254e160709317131d4da6140827f212a429c16d90b8a37f0a0413f91bf2149218e22c8862a29702b414c831aa03b1e749de4fc58dfa4c4a7dcc2bd243d3e867d0914b1f723f140a5901ca6c316bc555534da84a2f22548c3b115220eaa99bc5a915a94cae2d48b42a3b30ec48ec8e08a64b00540058104a6471ed49b24a4b94960992981ce8324223e1a97dc3091d414b5633280e328d14b0e25c83b927413c0625d83c11e023caa414c8292391))) (q (ReplayFast.packedGroup 6 0x421c9a881d9012923b636088ec9e0b1b0416d935f1df71d7c9e688cd20a50a3e37b82db0b22414c14791050d82395404088e5279a40d2147c2db0b22414c77d9035007e4f340ad882f280643942ad932d22121b1c394834521ae00e41479071080214248874efb85b6163c88686f700ce0edc14380db03260d0c872855b1df620bc3af82b906f64dc4a9e4efba7ee08e63df910e806b1bdc16d816902c640d48298343006a08e4a9a883d21ca483450088c722093bce2c7859d21f2058c8294b1d8c8241c44afc7e92201190637b806708da20f444b931d2aae49722b6c2db0a3616ac03580bd220208942b690d68b5716ac877460b8c3e181467545aba10e1b3416d82b31e3e3c8c86b8453119210bc41e92eb163a477c90686090c160aec5ce90e328b616ac4af456d8fd241c213cc06f076e0a1c15983cd0a9e0c7405f418582a23bb2067c2f1005e09e482980d101b63c7c791828100e6009c53990fd02f20614755908721ca016426f853b0d9a024c749858f0fea0ce487791df0bd64b445ce856d019e3f14330861d220219b42ea86409ddb1a6c92589049dbf3f5c0af952302113afe372828102a2151ca06871500b223ac843845521fa025c73ed0711cd308648804e4d85b20c4c184836d218e42dc950906d20a535661808fde928b435c17b90a30eaa44242909345221a0c341bc855929ea282c72690f9206a0cdc473857d11e225121bcd10105b21c3429090e506f243bc2af86e902da336c85b9345221a435c17b90a30eaa442472688e711ca477c8588887255e41c4419908686f3154c87c8379216e336e17590d686f34d14385910d06f230ce2c99052976b058451cca2114531ba468d91cd11ca41c4858883314474abc8434a218d7e0c4c18690d7214642dc02a87e919a6421c838846d11cd27ee03880750c0927d63d783f108a127ae259942c93c714fc983400f801e002c10249df82f610cc10681de8adf15bc95c8b0a81030bcc04049d9848229442454417882e125a4ead15b2131273e265848707de0fc452891a09377132c19583ab059212c44dd8a51048249a24ddc4b109960cac24589b3a44646824ccc4a10fb9265605a822e9307123489f498188b243fa4bfc4a110f621f48c9881b0d22083c125405580c6015221bc3b9086d25f63118ffa92f312744c0495b8b52256a4bbc66312f9257611f89ce92930c04aa649458d764b8249bc5391f691b0e29b86c2925b016c986492788ba4aa2492c6e52549241602d912690a3199c4964833808225e23c0c68323d11d9e00791d28eb312b4a46471b8d9a52a2379c48f17691b564148c328c2f1b54379451d8aa64cba0ecc2db03b10d4625183508a0b3ebc76f447180763dda02ac2eb00a910f62658e7c886f12e47c044358cf249ca1fdc2b319b50f9680c850487c312ac7d9439f891a3afa1c9c0351cd10e1e17a871a86931e4479642858cba33ca13bc4bb0d4908067c38a0b1d0505f68b5868a82073bb4468401989620804141828500324b22065c4af2985007e72b838529a1004635a86af0032497c00c851d04fe427c00882dd21a500461538019087a00447ee8167206205b487a801f02c2413c064827f213e00d428e806107ca1d6478d8f17076e040c25a848504ee0a141c380cb0f92442c1c48349148a1364437887d0c2e1d9c1fd881b106620d441b8807120203bc3c086630496063c0be8423124a1f921c4c035086d032e13f94a313e1007e35a86a7073d004613f909f07ca0a9c00c843d0a3a040c24286b50d4e004400f82df086a291406d91c9054e006428e827f213e10f406582df070e1d6478d8f17096a0e22065c27f213e00bc00c851d05be0f94153843d02061ad4353904f02ca057487a90310726032c1cfc57d126d0e4e1538019209e05748e4839f0eb2214421e8f1b1e2e0edc25a839313f60e261f0838910dd032e19e80cb086f356491943e1803214743ac8851054e10f41db84b5090a120423884d910fa206c1f0904f07260e7c50443e184fe427c16f83e5054e040c35a86a70022007c1f08435a06205ac87a87490216441c33594d70f9a112c870857911ed0f8613f909f07ca036c8e483e087cb1b1c3658437220d0e1e19e838713660f4c4ea43e1819209fc84f802f05be018413b8617105e20d441b8435120211548819567124e263c3eb8ea70f7e0f841f287812215185e1488293220e0fec21bc7c9221510d63758061105e20dc3af8455263a4c6c21b84350a4214d488690850c2e43aa3acc2a7087a0edc25a848510f61d6413f909f0d6a1a9c48289e3069624de3a49106920b0a9c35a86a7050a09fc1c4849f13b24724a6b841d02d6112c3a489eb21ea43842bc91068eb31364522451d8d6a1abc140925f21650e2624f84a112ed006626884b5090a0a9c35a86af003240bc2668759126e08d4522851d0942135c43e89051412430c77c8281214a133425a83891f522004134907b086a28e2482c245096a1214141827f20ca0dbc06d8904926f0a9c28e898f054e40bca4a906521710066153848509a2291400c84cb0a3a296c49b898f292a008c4e84937896a1214140828304fe128446f89db09ae036c43d836f2326245c49b451d8a3a25143c989ba928b0a1413f851d083a26ea00cc6b50d5e1d5c1408019003e04ec50493d11f52413c1c190448a3b) (q (ReplayFast.packedGroup 6 0x421c2fe86010bfe02543f9875f120a44340bc90f90aae48420bcc2e500b602543f9875f2532109c5b7837b25ee09ac134837d09c20edc13d810f0b4a162c118820526ae05e40bb873501b613ac3f085050cb221c213cc051062e156c79b83cd21de156c3698ef326024432006d071001a42dc91390c704f243e4a0093db0aae40d48779101051e3f7c188804514650a3e1a1803905e2052c10c805d011e1fd49068cc721ad09e68809071001a42dc13c9227218e0a3c1a58fdf0622011405f434b80fe05442a2821904622a8a147d07104f2489c863855b0a9a3f7c87781510432163c88692a70d1e2aaa13cc5a5244e431c37f8281007204f488082790a42156c2a68fdf02ee43bc10c805d0b1e20c4733910d2212443c39787991d5509e69139101218e09e47ef8311079a4a9c39f90ee84f304f42d2803900fe0bc42a2821902ee025c99687f522124834394400d800e431c0668fdf001a43bc2a6925b27b643e486b853f0695003600390c7019a3f7c01c827921f20594a0090351cd20a3c16f805b012a21743f991092702003418f4279800e431c0668fdf05be09e4297813d02ba1a6c2c790350fea443490683a326e20a448844279800e431c01a9105019a3f7c29f8035220a001c86380cd1fbe435c16d82df005e016c04a87f50fe648343af93ed221e0e0c83885090a9a43bc9c08b6f01a209e21c1c035220a001c86390d7019a3f7c017805b05be0b6c04a87f5241a0ffc6638293066e1a4c8d4837b07ad0d2e00390c7019a3f7c01782df00b60b6c04a87f3216217f492e831ba42e43ba16dc21d220109e61bd858f206a443442e937122110336034816106324e3201ac0cd206a09e47ef831b00d2001c863815d00960b8437586c10e2a239c472920d0ebe4f34877854f017a435c8fa93c7006909e60669035000e431c0ae80d10eda442417086c1021e3c7c791802f0a8e3884a6688e711ca0dec906875f118e0a4c1a5833f2892163c877807524f5033608780071e3e3c8c0668fdf00b6151c0a689731475033617086eb0d8201a406690ef0a5a440413c90d7138a4e648439071030220ea13cd10121de14b486b82e10dd627149cc803481db089483840cd808a001c863816100d20b8437586c10a9e02f486b91010a864e647f18035a0e208948434007806a43bc0768fdf000e43941e6910505b6414c066910d070609e409e815b10aa40d213cc00721ca03b47ef803521de011413c431b8a86440216dc0ed1fbe00d4877800721ca0f34882831b21f2153c16d8381119a26240a4883f206a216499683cb068a442218dc0ed1fbe00d4877800721ca0f3488286eb0d820b6c18d884520a50c6e0768fdf006a43bc00390e5079a01142a783b7050e0acc18e8a32800f03b47ef800720a60e2487c816306350e26003905301da3f7c01a90ef05b60e2488694450a4215540c99105275a40d21c4c00720a603b47ef803521de0b6c3788389032640d401f815b271644142aa856c871300d487780ed1fbe01bc29085392412441218dc00720a600f40768fdf006a43bc16d93db0a3a4414886831b118e48344739311068f14f4880431b866e0d0c6389034800f00d487780ed1fbe01bc030831b029243e428e910d241644140039100863703b47ef803521de01bc18d90f91c9e2434882431b81da3f7c18d903500c20e0408784ef006a43bc03782db076e0acc2a9851d131605a488683af121e2c1441e920d03220cdc583810909e22c246d593428637018436680ed1fbe00d487782db0686517c0a080c9105e0e243af857b121e43e40c2c51d221903b618d90e500ce03b4882831b21ca1b34017805b006a43bc16d834720a64f6c87c8151030a23dc749910d0af20cdc97a9108868f05141a340ed86364394366805b006a43bc37585411362125448a910906f603b4886431b805e016c01a90ef05b60c6c88286c10dd623b448788cd221a414ca2285210a964c2487c48ed805e20f43af920d11da54dc3948521206a16ae9969108863700bc02d803521de0b6c2a6831b0b56414c1c088ff0fea1fcc906875f0e520ae48848693265a4f2c81a45ab806a43bc9ed944521f20614886431b806a43bc18d905327b643e429fc54522010c6e01a90ef0a9a1bf403f82db076e0a1c159810f028a44042a290f9280240d40b7831b06864cd41b98adc868f0e0416d83470e5206448848337092a14fc882449585b61bac2a084950ebe23b229fd2f5221a019c7764347906e115447f80678a7e440201ac03500ce3f7c147c5332201019e01a806721ca0766292910080cf28040ec403583b20edc14380671fbe0a3c87c855d006a439441c940122120dcc1a38d3c806b07640338fdf051e43e42ae80350a1a0b6c2d58b1d21ad019e0ec86f700ce00bc78b90f91e0a40d41c9814b27ba1b1c776837b22124dc48864f17805e076437b806705b6163c0a8910d0d361be43fa87f3241a1d7c39482b922120dec9674f05805e076416d940121ca1b3478287f3105e23fc9199053066e3b7a782c6f700ce1d7c48782b9221a0dec3ae41d980ce44143608f051e2e3f7c01793090726076487c4f17a20a3c1437b828f21f2020478b4f059e0a441278bd10503b23c16298910083b340d436086f700ce0b6c78f8f231e0a3f7c01788ed0ebe202c24a905306f6057c068813500e2) (ReplayFast.packedGroup 6 0xe4290800d2202087491288e511d642c422a92af0b3a0014843827920a507760ee828f8602435a0eec0ab21de44040ee90d6851b167482941dd801a087432790a30dc20c1c7458e81206a442401591a681570a0401c8521001a3c842a5910121f202ac88686e503ba431c50a90a305f200bc9c388eb08aa558482990d7043a3ff4002908704f343f481a41dd8072152c87c91010a420bfc506813b843a435a055c0ab05b20bfc95590c68157435c01c854b21f24404290800d1e42087450690c7142a0e7485191e3005e109ca2b910f25f2442442e8e65206900e6386802d801a14243e0400da1ae02ac877800d220a440401c8fdf0a9200b48639071060204ec8518a3f273221ac85b86e5084e44341ce91e282770034882910100723f7c18080ab21de152401690c720e23c8450a90b726b63322055d071220200e47ef800d220a152486b830126b6555201cd1010072428c09d90ef001a441437480ab20e2077486b4233aabe43e20eec2f7273104ee8808039214641c400691050156435c17b93990dc6287a090d1ed216d02ae022802d218e003488290710a4214c42a190ef21f201bc41c816d0a3a442405f910d05b2435c4e691f48073440401690c7001a441401c85310a8643bc4fc90f8807300e409090ee807300b4863875522121b841898e8b206a00e402282ad066e003488286e90d761c4447388f10d2900e62be8278805b0034882802d20a600e485180ab027643bc11985fd220207742ac90f9051e0a3485b92a70e7d0a3629882e705190a3e29882d9061242dc146d2b124b908ce09d90ef015600e485186e100a200b4829800d220a440429881dd051e0b6418490d7216e08cc38c9087051a2392147c2af0f261f02146c0b7061202e49ab90b683bb00e490890a2827702ac01c90a30243153c90840ab9fbe003488282ff0072428c055845511d627a490840ab801a441417f8039214641c405590f9126a484487785212202017498c40ab85fe151c0a88e69012d00e60169053001a44148388039000e1b0417990b701563f7c14691090276239c9069537118e048481a8337221e012c7558fd70f1643e475f910c82773f7c88282f303ba04ec87741dd800e42dc88282f30e160774147870b07524b3a146cfdf000e42dc88282f300720a1c1db8729241a239c09d90ef0e1607749c386e5221a0c9495341dd8a4248aa09dc535284102ae00390b7220a0bcc055920d11ce04ec14690ee827701cc9da40ab85e654dc4639389206900b6055802d1fbe153c2ac813a805b02ac290802d2146001c85b800d220a0bcc838803900ae23fc72d81dd0fea115481a9109241a23ac7558121221e1e2c147d30f221902ae01690a3000e42dc006910505e641c401c80ab22121ca490688e7001a44140bc828d8d821ba438941dd801a441401690a305e641c401c8729106e115447f8549220102ae01690a3000e42dc006910520e200e40558385221a1c141bd83b70db2141c0058045064a0b4a055c007216e262481a80ab02f347b487740ab8dd20bcc360932d22124e54394402d821e003488290710dc205e4019802d206a3f7c05590b7070223343af88e503ba43bc2c890f90ab24b8a055c6e100a23c8405541798dc2014479081791fbe0a34055c30900da556c05593a6851b05e47ef810f001a441485b8381119a1d7c47281dd21de164413cd0f90ab248420eec00d220a42dc17386eb0dc20edc7908a1f00de153c381910d075e077438989250d7a44242f3910e83bb435c85b9071210e114c106842f04562e3a0bcc00d220a41c4734807c815743bc382814c80fb0bfc908852100fa43bc2a58a0d21f101f617f904b216e0514681859d221202ac886400da0e20034829807d218e05e487783cd1fbe00b49f990b7242e01e48438e6121ad05e603e90c720e205e487c94010aae40d450092111fbe428c147910082f30034aaf407d801a414c369807d1fbe0f342ad88fb02f1023e82983cd21de1b4c2ad88fb029901f6880800d20a641c403f8057005a086403e808f05b20c5418790d70462428c1ff81dd21f240fc2a280910b221fd4877920d0a9a0a4c55186c70b5605c20eed0b720a6015ca0090352ace1fd43f9920d0ebe0a341498291066e1a4c88482b92ac65312047d0530da6023c2ab930123ca05e688681658b3a43ba047d05321f2164418d407da0e244040069053001601f4843807921de023c04a86d30aae4c040a6c59d2219023e299805705b20c5498c859121ae428c3fa90f9241a500418f8cc7206a0d34884407da0e2440410c802d001a414c02b807f039208a403e82d9061e435c85b81dd2082023c81a9401207d01f603f910100a6428c0a690b700fa0b7c37e854d16ea32ec2a290f8829b414c37f807b197604ee87780958b2243e2029c00b00fe44048298ec1206a04fc9fa807d0c3e181437f8aa9197605c2006d071001a01a403a80731fbe43bc85b802d220227ec2998095247e4972006d1011e420034851921721de4ffc85b805120e209e47ef802d0a66014c8638315179a3b049db9267221240d419b836306b202543fa87f3100a42c492e860502ca43e40a6858f0afa443407883a3018e04ec1348ece82cb05942ab85bc812b397c86b4053801a428c13c8fdf1e424ffc85b82e520e20864016805b1e3e3c8c02994610a66)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4432015c6ff05020034790802b0bfa00e40168fdf00da3a8402093412202279c2658605030208944198ae7088e009c52782730662192c321864d09320364128896525ce468a016c03921f200348728f2100fe00c429d802d210e016401790a3143a509c86b8073221e084481f86c901221fd48ef84fb0af215ec884876f206900be0169087007243e486b800d21ca1b3402c853b00620bd47fe91750fea40d48ef920d149248cc884833725ea44342c9800d21ca00c43669233066e292488492f5221a011c829922728060344863813d019e042a016c02b0bfa1bfc03b802d23ce43ba016d0d70dfe3c3c017800d007201fc2868561005900e601586ff001a439401c8fdf00a6154488090ef0c0a017478790d7005e278c11c4055829a414a029d10100723f7c00690e5005617f44ff90ef0a521bfc99a910905023c8430280771e1e435c50e8053005e0874851905310ba09e201cc02b0bfa15749a091010bf61812016d0f9001a439429d8cec805700e4829802d00563f7c86b86ff00a627b478782d121de421c108805505ea0bec8518f95218d015600690e50a5233ac7e88b7480a7435c01781790dfe4cd48848053218e0e740a64053801a4394294803111fe1fd490690e30b3a428ca21910c807300b40158fdf21ae1bfc00690e51e4201cc91392a729122874863910d005e428c01c90f927b64cd487791090a52017437790e3246a144201cd2a7221a163c0bc402d80563f7c86b8f210a4200b4877807b13da440450e802f21460034872843b047100b60158fdf21ae1bfc286802d2912279c78782d120a6421ca828211045e187c5ca811f16cd00b60158fdf00ba148486b800d21ca3c84017802d00e6489c9538a1d218e443485186ef0d9a14448b08393112e43e481a920d02be2782016d053005a08ca017cf2105ea0bec85190c7009a4edc9338399081e46b2016c02b1fbe148486b85a52202087402e800d21ca00c478f8f230b3a165c2cd910d073a431c0a282fb2152278c3fa87f3221e477c90690b1284e54ec851869310620aeca2f85d513dd00ae140806d0082279c01585fb030220cc2ae8555004e049487c955f21dd00ae03689e70dfe3a842658f212772428c02090d70502003487293c308a20fbc013802b0a4215742aa90f921de1644829922701a2431c81a82ef032500ae020828100da1bfc75083ef004e279c79093b92146440400690e5268e04944e781790a1a149430f8ceb1b5a0a2469d400d9e420034027802b1fbe00b4877802f220a1b4c2ad91010a12443c01c90b70dfe4ee4731806d06220b4c75090a321f2435c06085fb27864bb4200852b0c0a36b201cc02f220a00ac7ef8039218e03340474039805a00340179105220200ac7ef855b007217ec302861f210e435c17183fa807300bc882802b1fbe00d618c8317218e001c851402f807200b4877802f214600d444d88eb0d8214843748710806b00d401790a300563f7c01c855921f24404290802d21de1ba400692af0b22421c829883302c2056c02a4035805e428c0158fdf0072156487c91010a4200b487786e9001a014c47290b1255e16448439053006a42dc140830d21fa015686380812069014e16c802f21461b0401c8521005a4a3c877402f801a0bcc01c8521005a43bc3749101005e421c957889b11d64c9a017c02b1fbe00e42ac90f9005a43bc790806b005e42dc18494290e0a1cfa017c02b1fbe00e40068181044a00bc88786bd00d6148401690ef19b620ea017c5ef240900b60158fdf079a153c016402b80aa44140299087005643bc03c92168057003402a9105005e428c86b8f21009e014c8438e53216e0ba40c09101043a09fc299807d20a601c487e8013206a035c015800528c21fcc2fe875f2532109c103826b0bd2506a03ec02f214601548828f21001a013c02990871ca642dc880853321ae0ba410e859d221a1be404990c7062a01f2049c80b028a51444214053801a01548829101005e428c86b821d00fe3c840e4822f012643bc30f8605015242dc50e830b00e6014c5bc82fb218d024e0068055220a013c9fa407d99760252017c00d00aa4414880804f27ea43bc225910f21ae1b2c0178e5d08020bd4a17405580aa42dc05590ef220201f4851813b0c9d01f601c910100aa42dc05590ef0dd21484049941b00ee435c2e9939d210d015617680390a42003486b807d147e431c851827f05ca0abc81a83650a3e547488786bd00aa421c87e809702d6506c54e8108812f148403f903f05b6025a172c6eb00721484172800c855f00ac29081dd9cbe440203ec0390a42435c180870d00fe00341db81dd206a01f485b83230dd628fc49690a308aa509c157407d805600e429080ab21de017472d90a3012601cc03b9053210e084403e41dd8072148400682e703ba02ae03d80aa85cf0edc386807f21ae42dc1918a3f214609fca13910f0d7a0154a938291a10e43f482941dda1ae0c040ee809300e60b9a0eed0ef21ae0a04148910d076e0c04386807f064a4a9c173409383ba431c17f80ab21de017437482810072148400690d705e240d4015814b05ca024a179c44b221d0bc687786e900721484178908722024e742e9941a85e30bfc00690fd05cf414c0a2910121de1ba401c8521001a087404b82e588aa112c157c8eb26aa443a148c2ff0dd2) (ReplayFast.packedGroup 6 0x9fc01a802b216e003487290d700b617f430f925d112e22648ef920300ba41c4a1381811066443c52886c90bb2019e88d903480bb176c31a405ba1ae014c0098fdf0aba43e401590b7271e43bc37b8a030c2e12a401a800d21ca0164838803b0bb6086c9ce90870f7e443c2fb841f0c6e0fac1f48205016a16bc59e4059a1ae00ac85b80131fbe00bc9c790ef0dee280c30b84a9006a00348729427221e17649ce908704c22b9c99c8e8e80a7004c7ef855d21f24e3c87780692abd00e60179440806b004c7ef800d21ca148488085250a3643ba017c0131fbe00ac01a90b68027435c01590b7001a4394018802f0026210c22a81dc802700ac85b800d21ca00c400980591125004e01c90a3005642dc174805b001a4394018801321de017484380792202482c59990f9221e019434986c5057244241bd937100a6443420c890520e2431c9b68ec10af640d2032c00d21ca13ec3e285790af641c488495472069017600990ef0072428c01590b705d2016c00690e5006210bc9e388db056e1bc427d837b221a4dc4884907f0af240d487c8ec127b6431c7309052802700ac85b800d21ca00c4009889d00b31ff40ee4013805642dc174929908522dbc1bd88c90072428c92e801322124dc488689050ea6431c18a8d00802719dc02d800d21ca00c413d8f1f1e461b14a7b84fb0b8619842b5801310e61fd43f58e5f0c25014e1bd802b216e0aac9b88fa7218d004e2b58677210e09fc00690e509be3c7c79185c309e6198443987eb0c261f148388059009a17ac063811b0026414a01cc02b216e0ba402d800d21ca00c478f8f230d9a00bc3f1907100721fd43f991df241a1d7c8588b9d0576064414993ed0cc20cdc1fb83fd00a643e402e93db21de2dbc94c925d065210b42e186770ad6232a02ed10f0da20cdc00690e5173a0aec858875f005642dc00390c70d9a09ec26f8f1f1e46414c02a8099221241fc19f873b206a05ac920920b21de1bdc5b7925d0fb20e342e18877047501662e3817f10b5015685b910d298a4f92029c00d21ca00ac85b8007218e016c01889c3149240d4884804725ea185488693e320a500e601590b7001a4394017803103b900be006806721c900ae00690e500560c447ef8067005e41c400690e500560c2c85186cd06223f7c01890d7061e431c16c8281007243bc02e8393206a01543fa920d2aba06440299109066e43e497a873e80ab0034872803111fe3ff41484053801a4394015830b21461b3418790c706223f7c01c90ef00ba0e4c81a803121ae0b64aae819122120cdc97a8edf00a900e600690e500560c447ef803121ae0c2c85182d900721fd490693ed047100e60179071001a439401583111fbe00c486b830f218e0c2c85182d9050223fc7fe9053210e4f6c87e90f9032640d2017c00d21ca00ac1888fdf0062435c18790c70616428c16c8217011e20dc22a880320a600bc87793db21f2014c29d8386805f14a4aaa402b801a43940159071005e3f7c03290a30072431c913905300ae435c03387e280730194851803900b200bc7ef800d21ca00ac838814520a64f6c877852900ba1f8c86b4065807200bc7ef8f2100ca431c0a58145206a414c02480732751019601c802f1fbe489c7609053027e40d201cc059007200bc7ef800d21ca00ac838803b0dfe0194913905300ae02043fa87f9241a480c86b808f21463e542908551220243bc2ed94e30b3a421c758910c811f0bd43734081801a023c8724065807200bc7ef800d21ca00ac838803b00ca414c02b808111261ff4047c067012102068638065007200bc7ef802b20e21bfc00690e50102442499a852121ae08c41c382fb152e428c3b7816e810300bc7ef802b20e2003487286c5249a440203ec07b2751019602c8039005e3f7c00690e5005641c401d93db21de14a402e80910fea477c585823880b300e40178fdf001a439401590711e4243e429d805321ae0e1c8518059218e0bec03e8073275201240bb806480fb00bc02990d71fbe016486382fb005600e40ba806584622a5a02cc02b20e20034872802f1fbe43e429d805321ae0e1c85180390076489c7609053206a015c064857b01221fd48ef880509f603bc34c847080a743e47ef8151207e489c8634039805e3f7c0158e7c805f0034872802b20e200ec37f8f212772428c01790350072414c064805321f215ec0a18059218e4d14886806501e20d34884893f0aaa0592032c57b0d9a202440388f5111a1cb463391090a4224fa02cd053206a43e400690e50af60d0c7b08807111a319c29b910080a70034872803b0aba4cd4884857f069a01648638f6100a6202487788f50a3a4bf48864059801a439497f86d121ae443c1ff85df09fd014e00690e503b204ca01cc02f206a0034872806d0dfe489c95390c7221a00e487c855d27b64cd4877910903b223ba01cc58f00b100be00690e51e424ee485186cd00da279c37f8ea10996109c0159071007e014c0179227254e0e940ad87f727224d1c05d90ef0a42078c880908700ca00e2029c55d1d9900be829806d21f200bc0298059921a43ba029d08700be00348728f212772428c36686ff1d42109c01590710a1a148c88080398c0a2222017c03f001a439479093b921461bfc750806d005641c486b945921de148c88087e905de431c2ce802da68a)) (q (ReplayFast.packedGroup 6 0x44040008cd321ad0006002800121f2154c8778013220a00bc85b86eb005a431c015800d21ca23940188efb006e40d2000c001221200b4863802f216e001c8518013220a1bac015800d21ca3944727903520a60db495040018026441401790b70dd600b4863802b000a003487286bf0e2a549c47388e520a6477c034907f206a4f340ad80d121de154c87c936f00024b7404f402f805a431c01580050026441400690e51e4201b401786e30dd243bc2a990f92202014c01c91090af213e48518309274e1b7c88793630d8500e60099105000a00bc37490ef0aa643e488086e5221a00ac00690e50e32239c8ef92e9206a00e4851803d0c42443c3c2870680730c2437a402f801a43940158013220a00bc35f8715006243e47289035239e15e4884857511ce477c27e86610ba64834036802d218e00147908f232202157c9ac85d50f8a1c2c887907100ca428c0c8829308da4e2c19b834106720fd4843905305ae16640a48039016a02e456390d707ee097a01cc191066e1b5c385803f265250c40c180b7118227b42658785177100c600690e50026441435f88e723be13f42e988e5216200ac0028553220243bc9ac87c5255e443c8389087044a11b40c09205214500be01580050026441400690e5006e00f481a90a306121bd4884802f0af243e42a98169220228a4877402f805600348728013220a1afc01e90a306121c5447391df007641c4a13910f007213da016c02b001a439400991050d7e00bc884803121f215e40168715205a3944473803b007a40d48ef907121460d9427b951d221e00e62ec9100805b004c88286eb0dca00b485b4031805600140099105001a00c4872402f8056004c882800d21ca00e4886804321f205b428e802e80871d548518039221a4d1485b8013220a1bac00690e5007a00ac021910f26b24402021c72f0dae00ac00690e500264414728903506d21d2201cc00d21ca1d54851802b00264414372803921f2394481a938b186500e601580050026441400690e50aa644048778bb5051900c60b68553005f440451c90ee8057004c8828043000a00340099105005642dc17683791fbd00ae0028013220a435c4a28d58800b004c882802b1fbe0a3c0158fdf0026441400690e51e3e3c8c86b802f000a43bc37d88b71a3500be009935b2209001600290f921ae0034872802b1fbe00c400991050d7e55844a49053210e511488686e50e2e2244473903523be44049268e5f20e242dc14090fc800b435c00690e500563f7c0099105005e23ac22a8005206a00e4829805705b6504a01cc15f0b7100160158fdf005e23ac22a82db000900be00690e50026441435f928f0e2e43bc00991050dd60482015c02f0026441401c90ef0dd200ac85b800d21ca440402a83092146435c3f48d1b20e2239c472846d2162288a02ad101005e004c882803921de1ba400690e50c1617ec8e69070805f004c882802f21460bdc86b402f807243bc01590b7002644140178043a18e0bf486b402faa4a010c485802e80a7004c882800d21ca00fc0208043206a41c485185db1cb100e6090802b8026441466d802a805f05b4119402b8056428c00690e50026441401791090eaa431c01c933120a500e601791090056428c3aa90c7007243bc02989c121f1014e00991050dd6003487286bf1caa23947288efb206900e601590a3005e44243aa90c70086004c88286eb001a439402a905300a600e451990351ca243e202ac00d21ca004c88286bf1c9e018487c89150309014e037802b214600bc8848755218e010c00991050dd6003487286bf288a443448a931100c6239c472908723be1d7c72690351ca243e488081630f8a03b405e402f8056428c13f8013220a1bac00690e50d7e1c5447388e523be1d7c83f9035005e43bc01c8313218e435c466889520a6421c87e9071110e440201cc013220a003487291170922059c0ad90f9218e393c829402f801a439400991050dd61afc38a88e723be41fc81a88e50ebe00ac8518b6f279a3bec82990c7022a0c4c0b38ae28057004c88282e10056239c01c402b805643bc0378007218e0034872803d0026441417091df241a231c19b805311ca1d7c02c910924ae015487c92e9206a00fc0b3802f017d0156159851d2456414c030805480b3004c88282e1001a439435f803d241a0a4c46391df0576238c00390c70dd609ec03f84df26de46342bf877921f217141f1823b02da203c0ac8b3480a7004c8828039801a233c87240358d621d22015c013220a001c86382e1001a4394015802f94424402015c007218e00ac7a690f88057001c863800d21ca00f4009910505c227cc57181612abd004e02990710072428c01a80131fbe00ac85b800d21ca435c16e9101005e155487789c50c82421a017c039214600ac85b90d705ba014c8388035005e004c7ef85fb19b2421a029c02b216e00e48518035001a439486b82dd12bd00e688080131fbe00bc9c790ef140609fc01a802b216e0034872803920e2509c02c910f0bfa187c36485d924ba01ac0c08833112e29448ef806680731efc01c86f9221a004c7ef802f271e43bc01a800d21ca176c01590b70dee4e7c84390d700d6063c50186170952010c887841f0d920fac1f48f3923aa17f402d82070b3a02fc0919052807300e402980131fbe00bc9c790ef1406) (q (ReplayFast.packedGroup 6 0x121c24280fb01ea0ae2155c9430c46250201fc03f2a1606a40cf82ae852318bc53642818d061724334823d04de2a1498a805a844b08943e94023821e0ca4011403f83d65424a85803f091a121409384db275e025a11cc683055e09bc1558a8483a3074411c8a7884f30abc137423984722a3c541899104f2291c25e818f0ce61f0c26f84e509c60a04148865d0d0e2344469885f113e160439c89eb08963df2148c963052218e452a88dd1f3622144c38a18850312f40c786730b52258c1488a551f362864233849d130e478443d887f2326245c041884104421e7c0e485931cae4ab44d14279a9ae264211cca47151e2a0c339899103a20b5ca6b86730f86063c0d581ad0522286c11c828104f2269422c951514610a4626f84e505210b5e26f84e529ae531c0c7829114c90aae07a805a84d712dc0be42338ba207d40d2934883bb19c42d041d193222a0c0e881dd04d6535c119866f09be13940c781ad04720aac52a426b83a20774119866f09be138c2d9865d04d64722119c93d0b52535c0c781ad12824c5c11941dd83a2531c0ee42bb83c607b404b42b99e660abc036826c83bb074415c94d72a46067c11c82bb05ae269415b8a7114621f0c3d481dc85af535c8e4818f01b6137c27284e10bc622ac45888b311464e9416b88c513450b5ea6b819f2392036ca9184df056e0b5c3d488c5145d0b5e26f88c514c50aeea6b819f031e548c26f84e509c229a44d485e3056e22ac5448a35116619e43d4860e84730b4c11c8a6885730ae415d82d38cb6197452a42bb857219ec15d88d10d150aee33d823709ca138c788885e857319ec11b84df09ca138c5348a5929ae09fc330818f0bc622ac781885e855f049c15742b7aa1a0a0c157c123004d0aae2f185af29310a9e7ab88d08527133c031826c8523196c2f188ad247100de7a78037051f0af41ed41d183a225b2146c283099a19a4136827303e6193404b813b04f50a0e093950485031394271823726f9077633784e509c24e940ee87eb08fa53620e8c1d1132109e627284e30d160a34468847708ea217a0e8ca83050209e40e881d3052629b40e889ad03920a0c33781d103a60a44147865d099a28ba148ca9d0392267c1488a128527072451e89a1145a0a46266828384da12cc1418060851f1274233828d89ca138c0be847d08fe4df2141c07509c2439a140ca4704f229b4541866f09c2139430889911176221454784bd130e2a74512427b80aa4b1213cc279131a0a0413d427f896619ac13f4281896619ac2e9827f8ae6472213dc4df21b909e65478f0d0cb619e43e184e509c64df2135c0db0b06097e44f92e48477063c51542398cc22962119c4df09ca138c11941dd89ca13840ee42338cc2160c45085e2844b164c72b4189935a252c2648188843b181c4cd4211a52e186c3d8922a8313044c0c441dd828a22d20ecc7390eee27aa0e7c4a108ce4c8466a4193816a47420c8c3e919b9062627084e30cfe47f413341858e7227aa055c3d1015506061e08f7e82ff063c118417989423dea0b6c0b5045905a6341949682cf0224234822282cb018c13a4163a4361e74763415f897a1f0c194849f10d1056e26582bd075a124c7a9401fa326245c00f415187d244a20a6c10b0c7a073a0a5c0ef0293476c520414589c6139440841438996537a09fd0cf0866420a09dc09726ce0362099c19f012d04861e7886c823708f40c486568217131c2d7919081e30f0440b40ef8cba4152076d47b11a5035e2598eba819f127c74440cd82ce0cc406c40c98192402c16f911e81930b741748fe6818f445417a91368183009c0de81c301f24dca05fc4af04b102f624691c0805b1ea48bf4011802200b2006c011001902ae00889ba815300444ec40a3802243f204fc0110145026600886a8812f00444b7409580220f82049c0111e49023e0088ee081030044784407380223b9a036c0111dc501a60088ec280cf004421e4065802239ea031c0111c11018600889b880bb00443d9405b802229f202cc01114f5015e008879a80ab0044539405380222942021c0110d71009e008802680330dac156401180320044268403f84a60954242864304e100f610782191f9500e624e8e888047131c8cd401993a2004400c802280231ad435786a70d6e3b4452283b70ce200444c784a10cbe00e450484b9102e16a452d4039802219c452282a7076e1ad4357828105060f4c4e8803d00721d5c1da4039931e128425a84cf09b22a3443d887d1106464c48b881b10f200e4a5f40118ce2291415383b7048a27dc33584b5002226ac01f8a0907a60f4426589d113e22a3436a849f1396117c4b591e124a646aca63859314a624aa01fc2a713ee00444d584b50cd629141db9043232621ec82c8abd13e100462678011151a1d4c504403d854e0a0413f81611f2d00ee23289e480731ad435786a70d6e26ac768898f151a1a4424d91892372181c535818f10a229da01bc91723261a0413294ad133500c626792c8805f0a6c77b402d8cd229cc8cb401385423ce2006c12f025a009c7739280800f11242238498800b05ec02f87d68003004c882800d21ca0d1c000800d000a004c00385688057411c1384007a2024874003800d21ca004c88280011fbe23ac22a90af21ad001e01580130e324412000c013220a0034872802f216e) (ReplayFast.packedGroup 6 0x28e051825706c20304a8381838cba38ea060c675095e08f45de8e050b66197434688d12326229479590491aea374c19587b5099646bc0c1866924da26dc26d80c103fe044c2b585a10a1a187a0c1c23d29ae060c969436184ae028c33a84af0992134427085c90cd22a7493689b7017e136c06081c10f220d841b485f1138e1454502887b11a203bc5e489871b69138626880a3088e541a268c0a3104a0db632e8e02854f35e44124257895e095c1c682a729ae472413f819f01f2009c16d84d10b7e43c4722862d1c4d0a9e1c684af04ae028c15394d72392138413f819f01f2009c268836d088f196c32e8e2c86db19d434693c511a2043c502806f0b763d9a153c38d095e095c0518d7929ae472413f819f01f2009c26884c901a319d4153868c81470db406880a3197212f42238a9d19522da432e905511ba22144c38c86888f13ac33591c91952036c5b49055088e234c643889f1dd2524a223c4eb097a19cc24e898708ce220c0be88790c5e13921b6c0d1193e028ea9180a30d0613dc33594d7239203e402d827104de04d4223879329260db4a1a44f78d06133c139827103ea018a275c65b0cba3292272c0ef1949124632e8e2e81a3124406884e5193e32a465c85b30cba415446e8885190e12f409c874b0ce6127440b84d70792116463592bf1051139664f8ca90b66197463f83c119723a2424e8c8689c7325c64a85bf092913861c691c901f2535c0cf802703de259c3dc822f00de187a26fc1e5004d13462d2944b013e14542b0449b8b522cea102c4c5023e0812248cfad092112563168fb0892306ac9dd94cf01f2009c0f7822a88fb131c10240a3895e19a405f80a309b511d607c80d90c8e02fa068c38d2a163e2499e819f004e03448e44471871a542c0f5861f0f024a5c03a8645004e034405f425f84be345a236c6750fe23caa22ac79f25760eba228c97529361082224c297236a0dcc3e48ee48827126401ac413289e27ac3518034888f005c00581c28307060c964443d97ae18bc71f443b97aa18bc71e4439a9de0ac44f5442d830e0eaa214c65f2a0d10668ed80ee87f7127c3ee43e38cb6197471443ada1f61a3218ac3151c8d0e0e265937f07f50d660808026862b2d0418a8e1118b216bc32f8e490ce61a34469881b1eda38ca18acb411c92384425e8315075a353c82c888310f203bc719431587c60c545a0802b1c2239241ac83a91c6603bc46e8885196238446e08419093a0e0c26b92c108b237aa1fdd1c908a204041f78026875319ac0d587932926507c51541df83be0d8e40a8008862b391c5a083631c220eb418a8d4f1c9238cc32e80ce86c7391c5a083fb07520cac1c183b7096238445ea8e49097a10a462c84a10cbe1eec1b18dc11d1e46d46f580db08c251a2214ce49097a0cac5a085af1c661974077942b11ba1d2c44289871b821e4c7e68297236a1d9ca1a87f687f70fec5a0842917a6383c0108dbf18ae127484b80e31c6110a61fd8b410b5e384462c89a71c91103e5aa89a717ad0fee72383fb081e2d0220cccb11c6625646e0440f9c2216bc11e8bd51c9238cc33984bd01de197440b88dd093a22146e09187235e37aa1fec7470e8a010a1fdc3e31c8d0f8614b83e907c23a3a1f8c7931cf10f8e5a08d8d029a39221f0c9751cda3e3c19681a5004d0f3694890688797237424e89dc875b0eb46a7438387063842015c4cf065612bc1c6802b0526018c0368fc304e500ae0f0819f00550eb61e38e10875336341e08e10874b129412643a3950e3db21ced32524c90e662788582872706c41154339897a0ce21c6c4af26b90e261a08346870f4b34a874383879233ea1bec67d23c10de625e84b71bd90d8e1e48e49196233ec4e592c11bd50d6625e84bb196505167b58e48800b0514002434b828a1f7a004c14500110d1e0a2869c868705144704341828a1f9219fc4611bd50ce625c8d8e863f0f1c067431ba4de22a47b54319825e018218ac5b31c6505362d7814c86273d644c3431188c23ab2187c3c70b5e033a0a0c985142205040a793c4861b0fa4488430b922e1d0a183c0b92a5d08163a985a9290d061e0c38204860312f424f8f6b0772462a102c07704090bfe2d482fd8ea650aa17cc4bb07724fbc82142f793fa476c8b442f389921f0c11b9193122e10e443742f187d23d4a177c65d22d108968c9891704490bb633284c911be48b4a0a4145828a2a3a173c0b30459051652e8a830ce6051432f84e509c6547c469916885c3063ca4542d787e23422169c7b10f5a010a148c18f10a10a06157827284a312840ed867b149506063a387cc82d312e40c040ad815a4d2c0508026814709440db82810146018403a816883a31a0c02d8274828b0514541418980c609ca0a2c99103a20b8414881d105c20b5c547814505a616bc09e818885a7535c8e495232a16067c068933d004d051617081d1028a0a42155d1c929ae04cc04d94da828b2a3c17081d105ce0aac33987c312960b4c8e494d709be04cc13f85151dfe05144ad905e85570aaca6b91c9026601bca5942e785c2137c270827f21b10b9604b91c885c32a3c0e882e1298e25b2170c62914f23e6c33987c314ba2894523865d05c245a2148c29112d90b8627284e311a2237442f888508fa261a16dc09f29b6009a16bca790c4629b215cc25729d6)))) (q (q (ReplayFast.packedGroup 6 0x1e4c1908edd16623fbc29f8559133628140e4879f0a2614ec24ac3fd29250ece1fa8337099e13dca848029054214fc84c93cf0d961d8c7ed829486430fa43da84cb07664fa4175c41f1daa468a171c4b709722c0216dc2910a064eec051807f291e10c417187b90f7a1644793849505b6005493b85bb0a9e0c8486690f3215a0bac2cc42e38522140c218807f05c64c0c24a443187e23f42171c0010522140c03f85bb0a9e433419083d9175642f485682e308622b82190c2970e4e02e42b383211cdd12562df944b0a7a12542a2459b8b76153c87845038b26140a2cccae515d60bfc56f4503814601fca4785bb0a9e43c459c85510a7d0f9628186dd07c9165e29d858e892b2cf43ed8495166901fe03f85938522164676e921b0af2199c1fe85550f62488210bc6830215050628093b082173b742e4921b0af20ff4289953880ff01fc085865f0282085c6544581a7760b6a1d1c4bd096e324a10bc65f0745055e543941480ff042c2d7865f09ba235c40688dd110a234c40d9189282a036c2c084cf06561a0c250865f052212a40c8807f09ee09cc150810f06de0edc26c846f1d12055c25b8217175d1606085865f09ba234c40d8f6d11ba22142508291032251fc26c83c11afd04361fe8f128217028c7fb858101463fdc26e88d1122e19c42d7829107ea028c19b85bb02163c1c78584f700520a843c9909921ee1b2c14a883512021dec3b187651082217c2b58c4c80ff133c19593bb03d60434031810f035e08b403f8f19076e055a085cc1d021631822c7c5550f81154e51387c089ff16cc625429189fe2cac05184ff291e154c2c7859111a6206c14891888b2319c48b48b388b1f028c27f8ac28abf19c42b585a90b41154e2af80a309fe2b0c2c788d311ba206c44291891e8212440c785531db62c822c7c0a309fe157c5618671291e1a343458b3d0c5e3d040ce88191036245c43e849126c22d1459190ff1ed626742328b0d057a2ba22b4c11f2789157e58b84ff814613fc2c7855f0ad2197c26e88d31036290464b88251c0915a65f1856911a2464c93a8c3e8ad3137432e8c368abf15a42e4858f09fe028c33885910cbe137446888d3122e206c520849717664a5c3cf95291b9653242af456989fe163c2c8865f09ba234c40d85688b23028c27f8c3c8b1f13fc6d344778cbe08d4338876101c615ac3fd84770bae23122bdc3c1283913fe051857b09fe163c32f814109ba234c46e881b110a3db48c484970922063c5b18edb1915163e2c18581aa0e2fa227fc57b0146160432f84ff09ba234c46e881b110a54547b68f41092237622c5c4b70f75160605185810b07197462545818af6137446e88850922545436a457b8af6197c26e88d3103615f67b68db48af7028c61345798b92199c258879110a215d6a3581c08ae7197c32d8c388ae3209464c456d9c1a36a47a08c3e842307ac341821080630cac01845699482522c0ce8dfc8abf38146d48a41187d15766508e051aea11b62d9846c89ff15740f584fe8abb17242ae84ff896213fa2aec7910cce46622adcabb1e822c422acc6750d1a3a5c468918116350606258878f0301155e5b4862f19591556258871d0f7e0ff43e645538caa2b0455381971629153e2d48b388a971584369850a84b712bc01383590352096a29ec5bf289643c2271c675277d0e0ea2584e319310c868f1832107b107960f781e5070508ce1e08b96805f00bc39280b928b902fe2d98e028147028c5a280a30a9602fc7cd87911e5a08cc32e8b3887070d648e440bf81464ff43398b390aa6028c2a593fd1672155405f85570a1a153c25782450aa20cac29e81f125da2674265838329f21c2c4fa80f901b20ff41cd83748aab028c2a58555017d155e28684710aa914363d8850c8aab153c9fe82338ce62ce4119888310f2154e995868c8a9f19aca49879307523b743a3874516620ff4169871d0f8109fe1f986ab05a902fe05f854b01464ff448988dd110a45fc3cf827f095e08f412285bb16721544195823308e214f40f884cb24464bb44ce83830e1603e41fe89528a7b1b5456c854f162d08ce25e8aab130e2c5a05fc54b01464ff448988d5010645fc3cf88d10ce619ac257949307523b741fe823309b602fc0c781a506b2145c30f8a05039207fc54a822108c22b3a119c2330322244c46e8885097a511c3a58b390aa2154c1db83cf0a7a11ba2a9c32b099e3f348ec455185fe2c322a7c49d0a8d153606d88c48a97028c5954549a5da47b44ce4547897a234446e92191d31151659b862d165d150e569862d15ad15062d48b368a7f2ab43178b3e8a7b4234555453b8c8a4f0229cc5a9278914de25e89868a6b0cac1e7836e8a6704546ba45318a16506c36986d91d0914be29584bd09863742296c51d0a5719cc44784dc8a4b0364a7c857105a5148e80b8937202245ba28ec4bd0a37131ca4145158a0e2ebc22c8ba08a231c7439080428a1b1eb43dc84fc82cb133c0b2450788c2119c6cf44ffa55a07043a3874505a5139619583cf09c913ee4f587470e8a0b4c27d804289fb0ff44f544fb8b9e1dd227cc01d0ba251ba272c4af1af913861e488f2876707c49e140a1879e0a5c05083b289bf116436a44d18f6a07c4a7240f1893a03c2248c49d13a50d860f784de86b303e41ac42578cb61242060c3ef2591) (q (ReplayFast.packedGroup 6 0x17ee31191fe874712ec1d145f380020c5216bc7af05ad0486195812080fb2a6c03e45ef89963ee204cc4cb013117ae33e87ce8bcf196c8d945df8976292a2edc6230f05176626791d88baf12a474e45d38cf645921fdc65b07f5171e25c84bb18f517168c4821b2a6116f625c84bb18fd16e625c84bd161d16ae25b92468b3736ec3dd8c528b33000457b40338b3600cc6548d7f09d238ea06ac5af093500ce2cd8599006603549a686710d0638ec6bf8c4b097a1d4c180865f09421eeca2391e11a8a36d43178461021606446ec45a18cbe12840be455988c215622cec5a90b5a37d22cdc5a90065166601985518b52380a17ec9fd1a6d046637687c3113e08dc2b581190e9a20443b487ab0712241ca53873d068500ce2cc82fd0aa200cc2cd865d1afd166e5cb84bb0cea1a3446e8885130e356c25d86750d1a23448c9826503964f1402f88d30cd63e6ca4987391b2a50ac9e78d7f0dda1f0c44f82370ad60464a53874d140e361c4088769071100ce2cc8551097619d417e85fd06c61a3446888d311ba464c40d888504ca166c01984f51839166e5cc84f5183d0d8e32f865d182900ce25d8675172225545a5865d279e1a349e288d111a623748c9881b110a09948c494152a6205ec02f89df0066037c1b1455185fa154463f45999ae60bf62a882fd030613a42b4c65d195113d62509189041a553a17ec5990aa215a417e44f397f6303c1f88c3485fb0bf465c438989ea13cc1c442ff8cba0bfa2ccc5511c0619c432e868d11a2464c8218c9e805f131401745938cba196c5e2459187aa0f922c2c9fd19aa34522c0c49f16f515c61dc8b8a8acb0ef473f455181aa15422aec4b90ac915462a886830aba35fc2b88581180a0c0462645818942197c25c86710d1a205c46883b9122e3dac6a345718ae212e42c08c4d0ea63daca1589231fee22144c3810b1841160632f86710d1a234448b8f6b1c7515c65a98bcb0cbe0bf22b2c3b920b115762a8865d0ce245a4469881b0aba2e5c60e91891d4e063c4288d868abb1974338916911a6206c17f8bdb18c24624753818f10a239122acc4a11da515467018d730cba1544a8a8e19290237422a8c7531c310356a8a868301a908e624f922e8237014c8da40d58cd64724a91855101ea08e402d811b0ba203544f587b90c3915563ad8f6a8aa315542a7855500022cac171872b0ce22ce432e8551102e127c57e45558b5e15521ddcd73077634d22aac0010aca15742ac8555077635ca2b2c0010a7e157600083d719391566a1f8d748aab053468345438b522c9a29fc585078e3442245c08114550e760718d448007000c1ce848a8a63130c298453d8ea62c02298c4c71601142690889c706e1051e82d814720051146338949088971f2c3a2946e873b1ce476b42f5a5b614243e64045808a01042f942e9852e114216fc23108961592064d0990192402416f913481930bd47f940c7873a032406342dd8a620ba41ce853d05ba3fc42ec8ff88a7b3fac2ec8fe485d30bd41749119222a17648894531a23a14c406482df200d14c689e91370bb244ca297c14d1b0d0b5616a8c7e8643194c190452da19a3f6417490ac8a374864867447786c208ba23ac241240d0f9614b8ee523690f6636a904919590e760648ff487070dd436d836e83ff0b240ff88bc86434b1c24c42db804e0d6406c42d5829a32e2153c32d08e90a562d98d7e8523197c316918281472ebc5e8886316b101fe6b98f2b193d00be08f84e28027382c3178bba8003164c03f8b2b00020cac03f82910952028c3c980bf1fee0c842dd82db00264eec793802922e643dc87885810d1a005446888d31036227c23b85710bb2436ca0d850b0db250d434f86a1005e0ddc16a839d076900a634181eb02c9004e2dd80a31fee01fc05f829121ee43c400991730d1a2344469881b113e0a9c4128476802702fc1fa83370d06133c4ae82731f5e13dc0968013005242643658295106a24043bd86970ec618bc2978bbc85b70a443c9800107061a0c2678f2905b607ac79381648707028c1488ff700fe45cc34688d1095200043c9832107ca16fc86d90cd0a7a0e0c1ec9219286d11de7068c3f08ee3812281c11f1d7910c6333901c87b337346e584f11b910a9e64c8be316c24dec64b410d901a235c26e400180fe2cac1488edd00fe028c05f85910f263fdc00084311e4e0a9c2c0832d021a15748b9851b02721a343a588d1122e1f443cf87c10aaa144432387cb0e6d04363c98f270b020cb476e95092a1607ac246859719961ec41ec810c854f16fc1f2853d21ee436c2ec8e0a8003028c14885911fee01fc000855d054e45cc7fb80bf195232645f187c716c1000603f80bf052216440518ff72a2a16ec87880010f3e14b4a42400185221e4c03f80bf0b220b6c2dd90f71dba00043b1859705221e4c03f80bf0b7643dc29080a309520fd42818d43234614c483587e721b5140e3418273091a0ece3c982ea85b701fc5d8853c80ff0b6c051807f291e0a442548edd0f26164419085bb0a9e166c87b83b327921a3446885031e4e14fc3a287cb0e8e0ff4169850b0f82436c2aa86fd0bb2150c5028b3e8a7f1e4ca4794930a7e1e7c2a2d3cf168914fe321864521ee14ec3e0861903924fd42ac90db0bb22b5a281c0a300fe523c9e4868d11a2245c14884a905b6) (ReplayFast.packedGroup 6 0x456a94ff18e507d608580010212004c61b8b271a5e03842a1929c8217004c6258033042a133c0958f751dd61a0c2af80130cbe07d46f08461096e3cbc3dd8e2f1b6e042c13141f58abe128432f82150066133c0958f7503f607d477580130ce612f43dd83cb04c611ec8378e2c87970f441e542158abe004c6258ca9041b128432f867509760854345817d041a0d5a2afc0131c05122e66a8da088f7234c46e881b110a3a9ca9884611bb10f9e61b8e051a5e37f4339864e87970cac52b80531f461d2c8da91e108c236621d3c49f094230121a2c8d1232641246ef4343a9fe351a0e8cb85154a53f45a9415587a2295c02984b1238a2582043c345080d004e0438013074e00cc0aa84f7155653fca918b5682ab00045c5410d81ca40aa009c5a900260e9c043865d03a20434320849f168a0f1c5308df2821b1974775810f0c822d141e380e5021a05520e8c013074e1974339868d11ba22141e581d1093e0c7cab68461164507461e580130cba19cc34688dd110a14dc469881b28561d2c1d38001010e00cc1f38f6d181a1b548c384e1076e33147628d1f0f260744a04812d0915009624f849d15dd004e1d3854f1c320e9c012847b1656039407788d311ae227c4068e6b010e19740198ce703fa3744a4084c3247a1e9c3d18a43096616ec462874d1a2e1b1439c834313d6070447387bf002624948be41fd83fa255a23dc0011a6900961d38001021211ec01280e52539009623d83a7000204240128c0288f70e9c59543e780022bea0e8c4cf0762546c24990ab03a10f2ea8a8086874f021c341877f0065098e341823f0b92199c3c88657233217c4a4986d90e621d220e6c81b0c2d072e33880a987960bba043c0a9010e2da2054c675010e197405480010c021a3446e888503962ef455682771719072e33a868d0002073401940a9810e2f6c04381cb006602a40e6c8d12326395c08788dd110a13245c58bbb20b2127c1e183b70a8e2df49918bac819707345c540a9810e072c468891713361e7ca68874b2326395c087922903922374442803306560f447648a57091a12141a5826301fe032c8de80a907fa16dc289861e8697173c684426396ae2eec5d692192a6107364fe8b56839719d432e934d0d19054e1e3849f250502a68c98917257a42d41d3817306120f62043c0a9010e054c2d98ad882a7021c65c80a900021974339868d11ba221456c8c9f0aae31da043c0a90a9e02a40a9803300022d1432e8675010e1a320a9c6750cba1a34468919324ea197433a868d015200040198afb11a2245c4cd879f232648a40e484c911ba221434c8b2b29ca546482c408786f616cc33a88d7101a234c44f88d1114a464c32e8a8b1aaa15ac75181130b46157c072847b04c6054c377858707ce07340e580870d9e23e41a54557897a1a921ecc917232648a485a81c91ebd046626592548153181430e869b023202a401985a911ba221446a808311a6227c46891931052118476983d9093e31da1ecc3a3130e321c76e8f9b1052118412284af01fe0f448de87390a1a28ac0c787930ce219742ab83d9294e088427881c90b2e328a34ec4611051032e19580ca8d371a6c3024451821e114234dc61d11ba221408c80a900661ed43359495197214dc643879307d217bc922461d8232327a0dbc1b7034e186e0928129004d046633a82ef023219d405488d12326186a08cc67505de046425d8675015200cc46888dd232622143488267130e072408784f50f6a53949e18d1f0c2741642f3c3c319ad13d6265823d095e0cac07f89b2823319d417780a9292a12cc335865d0bfa154427a81191c3102de1e982bd016e4a1a08cc8d311a2245c8c984270cea19749148e5729a2266c0e681cb1486382c08c8d3489eb234c44f85c90f2207042f8873909de529a1c1c383152102a601980a909ea184c30244f58cea179c177867511a2234c46e91931036221434881c909ea1a6c34c87b52785179e33a82ef187a234c40d89fd1a6902a630285e70d3a02a41d18be911ba2214469881b09423a9c8c484d7031e11844288c8c815300cc1e8832b099612c4055810f02521874054874b2592488c8e383ef05960a9234ecc9f0bcf00cc33a86a905dd0856250869d0bce553c40c821523011aa633a88d111a623748c9881b110a412435484bb0d22099c27a810f01561b52354c67511a2464c824865d1ba2234c40d88d107a23b2461f80ab19aa04a46d480a9235d1a9e33982ee8d3b462425085e70436553a34dc4bb130e309a17ec2fd187d1a6646888d32326206c824832e88a31d2c228469799aa367a34ac10f08f91a4e2d98b0c8cff1d4c87a4655898e1f0c9c1464fa0de476ca60464798822cbca7f8d388c8300046aa463d81ca4f5231bc6710c6b476c17746218ea632e230ec8d1114a114230dd049105118666ad849718390cbe36a89fd1a550a9602983fd06ea0dcc1978a4d054a010a30bcc3513fa34b230acbdb0c5e391224dc5b30935184e469881b18ee27f45f446118c22038c0728bfc8c2347dc55a460b91a2181633882ee8c0316cc555420d841a29ba2a1c5af0a850bd602782f485b7293416d43e1895e0f82128c4c104a1058e256816280331b6c00c45e78cbe25fa29fc66f0bcd0eee1dd813d0a7d11462d484508a9f16bc2a74415882a3e4a21cc0490871))) (q (ReplayFast.packedGroup 6 0x8eca49443b83320fa408082f504c60cfc32e862922fe1e7c17f866b08aa344219fc65d0c52244c469881b22fe1ea419f832e86ff124c244841e867f1974314891311ba2214469881b22fe1e7c25e833f0aba41644fe8c1d078617bc5fc433f8cba18a448988d310360f84606426385ea0664080800706fe10ec19f888310f22a74131433f867e353a21dc43b110621e4353443b88760cfe24f833f2ad910ee694855918110dfe0cc8101000e0dfc21d888310f226d4131443b83320404003855f136a10ea2afc3e90abe363432e917f0f3e19ac22ac5ef10250dfe1bf887d103631644fe8d4e86ff0dfc2af84551b1a15dc2e28c588aef206448b88410f3e17bc67d455f8aba353a22ac4bd0cba45fc489879f11a6206c22a85ef0abe30248b68bf48abf54c44fe846b19850f868c4818f10e90bd60cc8101000e0bd432e83e10c5245fc3d48b230cba18a48bf87a9097a511c3a580130abe15da2c2c3d5079515de6488a5f1acd157e32e862922fe1ea448988d311ba221440d856519be1b54240c3d50f260f2a1f0cb41292a19cc10a8deb0ab2316217ac1990202197400382f50c52004c48988dd110a120411e91af09da52541f08ae90aca2c32276c4ed07e231aa276c56518fd120632e82f50c52244c46e8885068a113e32e86291226234c40d83f110ea13b45fc43458aca11ac2378589076e175c60e42f59682525417a42638cba098a17ac2f510fa206c43a84ed18b10bd617a834506ff11aca988c58868b0fc466783d10bae333a17ac56507e233ea131c43b12250666080865d033216cc077831f11ba221429b8d1f0202066407788dd110a14dc32e85b3000e04f418a93cf0f52367407788dd110a14dc32e85b328561d2c13192bf05ea11ac66b42f58036335a131c0ef11ba221429b82ff1ab50666080800704c60bd458b865d0c5245fc3d48199068a127c68f43458cba244c46e8885097a511c3a5917f0f3e19cc3ee83b71a3e15743098d9d0286356a0ccd495033212846134199984e19cc32e8629097a1f741db817d08d645fca23874b1226237446980130332321c66b89290b3608d43d4879f068a355c40d874b257e18621a2c4b103821f0c1bf8d9d10ee13341ee844f0f0e0b141fe42f59b82098e3398537042b220c43c82ee83ff12741e18289249e120420341019c32001c1a283150cba04040ff84ad165603bc468891712621e4c17a89eb042a374411dce8f0e66467c77241ff82020d1432e8b2b01de234c40d8585187a34d40038315165603bc07288d3115a227c32e8da709663a6c39c89eb03821ddc9778e0a82cf2bcc4fe8aba820319740038345062a0bd459580ef11a2245c49881011ba212bc11e83e91f1e0a8c10a84cd1e7a017490f93e900ee07cc0acca4d1d1d04060038345062a2cac07788d1122e24c46e88345000e0c54a89862905ea2cac07788d50106235c40685b304c607fc6b9800d1b4e339c266823d06564b241f7808902ce08ec19584cd01b604041ac815900c60b241db83aa801b13940068120838749fc95181c283ff18a40ff4541953a32ba292c3b524ae47e227bc7a9297111ee2dd90f0833322b440d86290cba170c0cc89772a3e15dc2f144559a1e27f460c43459c320d14003867308aa20a470889310f52249c0e9891d1b4e1fac54e8cf11c1511561a2800704c60a0c3398e110c5207fc6b9919503e60b9220ac3d3057a11549b243cb852e0f949e98420874f1e4c1518ed500ba01cc9f443459c320bd618882f50c5219bc32e868b11a2245c4988dd10cde18a432e868b11a6206c11f8c3d19aa27f40ff8da71a6a46bc6b94343a97624c2188c0071c210bd670c800704c7197410ace110026327a0dac4cd04e609b432181b483ff19740fdc5a90aa907de2d487a90bb506de4988f6b182106d6141828d03e6025c48c816f00820952085d52324fe535a019c63513f9004e2649262802313149314007800e004c5e44007800e00042af810b002600cc0fa81b5036e127c0088e3a836f00046a240118ce600042238010836b12cc335823d0b923e6c3c88851038205042f8952b0e921cc42f48683036e07fa008c011036a1f720fac4bd096e37820dac17d08c207d2019c0070002042c01984b30cd606d43da84cb047a035ca6b91c9137e50c419892d3244617243c881c10be254ac17a8a91142e0f6a003c1fb0066042c342855f0026001c0fb8d47093e07fa0fbc0330026042c2af81fb000e1a1433981f7093e05046398f9b068a41bc69f41f78026042c2af80330d0a07ec00381b79052272c65440078d0a07dc0da80071c7619cc0a08db508ce111c0be80118c5e38b2003c4b30cd6132c11e85c90f2221440e082d7034e495ca9587490de61cbc0db83b50592001c00880970a4907fe0fb8cab1bc219d418841f7897a12ec65541b58f6a132c11e84ab01320fa476e93c303fe4b2c02181f700ce3f840da8027083a0cc420a41fba92a042a0facb1f078e34920a0c49f093a3462085c1f50216004c0a08abf000230141e383a7006649845f284cf0d0654541388c2d096e19c42d7881704c63fda0a0c013021600040a08343167505060858033002607d410681fb099e1a0c13884f72a2a00040a0826308f50506000865f097a1eec33991b90d1a41bc3198647042a3d2458981410a81085626e859883f7) (q (ReplayFast.packedGroup 6 0xfa4747826306d60f9c7fb83b3229245fa10ac00d042a197c6254215842a234c46e881b110a09cc29b8db486d7486c3ce8733083a0dac8cf43838cce1e74922435d9952312c32f8012865b248443c854f0d0d0b0e00680071c650a3649881d309ed09ee198802684e7122c61b426b88ce458a030c283051a048c030827b00aa121c07d809700e6528211dc74b028508563379200834b31dc1e18c6a833305748e4418587761caa081c6710429012602487f682031ddc0c28d16812b18dc4fe4087958227f457c402f8b5200ba035c3d10bad006e33a810305dd006608f93b2801b001c080801900d604f42d98315117e234c46e881b110a003400d808708c20cba00dc00d00d604f40cc801b012a12ac11e866b137e05661988118812b040400c8095020200640358007027a0c542d988bf11ba2214006808788de0f1c6aa401b801a0404003806b027a0c542d988bf11ba221432e85d3033200640d2801b010319ac2558454803708ec6ae8d1308ce0f1c237400d820201ac003813d062a16cc45f88dd110a006c32e85d3033200640068081010e32e434e84af065608f42678eb308de34041db84e5052e463c794874700c62a42043c5b3117e23744428dc7092220a2040c13d062a16cc45f88dd110a1a74040400d820201ac003813d062a16cc45f88dd110a006c46888a50cba174c0cc8019010e05640068d0082b331b40908451257d021e0cc810100d6001c09e83150b6622fc46e888511a622b432e85d30032021c13184af058605642a0408782020064043809588ce371a043c1010032001c035813d062a16cc45f88dd110a020623783c11b2901ae0cc8019020219740038081010e09ac724866f0c521a2c46888d511ba464c4598083110a48dc196835d00d62bf42c08b2480d7133c314812b04da09cc54e81c91d52190c04a8e7100d601dc0c7822108d611846708de907a625f428792871bad0d7663c858119250cb633786290d162374442947f068a118419643459a5a15746b4432d8cde18a434588d5010605f424f8d2d03a63e92135c65d0a0e06d41968315164a19bc314826a865b0cb40da85070cba0d14337862902fa1a2c1d188d5010646540e48fa4868b0de46f684d710f6220c8c98879120632cc3bf866d05dd0cb60da85070cba51fc724866f0c5205f20dac49f093a3482043d495168902060cc80190202001c0408087036a019e1f4823d099612ac965866b00ce524c918924484a704ac3bf8283232a190c32681f3027602520dac0810cba392433786290d16234446e9193110a48dc0d281b515fa157458741b5850619ac8e480f50129021e003810100320664040865d1c9219bc314868b11a2234c46e919310c2227c4429237168a021c65c812b036a0edc1e9846f08d63402043c23b0cba344c6ae849f08ce261c8e494d70ad616a4237847901b6063c0438586847712e42ae89871a41069663c855d1901020632e8e490cde18a434588d111ba464c4429237047602045a2415987d20a5c20d901b1995020611e808102b246bc161415981fe12bc7d68253050606940ac42c399021594636423b9c92197433786290d1623448c9923704760b0c5a242f589ca018c09042c389ea04ac65c423b9c92197433786290d1623744429495163216e44c3408181fe0f5414b91b512ea0cb4040809d058652ba0ccc0190202001c0cc813d0b660c5445f88d310363db463041998032318400c8101000e0664724865d0cde18a434588d3103600644fe8d548333197411d81991c9219bc314868b11a223748c98865110a48dc17a8345158a2fac60f8c350656133c09583d108c212dc0e983ab1da60acc21f43458d16234c40d84a9094209341ae80db068a12d425b947f07462c946f4832b02560f4411f921b1d660e0a1a2c4a10d16237444288d31036135c3ee846b08c20edc3c983cb19c10bd6337862905ea128463042f58d16237444284b909ae11846f941998a0e066433786290d16234c40d82f5096e1a5c61a42f58d162374442898702fa1284614419986f2066211dc65d04760fa417a866f0c521a2c46888d32326206c91b834507c22fac4ae8c1e868b1a2c46e8885084e0cdc2b284f30d160cfe469881b07c10bd662d820d1966098e1f484cd047e4b2419684a91e7a0e9a11dc23b0cba19bc314868b11a6206c6e3849718c108ee32e8dc318b618dc66a41999b861eec62d4019820219740038263027a16cc18a93cf0f520bd441480070202066413182f5003212ac09e83150cba16cc9e7879f063e174c1f482ff0cd61e4ca499245047617bc63740198cba16cc09e8315279e1ea441484ab047a03bc46e8885027a0c5432e85b30ba60fa433591af07e21e4ca498f8f09da1074266801885eb040413180ef11ba221400d88d310363db4003813d062a19742d993cf0f521e7c18f819905ea30045f685ef05fe2ff200dc46b00350bd60808263027a03bc469881b1eda001c18a865d0b664f3c3d486d50202098c09e80ef11a6206c7b688dd110a001c18a865d0b6618a42e9819907d20bd41f8834517ba25745f742f581de23744428565089d098e080865d04c618a48bf87a905ea066419f88290332040417a8263067e12ac11e865d0c52244c46e888522fe1e7c00983e9087615743358559099617bc96580672489156663f84558f26) (ReplayFast.packedGroup 6 0x10416780b10a220232135c26b19c9023616e8f8d011a387a12ec373224203f412e426b97ee3cbc67a425da34609c20c6cd71183636146b28f2e81ff373c6b280fe80bf063402f8cb5012238546f78e4b194e272a07fcc311e5e379204ec0e70122082401183d50f2643b466583e507d603fc07e81bf24361e741ea84491996014c1f6809d07fa0b1ca57418d81ce008c035802301ce0fc4123879309620fa420e82a31daa024402f818d1d6e38520c6c18d2171091e1238e14831b12c41b3836503824344813850b219215fc0c68c48848f36441de8cfc84433cbc87f8e42831b38042e3818c8417180c306822081cf38547258091097a017c71b8dc501ce31720c6cf2f1c55039e33287ba81bb542c9dd82ae811f01b4322864304e209bc2468127055e023c0c6405fa92a008a02dc663094e21ec43e91931036395c91494150496017c07380dd00b5077e1f4950d03d20a0c0918507044e02cc90741d989460ca418241d3814e4b6a092c1252a35008e0118e1482ff05fc12741cf8b4a05c20ccc0b3045d06566c98df1056a33fa011c0231c6d01ce19d886e807712dc24f84d310fa08d40cb83df0075016e0ca81de8077218440d824b048e101c205863f069a0cf41a840238122354c24f802318ba27f440d887d00762dec6f7403b9aa6008c62e809100b6392c25e823f13fa206448b8209099a00ec6e284ad0f260fa4747887503223b541b58e47234619e4a3893e8807702444fe881b10fa2074041866508ce073c01d8239076e33f46c880b703fa04ac7128e47250a18ac0e4826a80b7354c62e89fd1032464c65a84bb11b2391c725829b17ce48a46f781c90f6a4f0ca728dc5007633f2011c0731bde076465a8e4b0122008c72387a9124e074c33c89311b8a247454e87eb19e23902011d1c901ea548c6a986850d06016c6c8826f0cfa1d4c162802280e7076465a91c901ea548c72580910412020426680612a2a01cc139875d1c82391c1368d910ea618940cc82c522bd07666a9849f0122392c0ec89cb1bdd07660488e4b096619ac6a981d90f26524c1f482f10e7210746c88287058a07fe194855d109a493a0ecce4b0d0212ec6a9849f1b8a119c4bc898723c2177c723887b10fa22043a581c90f6a464c4258861108e395c087825d2516470c67e900f05660f0c181820b03fe0764206425d893e119c12e8d908683189482b42f187d21e4c1789244861b190c13a425d84ba0d02162c3b91aa5068614183e9099a0c340d082c510590846108950a86833bbc27a430b8ad61392182c75308690b9602c8228854b218443e823884fb048c0598507044d02460488e3684ab0f4c942412183520952048ce151c9604f45ec812104fa525453f8cfd18ba08d40488d91054a117c2328def1b8a098c0028cb4812309f4a4a8c5d02aa024465a42a5a92a31742508cfd1b220ef480f427d897a09f41528c5c857712f499f42a599fa037c6a9427d99fa354c1e1849f29ae53b40c78dc5201e09f42328def07be101c43089d685171f247cc427da9ae067c172809b01d247220bdc06d045d04867258bd902f609f409081551969048609084b1292a02cc62e8def05da3d4406d8e470a8214d4092829908ed09f613e8cb5209a4654457812b1c8e07840f38def0a8224c417280db12360f9c62e427d816609f46a98c5d13fa20648c9850f245109f68e494d729da10e429b813282f72f6472580b302f652541ea8d9118ba19942508f6b1236206c1ae855f049505ee6c883011aa5046e05980e9857608ba048c4a119fa12f406f8d5307a203a46f78f5108be3b4c0488e4681d30f442eb846108ca371206fc3c32741024643d800986160f62002c3bd09421a0425e87c309b2114443d887d11020d742ee9193122e211c06f80e92452099ca68899b02f6017c00287510e9e0e2c1c7834100121fcc40082f30ed60d1c13e828b08ca0c14181870f012102863c980a102360a94876441ba776046a152c01d0a0d06861ea84b1052e0fa4665841b0f1a0684152429b9aa613cc62e41298e460a6c192412187a20af49a581290241157e0c780db0d1e52da0aad195099e04ac0f081e702a904a609481252296009a2acd303016a469208dc3d10656046a2a0c0b307a605ba29bc09b29e5143e0e4822e8a0f06840d780268237028408d44f788421f2473b44f5aa9e135c25c8c7c89e736449618e1489db0a8401344e58cee539a1ccc6610ad6169c1cc44ab8ae22eea245c23528f2170cab44479968e11945a6446b969e117c5a344619d92253222ac4b9077a117c2694451897a206440d801f1e89113e4fe8f4f103110fe04b8258887712e422c83df137a08e20afc3b908b20f7c0af44119eca52fa1f3c81b06b90f8621692c887970f448de43b3a50a2eb21d3c3d310d9094622c825086bb1994a0a42c3882203ca146c66521fd030619584cb0181038e0718b46842b085407280e31691085654980eb1531004e14a8b06801b003471d8013001a001c7198ddf0c5219cc26187a9051a18ec4534013842a19ac25982c300260d74131845486bb003410a82c300260d7425e86290ce636d429b849d08ce220c0be8879088e22fc030854e86bb0034701427380c2042c8ca4013801a380c13989b51952111c0094273801a32a44bc8db4842b0b0c314800d06ba08fc2668215095a))))) (q (q (q (ReplayFast.packedGroup 6 0x12ec5868c1d02f235fa15fc2bf0752098a15fc263057e0b167c38e8314164f5c98142c38f2e3bd41f68c511f3626d47c38e8300a2486c99692571de251ca15fc2bf030a0f5c08490250c22312c68580e1160d0afe0408c7f04c6361c688865b07ae06140d586750f26253c515887513d60a1c06d87391d560d4c424884f109621e443e868b1ace448c260921920b235d215bc3b702e5089633a8224856b197c32d8c1681bb076c74b4081810203746b942a392621ea448e87eb05190a8634a950a81bb020406e8da685031dcc1f9426f8b6636d20a6c5af162d03de0d984a905020ba2065c0cb17910376040826f029a386407b80dd0ab2544c2a88d791c220a5449088790d0e0a6e3118e0a852b24c46e8428d8cbe08d42e186230bb617ac307414d8102053470c42818f3a486c1b38f8484fb4a34606414d829a2caa137c08104d700345dd42478ad6547c2ff859e846724c45d142178c462f3a0b0c6290c462f42040c0811ab6020410b409d831e0584114408f801a2e7a040c081013a091c131808f06c603dc2ac8233183230546088c17183e19bc31183428467156407b823284c700345cb424781ba001a119cd871b1a529446889171b2a24c46b341e38a221f020efc67122d238ca0d0c9fd171103de26683e92a1a07a4488828304f9039e1dc8c0c8103027404080e7292a086c0d080dd0ab23fdc63084b90942391472486230cde52940be88d3048e206c24040e78102039c0d080f7292a03742ac825c81ef039c25c80f70f26077c1db83bd07ca0bfc67941df8942197c5078e89031e44944ad40e7a92a039c07dc00d16ad039e250865f04c61e4c0068007175a2f5449880e712362df440d858481030204a7681df18c2077c06e80fb1aaa4b0c2ae8e2f1c6a078c4414227893e0ee41a741df895a077ca768227181a037407d84b9093e0ee41948f6b0ea6247448f86d518b2314c3f588530f5208cc15d42278cbe12e406e80fb0602352c6a78753044d0206040821b801a2f6a040c21b0f2600340038b57010227ac8e4873901b62e2ca748bd50daa3eac424421b89420c0410d425d98961b5462c81f718a503de07b80fd00da08ac117809b0a0d091e6f9845f1a0108ce445842f072103ee7418f87234a02cc505408fa356533c07d80f5011d037606e81af01ba07ac0538228844f188ca23421b971612e43a9865f0ce6511c8f0908f04361fba110d4fb1ed90866a4780b10fba127c559420f9fee311c62a820f180d05a63d489311172222a073c3bd08be0aea04ec0e7013a17cc0b4821915fe0ea4131948f160e0b8c5808b0f0d26057210cc0e7013a05a458b83a90f26098ca47821909422b0a10cc4b90be62c8c5a287a91262229c4918623110a2cf422a81b321da2ba20b4c09d0be6039c0b48d5b0752098c14a836328fe359c0ae8d9482d305a410bcdc705fe36d20b4c4b90be60ea4131816918c2312c27f86d50cba05720b4c21702d238ea10bc4a102d215ec8008dde813b0274586809d01ce2c5ca768ac30f2612b425c818515f60ca42508235168a416450787c310f6063c739886e82bb1ea491e409d81ce02740ae8d5a841f16cc18f41918cbe12f47a4415da9da30740ae83151a22543c40d88d30cde197c14a868c82bb197c0c88d1128fe3d2204ec0e702ba02720f1c8790bf50636072902482bb0574a76818c832b303c4988c00831b0534630415d8cbe1284814857a81ff12a411f84cd07d245041518f3d00b9039e0068b9f15562e5c11984b91792001c300865d062a19bc40b8bdb093e4f3c5c587a904c62eb2058c65f133102760a68dc681231374592408d92a208e203bc12b01664e5c2db872705be1f0202fc0b303d2089c0cf81a9056d00f60f192a28047008c25880e700be08fc01e832b07a225c409584cf00623acc4b083ab1e5203f40298705057e01dc1fe81650586190ca29403d8122082404e802301ce017c1318463048e1e4ca4a808d0cce085c0c680b11bde17d42e680ff02ba06541678ea500ee41dc01e906304263f220cac20920e644b4107821921123e2c7f640ff99ca2fdc67f80ff19f1063601180e700be023410b921b0cce1e4c1318091041212c41b380b1084612342fa94630c961412058c02301220824073805f04c6023410b809d08c6091ca4a818f016238548c3887b10fa245c40d929f18be177471c415d832a0ad478a8d711b1603fe25082ba8163373c6188ddd051a37c2046c0910412027401180e700be098c23182470f265254258818d01fe3b2c13582b5011a02c40ae941b0a1606043a3864306e2123c12e415d8046039c04e805f04c61e4c12380910412118ca4a818d1d9609ac07f82b5011a02c40ae912b23c60b44a6a86ff059e3a9403b8eaf229a450c8459075228a15bc8a7415d837e005c7e740b180163f3a046c0910046017ca4a809d0412039c131879309620234a4986430cb202c40ae83650442039ca49864300be44fc24683eb05010886a0d820908c6063407f8ecb04d60ad40c781bf002e0b3c89d9133206e15fc7008221189105760ae91a308410576138848f06ee057413740b181ce02340118793096203f41508ee506ed023601180e706d20d9c27b802306ce0d6c3a2809100be5254104809d01ce098c231818d01fe3b2c1358793047e12c4a1a82091d6611d40df92510016) (q (ReplayFast.packedGroup 6 0x3433883b70f2607447d689eb179a0da484c8bcf1456196c311903d0b86063c46888d311ba14fc48b88ad110a1b2c11985e308de1c6c41a89010ef61d8c4208b7f08be2eba0e8c00d1fee1a3446888dd122e2214119846f08d612847ff8e8906e5033e00680070ce24d840a3831500160edc2568e8f179e196c311903d11a2237448b888504660dac067837320b106fe0068350828f0fd4002800b072e0ccc19584cf0912124c3c981bf233e107205dc00d0d1a2344469891710360dac05d81f880170fd4002800b028e133c11f832b09523acc095892912c203f48d7800707561c143ab8f3d1e52061c149414787ea0014005812b028e25c400381d103e60a5e26783ab0e0a08fc2568499030e09d43ab864325be524a0e8c3f5000a002c0a3812b095a3a3c1f6414787ea0014199800b0256133c0a387931dca0a7c3a481bf892608fca4989eb0c860bac13a414780161e4c1fa80050256133c24484931f3227ac92283910619002e00583f5000a133c11f8147037e0cac2548297236a463c6688eb31f3e1c9c18e82c107f906fe0058147001a4d8433881d10f260a741fa8005099e33442dd81bf025a4a847a182bc837f002c1fa8005099e051c0e88793053a0ec41d591c50d420c245488421095a27ac23a81be83a3051c006800b07ea00143c9829d03a20d9410acaab171653fc5ab41d187ea0014199800b0f263b940a38309062e0ebc3ab87010f81051e1fa8005000e003400593610b761e4c0a380c326260744393831506ce43c20e8c00d000e0c943e0941b0f3e0e3c2b18376828f16ec0068f671555030e160871f064502ee337868d11ba2214468891704660f0c47980cf175d002e0069361000e0fd4002800b0b7e1f6c06180bb025e146418a836722e2459c8ac901506a645e205dc0070186003418a8367028e45c45528aa709e22a8a005c00d26c2001c1fa8005001604b409785bb0ce202ec7c88f39055a3d0c935895d16fa074410a903b1f7e0bec81c42ada8ca544205dc3f5000a002c09783a707ea001400585bb025e001c3c9951128364fc2005c3f5000a133c156800b242a02ea005c00b074f1e4c1d342ad801a4d8400383f5000a133c1f885bb055a0f9c1d5931f0a9616ec00693610ac6506c4ea8b7c87cf0cac19883e71dca041ca0d8fa10ac62a5c98f8fbc855b1e543c49465055a0eac98f8560855b0cac1988333055a041c2888fa113aa2a5a1f8c00d0b761e4c8608fa11555051e7e381471f8107ce1e981f287db133c8d8826c87cf124c24493f91db10f961d380ba87b316bc57443a7a69e3a7a1c8ced523950a2e3c984ad05161f0424983ed2a921edc38483b4871f16b4291438b8e3a51d437f83b486ef2f045df85db17850dce25b8bae86d72e044988b8c846708cc5de43678c46189c5df429d853a3a7a1b2c12d025e3d0a1aecfa304f6124c76a41f383e64a121a8c109057b074410a902a851b1e7c146427b84f63e8a0fccb4716ee27f45b641f3857a0e9c0fc81f306620d44013433d8d1a0cf446942eb895a0dac175435385f614a45ba4351853a490c4ba434f95c224c45754057899e08fc9658057083d0d36249842c868f2d1463094ff1aa90cfe351869f0f6d0c0e62881b906ca108216fc33f16c90afe393832480232d846058ba2800b02040bc811f0022003415f8bbb16d208dc4b48b5708522f245ed8f51000a2eb41f88b7c857f2a745b484c5179e196c31185028023047c3378179010212b40088793057e131400684ab068e0fa443a841d031e0a1c1818623179e0b7c90d8a0f0e7207fc5a4430389560c0c5ab4347895613145ab82df0942136443d8343a3260c166058bac860702c45dd42bf801a2da2008c11f02f20c0c18289b500222f3c25584c50bf623744428bbb20b22e2a008c30502f20c0c08f80110cb626d415f430582f20c0c262811f001a0c1454e833e860b196c3118304867f2e9c7a88bd08607047c54e808102f20ad4006866f0606188c5b2433d9036032a182c35703b620a2181cb6116b62d9425c83fa85e300345e342ed83922652174c4e918c10b8e33985ad0aa9086626286750d160864468801f20190b7e2748bbc823f05e4040811f062a38446588e330cba0b74104823714ea04f43c994ed18b212849618d4f1c921144002824d19f6036c2c842dd801a2f5208fc1790102047a163c5a919e508162d48c4a823f081416380070862111c2748e3b023e14e2168c4a1141e46dc26c818f12b621ec05a91931faa08b2163cca905fe32e215fc4e91c89081664f8e03040a386215bc00d176d0ad664f83b918ed06ce24f8f0082f301f46ad40138d26004a03ec263010205e40d9890906c631fc33a8d7300fa30746ca82b510ea063c8c488191036464c48b88d30d22266c34586071b190ad66b38f511b1901f633a890900fa30742508d951afe359c2a382ee836705e41318081056a3a0c7c38a0b016654b40e488e9036610c43ac897b28ce0fac1038f6918fe455425d8691104e464c40d887b11a2307432f84a1282a1a3426c80db0b4a0ada15ac08104c60afc63f8d73056a363460e807d1a2235fc6b38d9501d60bb203ec793095a0fa497687b5133a3b5420e807d0f810ad615a8c1d058e361a167c18f141d0b1e25d85fb067e188c1ab81db1acd0afea76826282f3020415f8c7f1ae6) (ReplayFast.packedGroup 6 0x19bc2fe808102b21a342d28165040225ec0df930301660fac103872700f2159a0b2c5fd02ce05920d9c3f5005a006403e416387ea00b408f866f00fa002c16281630cbe196c0d98c0682c70fd4016811f0bfa002c16281db0c46058c03e818507ae042481281d11872083c56041d183a203ac59b416382c62be42148c0683b70fd4016811f0cde01f4a07868b03b6234c43a881b0432063c57994551575076e262866f281e1a2c1ab88dd03b62214615855d15e107562ae884d044d06ce32d857303662b020e8c3871d2906fe059952c837741641e18bf8805b002c162802c8373061c34541af8d4a2b620d0cdd3031313047a881db089a3832016c00b29da00b208cc4bb06ae076c36a405b893e19d4345929300b6139c468405b893e19d434585470da900b6016805b18ee016c08c8c0c82cf188c7a88d2682cb35343118d5082c734c43118d328233002c0b2805b1a6a05646aa8d2b0cbe128421487930016046402d8161103221ec8c49157031e117c21086750d1a1694a0d8d4b15f6331431680b323ae34f20acc4bb001619d446888d32326206c132813fa96a462208cc67500b6002c08c8c070cb640f4468919302ca303c60084c9114e48a40e4813e823319d4016800b0cbe1a2c46888d311ba464c40d88850f26059408c84a108e61a448c480cf021e07240c783b7227e10841bf848d07620eac38292fb0459046600581650cbe016c69b8d230cea1a2c28d88d080b700b402d8be9005a016c0058165023205640b18166830f32b43118cb082cf0e8c3c98cb91952328c4fe93a11032069448b87270aa5058e3168cac82b300b4092cca913fa206c65c88d32371046602d802d193d016e08c805b18a6002c0b2849f0cea196c63086d50a8e0814346405b8232002c0b2805b1bce058c722405b8016059433a8209024a188c316815902c6016a0b2c4ad00ee21d202dc7930976127c51b8dd500b613646ef83c313fa337c40c8727122e1d0c3e041638f86197c25d849f046e058440c887b28fa5154aa784d90676063c89f83dd10ee120c491882b133610cc34841618cea197c2a3868d097608920acc0331c7504963c9865f093e19d4345929311a2234c1db881b28aa27f40c7913f06fe123495e8e3a823330f432f867501a30bdc70140cf87461362066c6712a05030e31e911118e502e665f94ff17e102662d780d0810f076c2ef407787d20efc036850680e301c48f9406d84860562016c00b099e00b4a8488af232a079c02b806d07a6030c8f382310a0e04949b5807680db002c016919503ce07843bf8643115e133ca84812b095a1e4ca49924506ba124c145838b03aa07ca02bd19503ce07843bf864d115e04ac26780a7016601b4066827a805b133c0059213001612b401683e903d20efc747928906620b2c2838056805b002c3c98099010e3dbc08c85bb0172512c0058f6f02120c5481580b921e2189c311802d1391021e2a7831500160804043862308f5021e3378ff70d1a234c40d80cf010d04662678f4710ae062205cc0b90e4e475c3e0833f0a1500b63378ff70d1a23444698917103600b449880671c5e3db462a4087810e2cda067c66f1fee1a3446888d311ba245c40d8885005a24c467b84e100cd026634181eb277605940d78f730841019e17e8e04805b37646178f6d1b9900460b38b268017019c1fa800500220f442eb800d0016033c08c8b688023019c1fa8005002246bc04c86530c920b5c24a4011801a4d8400580670be619bc0b08a9d0b260b7c346862311a2464c008830516d600b45af4161a6c219bc0a38b690d1a0d0c468412f82c210f2082c21f0445019e1fa80050016001c006812f00ce0b74414810516d104be00683f5000a002c067866f16d22f240658bbb17162d5c40c84bb2326037c9d0869104ce302c5be83b70392043c1d94119975a04167a88bda81c731547a88c2e8177001c17881a116a9019632f95010491002e1fa8005099e002c3cb8065047e46bc003800d01760f3c1e89361020a04bc1cd85bb07ca038c628876706b1038e0b1852d20562ddc0718a96820b0fd4002800b00ca02ec3cb830300ca0fd4002800b01760f442f9866f001a4d841e78007047e46bc267814704da1a342dd800f26a63aa44688105235a245c7dd81870a5a0d3a05dc007017604ac494823f235e0cac14b40bb800e08fc8d78797023202ea0b1d26b0376003c02582710c9617e208cc12f025a04644db8f42823312a41959423230a046205dc007047e46bc3cb80ba823312a419584cf047e02ec096812f1d9d02ee19584cf04da0fb41a68cca80cb01941fa800502320f4c1db800b153a00340a380cf0cde4d3405d83e90705051e32f865d16a504661fa800500ca002c0958797099e486c96f92570e9247e436d8ee512e10196005921b0f2e0fd400284cf00ca0f6c212800d26c2495c2dd8671037e47e462881b9202649e4210849324910196005921b0f2e0fd4002811918a206e492b943123f2051c2128065066617620a3c39f02c504660068214819f00340038bd48017002c1fa8005019e0f440958147000e133c11f84ad0f26046424c81d104da27ac0c3852483e747e41da41d187ea0014006800b019e4d341e886711fee0cf205dc00d000e02ec20782b6819f00349b085bb019e17cc1fa800500160f3c11f91af066e))) (q (ReplayFast.packedGroup 6 0x62600c8b11017353fc68a4091815a08d432d809d012202047a088191036245c46985fb062a02e43e18673097a2104346908f0f3e4a5c2e0858d10bd02e60408f411036234c0ce865b09ba16e48068a0e812302b432d809d012207a405c867303123d040ce8819103643fc48b88d308ca2104346879f29ca0f620c4c4bd0ce6196c00c81f3032216bc9e78fff0f3e0f24a728cbc8173196c00c80b902fe206c43e88d309ba17ec18a8afd0a4e07f457540918cb6024433981891e82063640d88d30a9e1a320c4c4bd0cb600640f98f491a3d01ce25e87c3094208d446888d311ba245c40d888510820934a989059085601ca048c65b003202e440d887d11a605fc248809082ff006458c94ff1a4102e67a08b19125e3482056c0b9015a02740b4cabb03b230fa05cc0ad01ce020424e865b013a19c405c94050b29039e25c84bd183d02e65628ab306022ad2056c09d209a0c5432d904d0ce202740ea868b11ba2214468891702d254340f480ad18062aec61f85af0bb61e7ca728453017230dc084839b078a0632056cc0d0032027407381e90ce21a2c46e88850a4e02b425e917f0d4a1e7ca728ab0815b149ca86812d03d22fec056822e81cf039c5ff41698cb600640ca816501ce124455c85571869039e55b8c2903a20c7a04ec0e7013a038e26681be813b038c0738169046a02040cc809d1c1a06246b6409daa1212d40f5950b010202740d5845902fd06aea84848d03d6542c32f90ff031e534c0b38228813b08d46c48d4d1bd20ee421d8a0f013a3be20ccc081046a06647068d6d036634c20ccc235033238fc6f18d4902be360a0ccce4502de05fe69383011ac105be4988821092105a60718c5281cf038c00c84cf209a015c8ca812b115e07240f381e101ce197c338801902d205fc6f18e291a92381c1bc816e82ff197c11f81991c1a05fc6fe41998cbe00640cc81ab0d1a16941008170835723444698917103624c4a0a8d2701d637620cccd4d1bd238bc25b816f88b2276a0b4cd9b1b7a36e46d884c30f5216a491e40e7984631546178c4f07be49c422c8c3881c705a407180811e82206c43e8819122e039c0d581eb2a1654540408491068a19cca5f879f0f0208bc0b3c0a7055d039e0408f411036234c2fd887d094a196c338868b0c5a06ac19c84d701ce11940f48199045e02d467540e78922358c2ae8d2881c705a407181671876306462d83011811038e0b480190bf6234446988dd122e206c44280e70bfa038c0db856d0aba307a0b4c1f9209a19c4457812b00ae196c00c816903ea05bc01986351e8100ce00c80331a3905be2fd816f11a612f425b81cc83eb196c0fa816f1c6a36cc6ed819d130105be250865b0c4617ec3ee88d3076e206ca0b816e83f3413445781f883b3300c6778c1282ff08d400c8da31a6203ac10386271bee02d40bf8d6d08fa0764087950d1b9905fe25288af1b9a24c448d881b02fd081e33785a90aaa1a1c6b688d1115e245c9f042058772076e22c82ba82d305a470c87c30ce6081c0ed950d2a2a043c6ff847d1add076e00c8205046a076c1078d330542341a107c51d0ce608d4a3c88191046245c3e8908f0f3e19cc3e1954b10b6170494b41db9b9634bc0ed8d6a840f00641028235209a37fc69980eb28f216a42b58819103e206c42f88a311a623142ea8686840b02048268da482d338640b48019040a1f0c311866f040e15442aa42079ad6122c6834169803208143e1866f232a22bc0e481691b96122c69142058cde020445782a31b2d0806533823083ff30141508c0883f3097463041f380322c5a0edc65520650756311831483a316bc55b4167aa2a059a0dfd50d03d206641178911014e0fbc1574189831240ca0d9ce0703b237320d5c671046a02040d5950d2a2a07a4266810f1ae638643e184c70ea61f4c48d891d123e1fac4298d3506524b641ca83dd1c22382c159828d08ad06ae3388081046a35cc0d99509096a38643a981ab0fa506ce70c8d73046a05140d5c91b1a6a19546e841899a6219546e64145852a0512073d50d021e30f463084bd02c6247c4298c1d01ce1d4c13e4167987a0204a3f8c6102c6248c4428167030f039c60e4167893a137c26a41639ed630720acc9311c21038e0ca8c08805b234448b893110510066071865b0cbe00641fa802d010201f4005815917d206ac515894f0586036c14381d5193105665ef82c318e9038e1fa802d023e056400580e3003217f4040807d056a061c7c3921b050e1ce40ff8c9e82b30fd40718019005a047c337808100fa1a2c46e88850aba327a071c01907ea00b40408c7680f31a3c57a4019801653b41fa802d023e002c0b180190cbe196c03c80e30eb23fda03ccc07181e1d647a88c0080330fd4016811f00fa002c00c862302b201e43ac8c5280f305641fa802d023e01f403c80190c46058c071c3f5005a01f4262811f0cde002c0718201037e07241329193105621ec490855d02cb0a5461f415987ea00b408f807d00f20064311800b02b21d6443a818f28aa206c43e855d1c15056603c84a707ea00b408f807d0032188c1948163098a08dc005866f02b208044bd81bf07ba072413288272326200443d87c30aba38620acc2f90312373203ccc0d07ea00b408f81b30c46002c03c87591a9501e669a81b302c60fd4005802d023e) (q (ReplayFast.packedGroup 6 0x206c442805722ae038c2488465016234ac12a8cc481c70064075405781c6015a092c02901ce049463b41958cbe19745f2419388ca063c11680b1016633120bfd193122e05a610e922882c700bc0bc4161894212440b0887a8163128432f84bb0cea08dc00c80b10b420d5c34581c911a2234c40d824b049a063c1fc83ff067608b443780b327363cc2043c459010d057e00c815f0c0a36d20afc4a10cbe12ec00c88d111a623748c9881b110a1a4412590590392063c173814d8bce347a0a4c2e91839024e25d88d111ba464c44286910922149c82c81c9012504363028ca881db0ad463f40eb8242347a073c02917d102a601480a881c712ec33a849d25261a2c1ab817d11ba072422c8465110a024a06bc143034902a600c8c86812712ec0c3804504aa1b52022c1bb17d900ce0e282410bd900b66058d9c804f4dfc265803d004d00a6016804500660c542e480190cce1e4442885bb0a9e17c40d881a30a3e00a484c808107ae06148ae8401228d02361ef845924e101ce0a4868c808b00b4a6380330a9e16ec084866f008a01cca7e839d205501ce022865f0066153c2dd866f00e643c4046868d03d2234c840881b0c0e15140084045805a00cc2a785bb158602a461e80930cce035c36a81e920f2192c117804500b1035e0b7805681530424607810d1899024e0408169030a127407384d910f6245c0b18c60811b2c8ca7f8d2a80e719bc039808d0b5e197ca7e868d11ba22142488d34811b01cc1a3816f165501ce32f801902fe130c3d4814d2479016614981a30455015e00c8c26806700cc02b805f1a55015e019805700be374402f80591ace4b0c6ef4059805a017c3bf91950256192c321864d03ce1e442fa85f1031e016427791890662207c06c88a30a9a377a02fc8af01c5015e02b80e30da9015e45786d4806700b402f809300ae00cc04b8d32806701cc339803308b206ac6a74073805a0ae4604868503fe035a02bc05f012619cc01984c3005a023411a805700e602a432a891b0fa21e7c5408e108153025c6b740738d0a384202bc65f046a130c33984590356057ca3489db00e6036c6bd868d0256015c0e7408d80be00b415c808d012e30ea046c05f012619cc019802d08b202a404680d681530ae405440d78572025c60c40a98d0a3162019c02d057200640408685184a00cc6d9409380be00b404980971aa1024e016805f015203b400c805f01d6024a054c2b918b6025e0c980d6812702043428dc280bf00b415c866f01260dec04080971262246c48f89230fda221405481950cbe1244697805f0ea616a40ccc66f048d06560b78c02815300b415c8093097e0dec04083df012e24c448d87c325b208d425182051879025e049837b010219bc04b8d47015234da04bc02d0126025c076c37b0102386411a84591dfa10ea04bc2b918c1024e0768931124622140ca84911ae606541ef8931123a219c48d881b0f52130c016866f099e1dfc8ca812b012e015c32681c903ce230c221844508b60acc1188093031e0cc406c83ab01b60f4c6718bf10cba129412741959262248443c891b103619bc00c8081012e06541778d18832b309c090c9fd1b6903b633780ed01d604840718d68824322bc6f940eb805a109c0908d811a261974a638d75183e51fc22c80eb28d104860908d370396351a090c09718c2048470c887d0921048640d89fd1c7503b600c80811b6e348404b865d185236a407580ed05dd040622d87d481af172410840918c4e0b8a01fc49d03b500b601f80d7005a14bc722403f8122035c040802d007e2cfc5848f6b1246221448d884b0ea6131c3e18af92392036c594875d030a0f5c11382391ec60fdc96c40d7807e0654048402d8242024401f80d72a160c54a6b818f239200b408085af0b86188c339865b0d0e234c45685e50eee27ac97885bb030a4562090c091007e035ca8583152a1a00b408086230ce6196c1968531126214f4847402d820200fc048904d062a188c339865b00d2153c01686868203386401f809102020c5406b950a820300fc04881950c4619bc32d808129ae472406b818f01b65434a3f81010241065600c8189899e08fca6b9523239201a425981070662104a090cafd161e02b45924101803206d4a1e87dc813b35bc0808d5e807f027401f8e0a80bf34dc0fd8d2e807f0274048805f007e384202fc65b013a024402f86710c4604840c48dd303f6372a0c4c6230cb619c470c8931124221e42a8868682430274048805f012e357c04e8091012e04066ba81f71ad50276048805f012e020401f849d28fe02740808d4d1a1a352469f8d271ed61ea423e83df08b2076c48e83810881040604b81211b0d0276048803f013a353c32d805f012e188c0c4867100be065404b808129ae47240c780db0201065669681fb1a4904066a285a90d0e234c430889f020204c20c4cd131a1607dc682409d812202740908097007e363204ec09d0243025c040805f29ae47240c780db105202b619483b9093a11641528239026221f43bb884b06aa27aa04ec05f012e027202fc09720f20a0c266864300be244424383ef087d02764148d9503ee35fa04bc77f232a04ac321864d03ce078404b813b0242009a048c0ad01220274a7f8d4a813b024404e8b3c815b314c048c09d0cb602b404881891e82206c46984dd1655) (ReplayFast.packedGroup 6 0x16c40e384f121d1016e0089495187a03945f4805b002231840a4849d1896181446885471d921b52072cc4b18c200440aa82ff1839016e0728c271896016c00883d100d6318436a8f5118b2106c36a8f5118b2002430540e5802200a45f440e387be040206bc4cb29b9034e12982728097005402540d1a6c22f62067c59317b1030e0068146818309040604031847e00c205cc7ad069500161fa800481530fd408f40a583160a0203ec3f500f90036104800c812b12e4359407f8942429a039c24109f1012e00e813a8053055404040258b6653ea00fc3f317710046008801f1a69004600c8029003e012c0398011193e45cc259866b0cba2cac2d9868d11a2234c430807f0e721f346d38e19004a1ddc25183df05e64864204407f8052007c008807322e6012c32e9317165616cc1d64025a326007c0148b2b1ba23864012807e80e7004402594d72a46472407a8133013611dc0148011003e01cca6b91c90266531c33a809b0022197400f80e90aa21a344688917012a056409240958342384a039d4d7239204cc04d94c71932326c2fd88d1122e03a4644404b9c06007e05c80a9014a025433a804b00e623744428491003d01ce32e868d0b662bea00fc8dd110a234448b80a9093a029404a804b00e6007c57e40b980963512054c0190096347a052c01129ae4724099809b29b602942d48011012a029432e91c929ae04cc04d86750d1a23448c9850f0d21029600891c9298e006404a84bb0cea012c0a08d191a7e350432d8623010e05f469284650236330204ac0c30097025405280b9003200440258153162e054c081855d0a4e12445868ae909a220a204ac0a50172012c01480d30152025424f80d10206033a068c7b529ca16f406840a9814a00a463180a90e82119463540d38022012c01480a5017200640f884b30cd608f44df94d72392034c01a8499096a034608181ae80af19cc02b40b9809600441a48011009602e415584472a0e2ce205cc011009600a405280b9069213aa05ccad5061e32aa052c0110556012a04ac3c715b1016e32e81628097012c0149261197212f4352888310f203bc654404b814a0c5402d8095002206b42598791038228ac2fb873901b61b6402584370e92041c93c872f0e662d147a88b0d1646132ca8d828f076902560148ad880b7029418a802928ce127c04a93fd0022016c5a280b71679016e9fe824500b502569fe802900322b6c5668ad7097a05bc3118acf0fba511c8bf83b71596025463140a5814a531c00840b78f8608dc8bb85fa814b0294008801929ae472409980b707c6370472481df093e23742a388851052149c08d8cfa816f026c12280b70cba02e47a880e9105102e624f82451c8a188c94981190786046c68040b7888e016e02d85fb1c59016e46888dd110a157471d8d7f02fe016a052c029196200a42759467197206e425e849f11a2237448b8885211e2104498855d09b21d2c3cf8c9118fe0edc06b4025899200da00fc4bb0032009446888dd0a8e221457884d9076e007c7a78aec80e712ec26c83b707920eec6628d5500e634aa03cd19310f6124202bc4bd02f9011639380a4802301e432f80450022043c071855109c6132402b40b18cba11b203ccc3d008b00440878045016e02c433a84bb0852099c413881b00f227f459c4079808a02c433a8011021e12ec133919310f6455c413881b2312063c4688429016e0064577849108ca2bc456e8edb017201e2061c02918ed02e61018314816f0114008810f016202dc33a84bb04ce209c8c9887b0186197c05c93c48187206c4fe855d1afd02de33a810f0976099c8c9887b104e197c9e280b7017316a46a240b7903600644ad812109220532058c045005202c463b40958f3e08ea022c0e70cea004408784bb04ce20ac490919310f60064613849d0922553c2328045097613640c383b70daa3184039d4d10e96056a033c5b300e500b648d882711a605a43454011805200b403385430ce202dc32f868d11a6206c008917b012a290469740b782122aec6018be3186e03947b84067805a019c01480b70cea197c2a7868d11a2234c8c9881b027e1a4205bc65f017219c499b94fb1591019e07380b700ce2aca05cc0c302ad02de2d785bb1d69025600c80b880cf4984561405780ce18dc702402fa78a545c1c2942a805b00bc33a802d00ae197c0688d34812707b41164057805a30f2017c029193e00b6071802d00ae197c0498d11005e3512049c0e3005a015c17c80951afd015e60e82f9181900b60718057012600b46a280b71a9e355400c8d1f02c234ac0f88255198a11940819156816f006468f84a1097619d431382511a7a34ac05a80b7198a11942ef90a703920edc167822c805b00b40af8193024a03ac07685210a9103ae25d8e3301d639220c9c4bb08b205844ed8e3a805b0064313802d04a203b6076814d824a12ec05b82d1076e0f0c679844f1a0104966ef8637065d03b625d8e1b1c4e3754075d3a1076e113a016c4bb1b6a36bc4fe93a1103205348c980b70059024e0718019181a309c62580930c09038e0148c7717d202c665489fd1036234c0864057816203b407584bb0cea015c34583570b42234c0e4881b2312064c07140ed805203b40738c770b7a4e8465440b1816203ae32f85828163049425d86750d160d5c46988dd0392)))) (q (q (ReplayFast.packedGroup 6 0x4d340e482a9173e0edc02d8071051242640b591c880e32de45bf8b73007e2dc2002c009001a00a40048005000e003496991c929ae548ca4a80db031e026c5ea800d011a09ac9a68671019e01c404886870e72234c4f588610eee04c45d6409b8966133423a833513d61ee40e14091801a19c4067807104bd02365c88bb3174a02b45c24071800e00343568623025e12745c98b87040a2e9a02ac055259601c43508749038100ce004800d000e023410d8bd5001200340618671269a2d5c0198bc8811b0024131407f80124e8c1358061000e00348e494d701b6063c03f8b95171202b45d4407f80124e8c1358061001a2f6c5cb84ab007e2eb202dcb8d17122e0c0468b8080a70cac05583e080671d4c2aa811f1ed500a6002808116b9002604880290cea016c32f80330aa21a34469881b00fe004402983d1048a00242b685d71ba20bb474b4009805219d402d865f0066154434688d31036234448b807f0022014c1e88ec91c1637447a08159001202846d34091805219d402d865f0066154434688d3113e206c03f801100a60f4412280911bf638340758e050ada3cfc0724091805219d402d865f0066154434688d1122e464c008805307a2132491e90b524523b243cf91ed0392374430f815880ff00a433a805b0cbe00cc2a8868d11a6227c40d8011096207043c8873900fe3814a5384ef1d0617dc1708da880ff004425881c100a600a433a805b0cbe1a344688917232601fc19583d10066132491e80f51d9248a43cf848d1ba207243c381590c3e144c1fe407f805219d402d865f0066167434688d31036004402983d126060cac32f8109031e522c6d3406b9c16188c708405f9ea2372a029c0331c3200cc014805b0cbe132408140338022014c1e88033005219d402d865f00d602d403f868d0b4a017c04e407f91a2234c8c9881b0d2246240e4818f02d901ae029802900220cac1e8867500b6197c25885b712b64f14346810f11a602ac40d94152312036c0c783cb06de05cc059809b014e3e8c4c1949e80a700cc01484bb00b6014c048895b016a169425d805b002201fc168805f058e11941de817880bf04a415f91d70532142a029c05b0cea197c34688d111a6464c40d8691231207240c7816d00b6197c33a868d11a6206ca0a80db11ba22148ab918911a2464c8db83b7278a043c2db81730166014c821817880a7128411a819d08ca0fe467b80e9199900ce014805f0066169425d867500b6004425881c110a215e43a38745031e068c05a82d32312283c7ae8819076e014c8c990a0806719d402d865f00661a3202fc0290cea016c32f801100661a342d2895b016a01ac1e8805f013b016c4ad80b5097600441e8807f058e041c22f85a91bbe175c6da406b80b6197c33a868d097601ac048c3b705a101ae4ad80b50b4a12ec02d82d100be0b1c1de810702f1017e3938323263e159a019c011096207043c8805b11a2234c8c9881b0d2246240e4818f0bee08b40b681d2805301ac64f803300d6024402f80b5002200a41e883d523a235cc70c8ce71c2237443a980e2812300441e880912a16043c04bcd731c3211f470140918022025c1e8805b0cbe017c04e80911c31025e00885b700520fd402f8097047e12c43c88121038203b41ad836924fa05c424c8123024e09a4172406b802200cc1e8805b01fa01ac080805f002200a402d84a107a20edca3f8a0f09b2067443d89171b0e3dac7224101876e04343388100821b017c2d54101812e02d402d865f00223ffc50785a5031e08a40f381e12a22014c28082af02e101ae008802900b60f441db865f0b6e256c0358101097219c47ff406b80220f4404b811a80a3004425881c10f22128411a88d111a6237440d88852312135c0c783ff07f2100c084832706be3cec4374033802200cc0aa8c9f00660144008805b094205540868cad11a6237440d88851e8201ac1d18c9109ae117c63580a1190d014608c80110962070439c866703021e4405a805b02aa0cac32f810d11a6237440d889f110a50548c480db031e0dbc2fb85f500a213bc2e685cb0c362a440558173091a32442d2893b0922529c642411980b6046400884b100b6197c4ad81550ce21a34469881b282a036c1e58739195a328c0728ca88233256c008832b0cbe0424338818f2675042625887910a1217da080cd770ce20a446c340919bf20244708403380b6004401983f500520402019c05b0066040664f80fd8cbe31fc3108cb9021250aa019c033016a474407e805f1c0638642a8805b0cbe19c46b981250d0e040408c87531236247c3f681991c21049646889170249027604e8d6c823f246c48f87ed033103f605a80fd00b6234c40d9189031e4492019c05b048a0044019811e824b051470c4121814e0704333879125b617c42fb864b0b9a098413c411f8b6e256c08d40338422542c01985d102cd046e3ae90f5132626bc31390f0820314746ba84bf1ba500ce10895092a161a0c04b81010c8a19442e88485091e049c019805326090466338908f0fa2552c7b587a91abd03f6338805b0cbe004434685a502ea05dc09180fd02f504262d48ca8820f12ec232807e80d705540358c868207154409c87531ae504060f5822881eb19cc32f91fa81db199c2ba85f481d738141cc8e0c81d3131c3e1905081cf12741de94bc81cb) (q (ReplayFast.packedGroup 6 0x6c339868b11a2234c46e891710362214014849d097a45fc02b94470f3e11943a5803c808b1194006802d0026050c001847916ee052c54b403d808a24c405384bd093a13641db800d0026050c001809b152d000e06b82cb0996004401e84b10656000c91183fd06ea01241b84045801a00b401785f3017500a600d802d1fee19cc34588d31036025c030401b805a3fdc0068055005e19bc34588dd110a0194248801b005a30d404e8de8803700b40068055005e02b47fb866f0d16234c40d806501aa16ec022807f00362904014401b801a00b402a802f0cde315462685c3003501fe0168c45013a388a022c02f0022004c8b38465008a0f3c3938306808b00b45fd809d19ed00b6006802d027a01fc18a80910102011400580d10126028c32e8b9b02de2e92051c4bd247a1ea45d64093808a00b409e80d1010202440058093011a2e7c05980388127024c022802d027a034404880810026030417a80a3016719745e440a38ce6002c34688dd110a2e7c04dc4bd00662df2049c045005a04f4068807f062a020404884bd0016004c04d808d173e127401c84d90cba024c5b1409ba392132c060835925a60b243c889671cea2da2048c045177502161198085176502065ed8045805a011404080a30136024425e8013002200ac02580b30cba13ac4748c848167004c008802b005e48f43d483a91905028e04d8013002200ac11e91af190d026e048802f00260044015813d02de01dc0488013002200ac0258569097a004c09c80390e960f2495f8c6a8133325c6448085810a03ba048c013002200ac64f4081808a004c008802b197101160168091005e02047a880450cba377a048c02d01220114040801100264b0414284c90cba00bc09e94ed0a9e024c0198db4812721ec441817f27550246016836d008902060c18045904a0112033c01328564f1401c874b021e265a022d5070089014e7028dd30b660372022c237005e02642d7811309ba11fc49988d1008a15ac7024045914a19bc42f860903b900b60028aab002200b41d48b16805b0fd40098011095e00bc3358181168a2cac0b7802d0f2206b402989b7038217dc07c92950e8a0ac41b492db0b9a172c0218511013e096c02282cd01264274570402d8022004c0158ad900264ff40178b4502de1274337802d1036153c3468e8911a20edc7a780a6801f12740074013801a004c0178067172d00be00880090be5004e0028081005e019c0098b0c8103019c04080a3172d0206017800500ce3194337854f0d1a23442dd87c31e0e361c1858d7e805f019c6ca401380ce0d8c09e867300ce00bc04080130d1a234c40d809b012102a60f48452812f30f40a58e0280cf00143ae80670b76153c33f4067801a019a04ad4ff17190096002802480cf02540178081000a02a402a80110be619bc03380b1012e16cc71d40b1800a2d12056cb3f158a027604e8f4080cf00bc0408095015a0156054800500fe2d645e58aad00aa019a056c005005e020400885f30cde00960128b2c8153197c32e8c4c804b001461f93eb1c0a197c01283a480cb19bc0028c3f1c1a4fac0ce862300c9025604a80a317b5025e25c80f0812b00bc040800500fe0c543378095000a2cb42998096812b127425c8257000a2d141e080950fb900be002802e80fb2f945f085b302b900b633a802c805f00bc16a8ad9005f00bc03e80a9015a002c0588f2b232623442fd8e3b1ea200642548ddf291a38b2056c02f01522d147a88b2307d2002c4a3807d098a00642548b390cba24ec59e85fb0c46170c469915121be3af41ab88ad0f421e943a7811d022e075c1c485e10bc61ddc0c78150812b391430a80110c4617ca017c02f012a36546bf865d1049025603f8f2b2326234408880b1001a02546748e3317921e7c3d485fb0b6a00446ef8e2d1c361e4433393770b1d02560588e3a805f2c345958b3901560044258807f168219d432e8b451ea22c5c24e80b7005e025459e944b02fe07043c8887b0e8a039c591874700ba285c57440ab801a2aaa053c6d5164637447b68dde80ef1b546488b2308523742036c4a900da01dc1f49379077e13b2051d1ef002102861e38c76813b206c8f5409b983a3db46bf409198261294581408d95560f1c5c5407f800e0004008407180222e0ca818b5080c3156c59440558cde19cc5eb40538cd24dd2025c5b3195100ce24e84650792134a014ce2f1c3a19c42d682908037196c2d884f10d12234c45685e30bc2101484c941b21b5003e2338056800b00340048bbb0012002c0068b9f001200345e48009000e00345ea80050012127433a800d010e4d3432e80050012003c24e84bb0cea0034271868d2a2e043c46888dd076e464c44286912a9e07242328bad250a2df2007c009000a00345e4801b04c50016004800d16d200cc00280090016001c006812b0efe190c326804b157a4654267823d0966535c069810b006a003c02a400580120034014803300fe0012019c009001a2da4004800b001a00cc5cf8009001a2eec0048007001a2f54004805301f604ac0068bc90cde00240068bdb1716032c25e816f1032037c5d68917082a2df2029ca5f07a2133c095832b07561c143a5823f0012030c003800d096202ac0298275269a47e4321942b03821f343bb80a280b705bc5a7400f87a60f440309195001e) (ReplayFast.packedGroup 6 0x3772009c00119f900460008e1700020c6c700400d800232d2005c001168500260008d90800f000472040058002392a001ce150003001400384bd0002002c017800d0cbe1284008800312621ea448d8923247a206c4429415029e1362001c0050022000400c800b0012000c07f8ddf0832029a008c007001a128432f8005097a000400c800b00260cac004802f002224c448d892310362214a0a953109b2036c22f83b7236a2ba2008c00100160064004800301fe2c8a006c007000a0004005802f002200344988921124621e444285fb01de13840008019001600b462380f717e50046000800b0012006a003c00700c2197c00280010032002c004800301fe00bc33780bf00a21a32003c0010016002459540059c3200f432f8001001600bc3378009016238ec24d82208007000c008800100160024003865f000a00bc0128029009601dc3d493ce80530004005800915b100960028001001600bc004809915a10046000800b0012001c002802f1ea201da001c0050002002c01780090032004c016801117c62abc00184bd032a01f2008c001001600140178f51001b1b54003c001001600640018012800b32e401e865f0002002c01780090032004c001800500a62cb2002c0010016002402b4003818201b2000c0050002023c0018007005e19bc32f800104de1a34469881b000215f46d3400780022c5a001c001005a309a000c005000200340128003000e01fc003862902de2eb2003c02f02de0194003814b1bbd001e0b78b22800300940068003000e197c00083110c522e8c55084c30f5214aa000c003001a009400384a50cbe19cc0098011005e000403586670f2200a401880a50bea063c0c6824a805300a40a5805f013100a658d8f5115a1001e0168abb00522d443148006805300b40178165124221e40778c36804b0014012865f001a00a402484bd0f7600e425e865f0ce602342a78ffe80730034012802900920154333865f097a1eec2528673096206040e080d10e8a50ac346803900ba1d2c46e83b7110a0114ab640558cbe12f43dd800300aa01640ce808d141d01665538191170d015610b85f2809300a400183110c522eea014c0250cbe004c265800d0006004401784b10656189c01480490cce07043c881810e8a01749bb81e307fa512c16580670152328a024c003005e188c59e814b1c5900a6008802f0c4e12c4014866703821e440c0874500ba4ddc0f18df880530a6c0174025800a0092003c00718750096012802f00fd0096001802d0c522d5c00186270c4600b40088c530962199c3c881c103021d1402e937703c6310a006c005001a00f432f8025092e206c43e88d309ba00a2012c00d007a197c012802f0be62ef4556851500b10096006803d0cbe00940248bbd155a145402a80599d722e32024c0030c4619bc006803d094a197c0098011197200c40528e450cce1e442fa818f04960354a7d40258cde0092006c00d00b201240178bd72a2a2daa024c0590006012433786230c4e016c55680550129016e00180490cbe32e406a868d11a6206c0f4865f2916063c11683a501b6004c00880c1065612945a287611c5e38743c880af013e518c03180d880b3000c0248675004b009402bc429168900960168024809300b4024800d16b101260168011005e12c4311862718aa31143c881c10e8e1d1402e937703c5000e002800280532cb42488b24803700b4561400f83d20e4c02c4003800600a4339801b005a0124007865f0d16234446988dd122e206c442849700ae540c0a5805b00e212445c0405b8be624c45d240579542124454f400f8052006c0018049001e015c36a805b00ff001c18a405b924e19cc0168b4f02de01c2007c02d291e2a4c0078aba80af17cc02b802d001a016c0424057805a00345494049805e012402b88fd0296234448b89311bbd015e024802f005a13fc31c805191a2234c48b881b1262029a024c011096200bc3398667005a523c34588d111a6237448b881b110a24c455c8b1b094a522c25e917f09b2063c3cf879103820edc2fa87c10e8a01442e585108007000c014800d009202ac0a58bc8809300b400680c300ae2d42001c0290036000c00980110cbe00bc47e88d31036522c0c788d1065612c426586670092052c3c887cd0bee06043a285f500ba172c3e083fd03c61bfc38f8a01242202a494d80c718d1012600880130cbe00bc47e88d31036522c0c788d1065612c426586670f2207040c085f70e8a17d402e85cb0f820ff40f186ff0e3e2804a2585bf242202a494d80c9158d000e0018011096200a400d8667005a018425e87910382060427f87450c72017446e93770f8222141fe80330e3e2fe2001c0290ce600b4009948f1576127425e917f288e1f743cf874b076e000a014c03d009201fc32f8055005214540408eb9171a162c69640818cbe2ab42c58b2480ff00bc33788fd11a6237440d8885005a00942488de11eda2c92024c03d00fe197c02a802901020c54a8a809108520122048caad041a2b6a040c66f082e2ab4a818b8c80ab00b42f9841700a901fe01e802f11fa234c40d8b45148238ea032c16f0da9015e25e849d0ce600b4009917f00ae511c3ee879f08ce11e43a583b7028501860168c3c80932dac63c84671d7100f60168c60805300b461f8b2d019a34da00dc02d1fee))) (q (ReplayFast.packedGroup 5 0xdf2000c37b0001003e021801b001e0034001849d0976008c0058011004a00a47bd802e8023008c005800f001a000c25d804300360c4c01b400f8046002c008800f002e00da007c005003a19f4021801b0046002c00184bd001e206440d891710fa1f4c01980270e964afc009400f803a010c00d801100523d040078006803b010c00d801100521294011800b000a002401f8002802f545400b40118046002c00280430036000c00884bd006e261c43d8917003a010c00280230006002c008801b093a00dc23384bd130e21ec48b887f010612cc26694d72a4654540c7867d062a4784a5f874b0f3e082c0e190cb06324c7c99c83b480870064020c0230015005e10480290032006c0cb801700860104023907d0426433a023c01907990106020801a8087005c04580430072012c0e480290032006c0cb84a50006119c8348341009e013402390c9212a409c07087fe8097005c01480190036065c104800308ce41a483e80c5009a084c3c8909a802f006400d80170083119c001401d9ed6002200bc043002600a400c801b032e08248348fd300824a440de801d002e0fbc49c8009027a04d408a80010eba4172021c0290032006c0cb813d04120b6423480890085012604586310209011625e8410808741a47e9877d1d0d00fe4a8857a80030004959403d8002403a01cc0011c8d00de0008bd8805f000471b402d800237ba015c0011c49008e00080228053000462e402580022d0c008c0030002009400883150052062434181eb030a42ec1eb92b3218500a60128001196e32d47ac802780021a946a9402580220c542868011062a00a401381e529ae472430f94f9033e0d640158024804f0e3425787b503e2009c29d80f904b100a600883150a1a004418a8471026e004418a838d095e0a9c1b0861f29f214ec26d802900de0e340088315054e11da015c1ef00ea187a014c1a9033e0b6a012c66b0302005c28b807b00de00a405e802509f500a6335832b030212bc11e91c523f213f400f87bf07420c8c07940258f0a1f247468042802353b400080111b8900860008d528023000c0028011005200940c4800100160084050803f191d0086000849d0cf20082012c001002200ac65a8003004a00a60008005000600440348029001632d400084bd006e21ec13b8d52805300040088069000a000c0058cb500024b0467e81130792119492940258002127433d8021810e37ba008c0010022006c010800a803700046e2401980020082008c0011b22002c00883c100320f5c00092b30eba430a00cc00129ae067c8e483c109720d6495980050cf200fc3e98923110a039c009919d0636) (q (ReplayFast.packedGroup 3 0x133c11f81c110a2172492b952b006a069c05c801e8027002c01b8011001e00b40098039124e0012009c003001600dc008800f005a0004004849d08ba0fd4002867d00624784022874b0f3e004c014866b002a27ac3c08770802b0cac26784b1064200c4341823f0e8a112c0398015025a02f48f8827e802712dc22e92d5005d0046021801a801b3d54006400b801e00b400280110072008c005893112462214007802d00060064248801a8023008c0008009000a002c008904d001a1a04001800f005a006474880790035004600580010012043c0898f4b0019000600080050046002c00c8003001e00b400d849d08b2) (ReplayFast.packedGroup 2 0x410022000c007802d096e002c01b898710f6464c006800b006e003c01680110006004c01083c708ba00ec01484b7130e21fc041887d10c20004004849d07be0fd40028927007219f4022879f002a001c0cd81310092101c3bb802b142e00f200ac4b30cd6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39718 : (runProg 6 (evenMask 217) (s39718,get4 s39718 0) p39718).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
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
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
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
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [60] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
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
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  intro h16 h39 h56 h80 h92 h102 h103 h108 h120 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u64 := (R u128 Z3264 128)
  have u127 := (R u128 (R u126 (R u124 Z3291 124) 126) 128)
  have u112 := (R u128 (R u126 (R u124 Z3302 124) 126) 128)
  have u96 := (R u128 (R u126 (R u124 Z3303 124) 126) 128)
  have good : Claims4 f s39718 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3366,Z6821,(R u1 Z3 1)⟩,⟨Z559,(R Z4386 u102 102),Z559,Z559⟩,⟨Z1322,Z5090,Z1322,Z1322⟩,⟨Z2194,(R (R (R Z5720 u96 96) u102 102) u112 112),Z2194,Z2194⟩⟩,⟨⟨Z146,Z3617,(R (R Z7299 u16 16) u80 80),Z146⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4694 u56 56) u112 112) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1477 29),(R Z5234 u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2398 45),Z6022,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z290,Z3847,(R (R (R Z7472 u16 16) u80 80) u108 108),Z290⟩,⟨Z1009,Z4814,Z1009,Z1009⟩,⟨Z1753,(R (R (R Z5414 u56 56) u120 120) u127 127),Z1753,Z1753⟩,⟨(R u113 Z2612 113),(R (R Z6310 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4144,(R Z7824 u108 108),(R u65 Z434 65)⟩,⟨Z1154,Z4954,Z1154,Z1154⟩,⟨Z1945,(R (R Z5558 u102 102) u127 127),Z1945,Z1945⟩,⟨(R Z2971 u62 62),Z6546,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3456,(R (R Z6932 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R Z588 u16 16),(R Z4450 u112 112),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1357 u92 92),(R Z5118 u102 102),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R Z2240 u108 108),(R (R Z5770 u56 56) u120 120),(R Z2240 u108 108),(R Z2240 u108 108)⟩⟩,⟨⟨Z175,Z3674,(R (R Z7408 u16 16) u80 80),Z175⟩,⟨Z926,(R Z4740 u96 96),Z926,Z926⟩,⟨(R u29 Z1503 29),(R (R Z5267 u96 96) u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2507 113),Z6090,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z321,Z3885,(R Z7516 u92 92),Z321⟩,⟨(R Z1039 u92 92),Z4842,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1818,(R Z5442 u127 127),Z1818,Z1818⟩,⟨(R u124 Z2668 124),(R (R Z6342 u16 16) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z488,(R Z4211 u96 96),Z488,Z488⟩,⟨Z1183,(R Z4990 u127 127),Z1183,Z1183⟩,⟨(R u39 Z1999 39),(R (R Z5599 u96 96) u102 102),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z3011,Z6618,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3503,(R Z7017 u108 108),(R u65 Z63 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z4534 u96 96) u112 112),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1382,(R Z5148 u102 102),Z1382,Z1382⟩,⟨(R u45 Z2312 45),(R (R (R Z5843 u56 56) u112 112) u120 120),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z191,Z3730,(R (R Z7428 u16 16) u80 80),Z191⟩,⟨Z969,Z4761,Z969,Z969⟩,⟨(R u29 Z1565 29),(R Z5318 u102 102),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2526 49),Z6158,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z356,Z4023,(R Z7615 u108 108),Z356⟩,⟨Z1106,(R (R Z4890 u56 56) u120 120),Z1106,Z1106⟩,⟨Z1834,(R Z5475 u102 102),Z1834,Z1834⟩,⟨(R (R Z2758 u56 56) u62 62),(R Z6406 u92 92),(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩,⟨⟨Z508,Z4266,Z508,Z508⟩,⟨Z1209,Z5015,Z1209,Z1209⟩,⟨Z2083,(R (R Z5639 u56 56) u120 120),Z2083,Z2083⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),(R (R Z6733 u16 16) u80 80),(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3564,(R (R Z7173 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z742,(R (R Z4618 u102 102) u127 127),Z742,Z742⟩,⟨Z1419,(R (R (R Z5189 u56 56) u120 120) u127 127),Z1419,Z1419⟩,⟨(R u45 Z2334 45),Z5958,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z261,Z3767,(R (R Z7449 u16 16) u80 80),Z261⟩,⟨Z993,Z4787,Z993,Z993⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5362 u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2558 113),Z6246,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z385,(R Z4080 u96 96),(R Z7670 u108 108),Z385⟩,⟨Z1131,(R Z4926 u96 96),Z1131,Z1131⟩,⟨(R Z1866 u108 108),Z5525,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2893,Z6474,Z2893,Z2893⟩⟩,⟨⟨Z539,Z4324,Z539,Z539⟩,⟨(R u29 Z1260 29),Z5061,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2157,(R (R Z5679 u102 102) u127 127),Z2157,Z2157⟩,⟨Z3323,Z6793,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3378,(R Z6831 u92 92),(R u1 Z18 1)⟩,⟨Z565,(R (R Z4406 u56 56) u120 120),Z565,Z565⟩,⟨Z1329,Z5096,Z1329,Z1329⟩,⟨Z2204,(R (R Z5733 u96 96) u112 112),Z2204,Z2204⟩⟩,⟨⟨Z158,Z3632,Z7320,Z158⟩,⟨Z894,(R (R Z4707 u112 112) u127 127),Z894,Z894⟩,⟨(R u93 Z1486 93),(R Z5247 u96 96),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2457 u16 16),(R (R Z6042 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R Z297 u102 102),Z3854,(R (R Z7481 u16 16) u80 80),(R Z297 u102 102)⟩,⟨Z1018,Z4819,Z1018,Z1018⟩,⟨Z1762,Z5421,Z1762,Z1762⟩,⟨(R u113 Z2616 113),(R (R Z6318 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4164,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1161,Z4960,Z1161,Z1161⟩,⟨Z1950,(R Z5571 u127 127),Z1950,Z1950⟩,⟨(R u124 Z2976 124),Z6562,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨Z35,Z3464,(R (R Z6937 u16 16) u80 80),Z35⟩,⟨(R (R Z613 u80 80) u108 108),(R Z4466 u127 127),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1362,(R Z5126 u127 127),Z1362,Z1362⟩,⟨Z2249,(R Z5796 u102 102),Z2249,Z2249⟩⟩,⟨⟨Z179,Z3684,(R (R Z7413 u16 16) u80 80),Z179⟩,⟨Z930,Z4745,Z930,Z930⟩,⟨(R u93 Z1531 93),(R (R (R Z5281 u56 56) u102 102) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2511 113),(R (R Z6110 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z332,Z3976,(R Z7548 u108 108),Z332⟩,⟨(R u29 Z1044 29),(R Z4852 u96 96),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1822,Z5448,Z1822,Z1822⟩,⟨(R Z2677 u120 120),(R Z6358 u92 92),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z496,(R Z4235 u112 112),Z496,Z496⟩,⟨Z1193,Z4996,Z1193,Z1193⟩,⟨(R u39 Z2032 39),(R (R Z5607 u96 96) u127 127),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z3018,(R Z6646 u108 108),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3527,(R (R Z7073 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R Z693 u16 16),(R (R (R Z4540 u56 56) u96 96) u120 120),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1403,(R (R Z5160 u102 102) u112 112),Z1403,Z1403⟩,⟨(R u109 Z2317 109),(R (R (R Z5859 u56 56) u120 120) u127 127),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3738,(R (R (R Z7434 u16 16) u80 80) u92 92),(R u1 Z195 1)⟩,⟨Z979,Z4769,Z979,Z979⟩,⟨(R u29 Z1569 29),Z5330,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2530 49),Z6182,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z363,(R (R Z4034 u56 56) u120 120),(R (R Z7636 u92 92) u108 108),Z363⟩,⟨Z1112,Z4906,Z1112,Z1112⟩,⟨Z1838,Z5488,Z1838,Z1838⟩,⟨(R (R Z2783 u102 102) u120 120),(R Z6422 u108 108),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z512,(R Z4280 u102 102),Z512,Z512⟩,⟨Z1218,(R (R (R Z5025 u56 56) u102 102) u120 120),Z1218,Z1218⟩,⟨(R u109 Z2110 109),(R Z5653 u96 96),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u128 (R u126 Z3195 126) 128),Z6752,(R u128 (R u126 Z3195 126) 128),(R u128 (R u126 Z3195 126) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3581,(R (R (R Z7191 u16 16) u80 80) u92 92),(R u65 Z115 65)⟩,⟨Z767,(R Z4655 u112 112),Z767,Z767⟩,⟨Z1427,(R Z5199 u102 102),Z1427,Z1427⟩,⟨(R u109 Z2362 109),Z5974,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z265,Z3795,(R (R Z7455 u16 16) u80 80),Z265⟩,⟨Z997,(R (R Z4795 u56 56) u120 120),Z997,Z997⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5373 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2578 49),Z6262,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z392,(R (R Z4105 u56 56) u120 120),(R Z7706 u92 92),Z392⟩,⟨Z1137,(R (R Z4933 u56 56) u120 120),Z1137,Z1137⟩,⟨(R Z1870 u108 108),(R Z5531 u127 127),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u49 Z2907 49),Z6486,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z544,(R Z4333 u102 102),Z544,Z544⟩,⟨(R u93 Z1281 93),(R (R Z5069 u56 56) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2171,(R Z5692 u127 127),Z2171,Z2171⟩,⟨Z3328,Z6800,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3410,Z6840,(R u65 Z22 65)⟩,⟨Z573,Z4422,Z573,Z573⟩,⟨Z1342,Z5103,Z1342,Z1342⟩,⟨Z2211,(R (R (R Z5739 u56 56) u96 96) u120 120),Z2211,Z2211⟩⟩,⟨⟨Z163,Z3639,(R (R Z7398 u16 16) u80 80),Z163⟩,⟨Z906,(R (R (R Z4720 u56 56) u120 120) u127 127),Z906,Z906⟩,⟨(R u93 Z1491 93),(R (R Z5254 u56 56) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6058 u92 92),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z308,Z3866,(R Z7490 u92 92),Z308⟩,⟨Z1025,(R Z4827 u96 96),Z1025,Z1025⟩,⟨Z1789,(R (R Z5427 u56 56) u120 120),Z1789,Z1789⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R (R Z6323 u16 16) u80 80) u108 108),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z460,(R (R Z4175 u56 56) u120 120),Z460,Z460⟩,⟨Z1170,(R Z4970 u102 102),Z1170,Z1170⟩,⟨(R u39 Z1984 39),(R (R (R Z5577 u56 56) u112 112) u120 120),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u126 (R u124 Z2984 124) 126),Z6582,(R u126 (R u124 Z2984 124) 126),(R u126 (R u124 Z2984 124) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3489,(R (R Z6942 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R (R (R Z617 u80 80) u92 92) u108 108),Z4487,(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨Z1369,(R Z5133 u112 112),Z1369,Z1369⟩,⟨Z2257,(R (R Z5802 u102 102) u112 112),Z2257,Z2257⟩⟩,⟨⟨Z183,Z3712,(R (R Z7417 u16 16) u80 80),Z183⟩,⟨Z934,Z4752,Z934,Z934⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z5299 u56 56) u120 120),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u113 Z2515 113),(R Z6126 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z347,Z3992,Z7576,Z347⟩,⟨(R u93 Z1082 93),Z4861,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1826,(R Z5457 u96 96),Z1826,Z1826⟩,⟨(R u113 Z2713 113),(R Z6375 u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z500,(R Z4252 u127 127),Z500,Z500⟩,⟨Z1198,(R Z5002 u96 96),Z1198,Z1198⟩,⟨Z2041,(R Z5618 u102 102),Z2041,Z2041⟩,⟨(R u124 Z3033 124),Z6666,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3536,(R (R Z7079 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z714,Z4568,Z714,Z714⟩,⟨(R Z1409 u92 92),(R Z5173 u112 112),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2322 109),Z5899,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3758,(R (R (R Z7439 u16 16) u80 80) u92 92),(R u65 Z221 65)⟩,⟨Z984,(R Z4773 u96 96),Z984,Z984⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5335 u112 112),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u113 Z2550 113),Z6198,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z372,Z4060,Z7643,Z372⟩,⟨Z1117,(R Z4910 u96 96),Z1117,Z1117⟩,⟨Z1850,(R Z5498 u127 127),Z1850,Z1850⟩,⟨Z2805,Z6438,Z2805,Z2805⟩⟩,⟨⟨Z519,(R (R Z4298 u56 56) u120 120),Z519,Z519⟩,⟨Z1230,(R Z5041 u127 127),Z1230,Z1230⟩,⟨(R u109 Z2122 109),(R (R (R Z5659 u56 56) u96 96) u120 120),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z3234 u64 64),(R (R Z6781 u16 16) u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3591,(R (R Z7200 u16 16) u80 80),(R u65 Z125 65)⟩,⟨(R Z773 u80 80),(R Z4671 u127 127),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1469 29),(R Z5211 u96 96),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z5990,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨Z270,Z3811,(R (R (R Z7461 u16 16) u80 80) u108 108),Z270⟩,⟨Z1001,Z4801,Z1001,Z1001⟩,⟨Z1723,(R (R Z5385 u102 102) u112 112),Z1723,Z1723⟩,⟨(R u49 Z2588 49),Z6286,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z401 u80 80),(R Z4120 u127 127),(R Z7741 u108 108),(R Z401 u80 80)⟩,⟨Z1143,Z4940,Z1143,Z1143⟩,⟨(R u109 Z1917 109),(R (R Z5537 u96 96) u112 112),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2928 113),(R (R Z6506 u92 92) u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z548,(R (R Z4354 u56 56) u120 120),Z548,Z548⟩,⟨(R u93 Z1293 93),(R Z5077 u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2183 u108 108),(R (R Z5701 u112 112) u127 127),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3339,Z6808,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3451,(R (R Z6886 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z580,(R Z4435 u102 102),Z580,Z580⟩,⟨Z1353,Z5109,Z1353,Z1353⟩,⟨(R Z2236 u108 108),(R (R (R (R Z5749 u56 56) u96 96) u120 120) u127 127),(R Z2236 u108 108),(R Z2236 u108 108)⟩⟩,⟨⟨Z167,Z3647,(R (R Z7403 u16 16) u80 80),Z167⟩,⟨Z921,Z4736,Z921,Z921⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5261 u96 96),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u49 Z2494 49),(R Z6074 u108 108),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u39 Z315 39),Z3881,Z7498,(R u39 Z315 39)⟩,⟨Z1034,(R Z4837 u127 127),Z1034,Z1034⟩,⟨(R Z1813 u103 103),(R Z5434 u102 102),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R (R Z2653 u56 56) u60 60),(R (R Z6334 u16 16) u80 80),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z472,Z4194,Z472,Z472⟩,⟨Z1179,(R Z4978 u127 127),Z1179,Z1179⟩,⟨(R u39 Z1994 39),(R Z5589 u102 102),(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R u126 Z2989 126),(R Z6602 u108 108),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3496,Z6974,(R u1 Z43 1)⟩,⟨(R u45 (R u29 Z637 29) 45),(R (R Z4498 u56 56) u120 120),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1376,(R Z5141 u96 96),Z1376,Z1376⟩,⟨(R u45 Z2297 45),(R (R (R Z5810 u102 102) u112 112) u127 127),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z187,Z3722,(R (R (R Z7423 u16 16) u80 80) u92 92),Z187⟩,⟨Z959,Z4756,Z959,Z959⟩,⟨(R u29 Z1555 29),(R (R (R Z5309 u56 56) u120 120) u127 127),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2521 113),(R Z6142 u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z351 u103 103),(R Z4008 u96 96),(R Z7582 u92 92),(R Z351 u103 103)⟩,⟨Z1096,(R (R (R Z4872 u56 56) u102 102) u120 120),Z1096,Z1096⟩,⟨Z1830,(R Z5464 u102 102),Z1830,Z1830⟩,⟨Z2734,Z6390,Z2734,Z2734⟩⟩,⟨⟨Z504,Z4260,Z504,Z504⟩,⟨Z1203,(R (R Z5007 u96 96) u112 112),Z1203,Z1203⟩,⟨(R (R (R Z2079 u102 102) u103 103) u120 120),Z5632,(R (R (R Z2079 u102 102) u103 103) u120 120),(R (R (R Z2079 u102 102) u103 103) u120 120)⟩,⟨(R u128 (R u124 Z3079 124) 128),Z6713,(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3547,Z7110,(R u1 Z90 1)⟩,⟨(R Z721 u80 80),(R (R Z4603 u102 102) u112 112),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1414,(R (R Z5179 u56 56) u120 120),Z1414,Z1414⟩,⟨Z2329,Z5923,Z2329,Z2329⟩⟩,⟨⟨Z244,Z3762,(R (R Z7444 u16 16) u80 80),Z244⟩,⟨Z989,(R (R Z4780 u56 56) u120 120),Z989,Z989⟩,⟨(R (R Z1630 u16 16) u64 64),Z5353,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2554 113),Z6218,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z379 u16 16),Z4070,(R Z7660 u108 108),(R Z379 u16 16)⟩,⟨Z1122,(R Z4920 u127 127),Z1122,Z1122⟩,⟨Z1857,Z5514,Z1857,Z1857⟩,⟨(R (R Z2835 u120 120) u127 127),Z6458,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z528,Z4318,Z528,Z528⟩,⟨(R (R Z1252 u96 96) u120 120),(R (R (R Z5047 u56 56) u112 112) u120 120),(R (R Z1252 u96 96) u120 120),(R (R Z1252 u96 96) u120 120)⟩,⟨Z2150,(R Z5673 u102 102),Z2150,Z2150⟩,⟨Z3318,(R (R Z6785 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3613,(R (R Z7294 u16 16) u80 80),(R u65 Z129 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4679 u56 56) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1473 29),(R Z5221 u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2394 45),Z6006,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z281,Z3821,(R (R Z7466 u16 16) u80 80),Z281⟩,⟨Z1005,Z4806,Z1005,Z1005⟩,⟨Z1734,(R Z5403 u112 112),Z1734,Z1734⟩,⟨(R u113 Z2602 113),(R (R Z6303 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z406,Z4132,(R Z7769 u108 108),Z406⟩,⟨Z1147,Z4946,Z1147,Z1147⟩,⟨Z1936,(R Z5552 u102 102),Z1936,Z1936⟩,⟨Z2956,Z6534,Z2956,Z2956⟩⟩,⟨⟨Z555,Z4376,Z555,Z555⟩,⟨Z1310,(R (R Z5084 u56 56) u120 120),Z1310,Z1310⟩,⟨Z2187,(R (R (R Z5713 u56 56) u96 96) u120 120),Z2187,Z2187⟩,⟨Z3355,Z6815,Z3355,Z3355⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3370,(R Z6822 u108 108),(R u1 Z8 1)⟩,⟨Z560,(R Z4388 u102 102),Z560,Z560⟩,⟨Z1323,(R Z5091 u96 96),Z1323,Z1323⟩,⟨Z2197,(R (R (R (R Z5721 u56 56) u96 96) u102 102) u120 120),Z2197,Z2197⟩⟩,⟨⟨Z147,Z3618,(R (R (R Z7300 u16 16) u80 80) u108 108),Z147⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4695 u56 56) u112 112) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1483 29),Z5235,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2421 109),Z6030,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z294,Z3848,(R (R Z7475 u16 16) u80 80),Z294⟩,⟨Z1010,(R Z4815 u96 96),Z1010,Z1010⟩,⟨(R Z1759 u102 102),Z5418,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2613 113),(R (R Z6311 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4146 u96 96),(R Z7828 u108 108),(R u65 Z440 65)⟩,⟨Z1155,(R Z4955 u96 96),Z1155,Z1155⟩,⟨Z1946,Z5566,Z1946,Z1946⟩,⟨(R (R Z2972 u60 60) u62 62),Z6550,(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3458,(R (R Z6933 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R Z591 u16 16),(R (R Z4454 u56 56) u120 120),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1358,Z5120,Z1358,Z1358⟩,⟨Z2243,(R Z5773 u127 127),Z2243,Z2243⟩⟩,⟨⟨Z176,Z3675,(R (R Z7409 u16 16) u80 80),Z176⟩,⟨Z927,Z4741,Z927,Z927⟩,⟨(R u29 Z1505 29),(R (R Z5273 u56 56) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2508 113),Z6094,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z328,Z3886,(R Z7519 u92 92),Z328⟩,⟨(R Z1040 u92 92),(R (R Z4845 u56 56) u120 120),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1819,(R Z5443 u96 96),Z1819,Z1819⟩,⟨(R u124 Z2669 124),(R (R Z6343 u16 16) u80 80),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z489,(R Z4219 u102 102),Z489,Z489⟩,⟨Z1184,(R Z4991 u96 96),Z1184,Z1184⟩,⟨(R u39 Z2001 39),(R Z5601 u96 96),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z3012,(R Z6630 u108 108),Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3505,(R (R Z7053 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z4537 u56 56) u96 96) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1383,(R (R Z5153 u56 56) u120 120),Z1383,Z1383⟩,⟨(R u109 Z2313 109),(R (R Z5846 u112 112) u127 127),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z192,Z3733,(R (R Z7430 u16 16) u80 80),Z192⟩,⟨Z970,(R (R Z4764 u56 56) u120 120),Z970,Z970⟩,⟨(R u29 Z1566 29),Z5321,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2527 49),Z6162,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z357,Z4027,(R Z7633 u92 92),Z357⟩,⟨Z1107,(R (R (R Z4894 u56 56) u112 112) u120 120),Z1107,Z1107⟩,⟨Z1835,(R (R Z5476 u102 102) u112 112),Z1835,Z1835⟩,⟨(R (R Z2760 u56 56) u62 62),Z6410,(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨Z509,Z4268,Z509,Z509⟩,⟨Z1212,(R Z5020 u127 127),Z1212,Z1212⟩,⟨(R u45 Z2084 45),(R Z5642 u127 127),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6736,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3566,Z7176,(R u1 Z102 1)⟩,⟨(R Z746 u16 16),(R (R Z4619 u102 102) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1421,Z5193,Z1421,Z1421⟩,⟨(R u45 Z2336 45),Z5962,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z262,Z3773,(R (R Z7450 u16 16) u80 80),Z262⟩,⟨Z994,Z4789,Z994,Z994⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5364 u96 96) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2575,(R Z6250 u92 92),Z2575,Z2575⟩⟩,⟨⟨Z386,(R Z4087 u102 102),(R Z7671 u108 108),Z386⟩,⟨Z1132,(R Z4928 u102 102),Z1132,Z1132⟩,⟨Z1867,Z5526,Z1867,Z1867⟩,⟨(R u49 Z2895 49),Z6477,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z541,(R Z4326 u96 96),Z541,Z541⟩,⟨(R u29 Z1261 29),(R Z5062 u96 96),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2158,Z5687,Z2158,Z2158⟩,⟨Z3324,(R Z6795 u92 92),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3382,(R (R Z6832 u92 92) u108 108),(R u65 Z19 65)⟩,⟨Z567,(R (R Z4407 u56 56) u120 120),Z567,Z567⟩,⟨Z1330,(R Z5097 u112 112),Z1330,Z1330⟩,⟨Z2207,(R (R (R Z5734 u56 56) u96 96) u120 120),Z2207,Z2207⟩⟩,⟨⟨Z159,Z3633,(R Z7332 u92 92),Z159⟩,⟨Z898,(R (R (R Z4717 u56 56) u120 120) u127 127),Z898,Z898⟩,⟨(R u93 Z1487 93),(R Z5249 u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6046,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R Z298 u102 102),Z3855,(R (R Z7483 u16 16) u80 80),(R Z298 u102 102)⟩,⟨Z1019,Z4820,Z1019,Z1019⟩,⟨(R Z1763 u102 102),(R Z5422 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2617 113),(R (R Z6319 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4168,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1164,(R (R Z4962 u56 56) u120 120),Z1164,Z1164⟩,⟨(R u39 Z1978 39),(R Z5572 u112 112),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u126 Z2978 126),Z6570,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3465,(R (R Z6938 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R (R (R Z614 u80 80) u92 92) u108 108),(R Z4470 u96 96),(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨Z1364,(R Z5127 u96 96),Z1364,Z1364⟩,⟨Z2251,(R (R Z5797 u102 102) u112 112),Z2251,Z2251⟩⟩,⟨⟨Z180,Z3707,(R (R Z7414 u16 16) u80 80),Z180⟩,⟨Z931,(R (R Z4747 u56 56) u120 120),Z931,Z931⟩,⟨(R u93 Z1532 93),(R (R Z5284 u102 102) u127 127),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2512 113),Z6114,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z334,Z3980,(R Z7567 u92 92),Z334⟩,⟨(R u93 Z1070 93),(R (R (R Z4855 u56 56) u96 96) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1823,(R (R Z5450 u56 56) u120 120),Z1823,Z1823⟩,⟨Z2681,Z6362,Z2681,Z2681⟩⟩,⟨⟨Z497,(R (R Z4238 u56 56) u120 120),Z497,Z497⟩,⟨Z1195,(R Z4997 u112 112),Z1195,Z1195⟩,⟨(R u39 Z2034 39),(R Z5608 u102 102),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R Z3023 u60 60),Z6654,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3528,(R (R Z7074 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R Z694 u16 16),(R Z4553 u102 102),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1406,(R (R (R Z5161 u56 56) u102 102) u120 120),Z1406,Z1406⟩,⟨(R u109 Z2318 109),(R (R (R (R Z5865 u56 56) u112 112) u120 120) u127 127),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3739,(R (R (R Z7435 u16 16) u80 80) u92 92),(R u1 Z200 1)⟩,⟨Z980,Z4770,Z980,Z980⟩,⟨(R u93 Z1590 93),(R Z5331 u102 102),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2531 49),Z6186,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z365,(R (R Z4035 u56 56) u120 120),(R Z7637 u92 92),Z365⟩,⟨Z1113,Z4907,Z1113,Z1113⟩,⟨Z1845,(R (R Z5490 u56 56) u120 120),Z1845,Z1845⟩,⟨Z2787,Z6426,Z2787,Z2787⟩⟩,⟨⟨Z513,Z4288,Z513,Z513⟩,⟨(R Z1224 u56 56),(R (R Z5028 u102 102) u127 127),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R u109 Z2115 109),(R (R Z5654 u96 96) u102 102),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u128 (R u126 Z3198 126) 128),Z6767,(R u128 (R u126 Z3198 126) 128),(R u128 (R u126 Z3198 126) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3582,(R (R Z7194 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z768,(R (R Z4658 u56 56) u120 120),Z768,Z768⟩,⟨Z1430,(R (R Z5204 u56 56) u120 120),Z1430,Z1430⟩,⟨(R u126 (R u109 Z2365 109) 126),Z5978,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨Z267,Z3799,(R (R Z7457 u16 16) u80 80),Z267⟩,⟨Z998,(R Z4798 u127 127),Z998,Z998⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5376,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2579 49),(R Z6266 u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z395,(R (R Z4106 u56 56) u120 120),(R (R Z7713 u92 92) u108 108),Z395⟩,⟨Z1139,(R Z4936 u127 127),Z1139,Z1139⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z5533 u96 96) u102 102),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u49 Z2908 49),(R Z6494 u92 92),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z545,(R Z4334 u102 102),Z545,Z545⟩,⟨(R u93 Z1286 93),(R Z5072 u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2179,(R (R Z5694 u56 56) u120 120),Z2179,Z2179⟩,⟨Z3333,Z6803,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3422,Z6848,(R u65 Z23 65)⟩,⟨Z574,Z4423,Z574,Z574⟩,⟨Z1343,(R Z5104 u96 96),Z1343,Z1343⟩,⟨Z2212,(R (R Z5742 u96 96) u127 127),Z2212,Z2212⟩⟩,⟨⟨Z164,Z3641,(R (R Z7399 u16 16) u80 80),Z164⟩,⟨Z907,Z4733,Z907,Z907⟩,⟨(R u93 Z1493 93),(R Z5257 u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2490 49),Z6062,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u39 Z309 39),Z3868,Z7491,(R u39 Z309 39)⟩,⟨Z1027,(R Z4829 u102 102),Z1027,Z1027⟩,⟨Z1799,(R Z5430 u127 127),Z1799,Z1799⟩,⟨(R (R Z2650 u56 56) u60 60),(R (R Z6326 u16 16) u80 80),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z465,(R (R Z4176 u56 56) u120 120),Z465,Z465⟩,⟨Z1172,Z4972,Z1172,Z1172⟩,⟨(R u39 Z1987 39),(R (R Z5580 u112 112) u127 127),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u126 (R u124 Z2985 124) 126),Z6586,(R u126 (R u124 Z2985 124) 126),(R u126 (R u124 Z2985 124) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3491,(R (R Z6943 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z618,Z4488,Z618,Z618⟩,⟨Z1370,(R (R Z5134 u56 56) u120 120),Z1370,Z1370⟩,⟨Z2260,(R (R (R Z5803 u56 56) u102 102) u120 120),Z2260,Z2260⟩⟩,⟨⟨Z184,Z3716,(R (R Z7419 u16 16) u80 80),Z184⟩,⟨Z936,Z4753,Z936,Z936⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5302 u127 127),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u113 Z2516 113),Z6130,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z348 u103 103),Z3994,(R Z7578 u92 92),(R Z348 u103 103)⟩,⟨(R u93 Z1083 93),Z4862,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1827,(R Z5458 u96 96),Z1827,Z1827⟩,⟨(R u113 Z2714 113),Z6378,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z501,Z4254,Z501,Z501⟩,⟨Z1199,(R (R Z5003 u96 96) u102 102),Z1199,Z1199⟩,⟨Z2045,(R Z5619 u102 102),Z2045,Z2045⟩,⟨(R u124 Z3034 124),Z6674,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨Z87,Z3540,(R (R Z7080 u16 16) u80 80),Z87⟩,⟨(R Z718 u80 80),(R Z4594 u102 102),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1410 u92 92),(R (R Z5174 u56 56) u120 120),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2324 109),Z5907,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3759,(R (R (R Z7440 u16 16) u80 80) u92 92),(R u65 Z226 65)⟩,⟨Z985,Z4774,Z985,Z985⟩,⟨(R Z1627 u16 16),(R (R Z5336 u56 56) u120 120),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2551 113),Z6202,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z375 u16 16),Z4064,(R Z7645 u108 108),(R Z375 u16 16)⟩,⟨Z1118,(R Z4912 u102 102),Z1118,Z1118⟩,⟨Z1851,(R (R (R Z5499 u56 56) u112 112) u120 120),Z1851,Z1851⟩,⟨(R u39 Z2807 39),Z6442,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z522,(R (R Z4300 u56 56) u120 120),Z522,Z522⟩,⟨Z1233,(R Z5042 u112 112),Z1233,Z1233⟩,⟨Z2136,(R (R Z5662 u96 96) u127 127),Z2136,Z2136⟩,⟨(R Z3235 u64 64),(R (R (R Z6782 u16 16) u80 80) u92 92),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3594,Z7215,(R u65 Z126 65)⟩,⟨(R Z774 u80 80),(R Z4672 u127 127),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1470 29),(R Z5213 u102 102),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2385 45),Z5994,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z273,Z3813,(R (R Z7462 u16 16) u80 80),Z273⟩,⟨Z1002,(R Z4802 u96 96),Z1002,Z1002⟩,⟨Z1729,(R (R (R Z5386 u56 56) u102 102) u120 120),Z1729,Z1729⟩,⟨(R u49 Z2589 49),(R (R Z6294 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z402,Z4126,Z7742,Z402⟩,⟨Z1144,(R Z4941 u96 96),Z1144,Z1144⟩,⟨(R (R Z1920 u102 102) u103 103),(R (R (R Z5538 u56 56) u96 96) u120 120),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u113 Z2939 113),(R Z6510 u92 92),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z550,(R (R Z4356 u56 56) u120 120),Z550,Z550⟩,⟨Z1304,(R Z5079 u102 102),Z1304,Z1304⟩,⟨(R Z2184 u108 108),(R (R (R Z5704 u56 56) u120 120) u127 127),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3351,Z6810,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3452,Z6889,(R u65 Z27 65)⟩,⟨Z581,Z4443,Z581,Z581⟩,⟨(R Z1354 u92 92),(R Z5110 u112 112),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R Z2237 u108 108),(R (R (R Z5757 u56 56) u102 102) u120 120),(R Z2237 u108 108),(R Z2237 u108 108)⟩⟩,⟨⟨Z172,Z3649,(R (R (R Z7404 u16 16) u80 80) u108 108),Z172⟩,⟨Z922,Z4737,Z922,Z922⟩,⟨Z1500,(R Z5262 u96 96),Z1500,Z1500⟩,⟨(R u49 Z2497 49),Z6078,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u39 Z316 39),Z3882,(R Z7505 u108 108),(R u39 Z316 39)⟩,⟨(R Z1036 u92 92),(R Z4838 u96 96),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R Z1814 u103 103),Z5436,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R (R Z2654 u56 56) u60 60),(R (R Z6335 u16 16) u80 80),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨Z475,Z4196,Z475,Z475⟩,⟨Z1180,(R Z4982 u102 102),Z1180,Z1180⟩,⟨(R u39 Z1995 39),Z5591,(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨(R u126 Z2990 126),Z6606,(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3498,(R Z6984 u92 92),(R u1 Z44 1)⟩,⟨(R u45 (R u29 Z638 29) 45),(R (R Z4500 u56 56) u120 120),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1377,(R Z5142 u96 96),Z1377,Z1377⟩,⟨(R u45 Z2298 45),(R (R (R (R Z5813 u56 56) u102 102) u120 120) u127 127),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z188,Z3724,(R (R Z7425 u16 16) u80 80),Z188⟩,⟨Z960,(R Z4757 u96 96),Z960,Z960⟩,⟨(R u29 Z1556 29),Z5313,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2523 49),Z6146,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4013 u102 102),(R Z7583 u92 92),(R Z352 u103 103)⟩,⟨Z1098,(R (R Z4875 u102 102) u127 127),Z1098,Z1098⟩,⟨Z1831,Z5467,Z1831,Z1831⟩,⟨Z2744,Z6391,Z2744,Z2744⟩⟩,⟨⟨Z505,Z4262,Z505,Z505⟩,⟨Z1204,(R (R (R Z5008 u56 56) u96 96) u120 120),Z1204,Z1204⟩,⟨(R (R (R (R Z2080 u102 102) u103 103) u112 112) u120 120),(R (R Z5634 u56 56) u120 120),(R (R (R (R Z2080 u102 102) u103 103) u112 112) u120 120),(R (R (R (R Z2080 u102 102) u103 103) u112 112) u120 120)⟩,⟨(R u124 Z3080 124),(R (R Z6716 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3550,(R Z7111 u108 108),(R u1 Z91 1)⟩,⟨Z722,(R (R (R Z4606 u56 56) u102 102) u120 120),Z722,Z722⟩,⟨Z1415,(R Z5182 u127 127),Z1415,Z1415⟩,⟨(R u45 Z2330 45),Z5935,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z247,Z3763,(R (R Z7445 u16 16) u80 80),Z247⟩,⟨Z990,(R Z4783 u127 127),Z990,Z990⟩,⟨(R (R Z1631 u16 16) u64 64),Z5357,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2555 113),(R (R Z6234 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z380,Z4072,Z7661,Z380⟩,⟨Z1125,Z4922,Z1125,Z1125⟩,⟨Z1860,(R (R Z5517 u56 56) u120 120),Z1860,Z1860⟩,⟨(R (R Z2836 u103 103) u120 120),Z6462,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z531,Z4319,Z531,Z531⟩,⟨(R (R Z1253 u96 96) u120 120),(R (R (R Z5053 u56 56) u120 120) u127 127),(R (R Z1253 u96 96) u120 120),(R (R Z1253 u96 96) u120 120)⟩,⟨Z2151,(R Z5674 u102 102),Z2151,Z2151⟩,⟨Z3319,(R (R (R Z6786 u16 16) u80 80) u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3614,(R (R Z7295 u16 16) u80 80),(R u65 Z130 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4680 u56 56) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1474 29),(R Z5226 u102 102),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2395 45),Z6010,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z284,Z3823,(R (R (R Z7468 u16 16) u80 80) u108 108),Z284⟩,⟨Z1006,(R (R Z4809 u56 56) u120 120),Z1006,Z1006⟩,⟨Z1735,(R (R Z5404 u56 56) u120 120),Z1735,Z1735⟩,⟨(R u113 Z2603 113),(R (R (R Z6306 u16 16) u80 80) u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4134,Z7770,(R u1 Z408 1)⟩,⟨Z1148,(R Z4947 u112 112),Z1148,Z1148⟩,⟨Z1937,(R Z5553 u102 102),Z1937,Z1937⟩,⟨(R (R Z2968 u60 60) u62 62),Z6538,(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨Z556,(R Z4378 u96 96),Z556,Z556⟩,⟨Z1316,(R Z5087 u127 127),Z1316,Z1316⟩,⟨(R Z2188 u108 108),(R (R Z5716 u96 96) u127 127),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3357,(R Z6818 u92 92),Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3373,Z6823,(R u1 Z10 1)⟩,⟨Z562,Z4396,Z562,Z562⟩,⟨Z1327,(R Z5093 u102 102),Z1327,Z1327⟩,⟨Z2198,(R (R (R Z5724 u96 96) u102 102) u127 127),Z2198,Z2198⟩⟩,⟨⟨Z148,Z3619,(R (R Z7303 u16 16) u80 80),Z148⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4696 u56 56) u112 112) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1484 93),(R Z5238 u102 102),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R (R Z2433 u103 103) u112 112) u127 127),Z6034,(R (R (R Z2433 u103 103) u112 112) u127 127),(R (R (R Z2433 u103 103) u112 112) u127 127)⟩⟩,⟨⟨(R Z295 u102 102),Z3850,(R (R Z7477 u16 16) u80 80),(R Z295 u102 102)⟩,⟨Z1011,Z4816,Z1011,Z1011⟩,⟨(R Z1760 u102 102),Z5419,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2614 113),(R (R Z6314 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4152,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1158,(R Z4957 u102 102),Z1158,Z1158⟩,⟨Z1947,(R Z5567 u112 112),Z1947,Z1947⟩,⟨(R u126 (R u124 Z2973 124) 126),Z6554,(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3460,(R (R Z6934 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z593,(R (R Z4455 u56 56) u120 120),Z593,Z593⟩,⟨(R Z1359 u92 92),Z5121,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2246,(R (R (R Z5779 u56 56) u112 112) u120 120),Z2246,Z2246⟩⟩,⟨⟨Z177,Z3680,(R (R Z7411 u16 16) u80 80),Z177⟩,⟨Z928,(R Z4742 u102 102),Z928,Z928⟩,⟨(R u29 Z1506 29),(R Z5278 u102 102),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2509 113),Z6102,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z329,Z3923,(R Z7524 u108 108),Z329⟩,⟨(R Z1041 u92 92),(R Z4848 u127 127),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1820,(R Z5445 u102 102),Z1820,Z1820⟩,⟨Z2670,Z6350,Z2670,Z2670⟩⟩,⟨⟨Z491,Z4227,Z491,Z491⟩,⟨Z1186,(R Z4993 u102 102),Z1186,Z1186⟩,⟨Z2030,(R Z5602 u96 96),Z2030,Z2030⟩,⟨Z3016,(R Z6638 u108 108),Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3506,(R (R Z7069 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z671,(R (R (R Z4538 u56 56) u96 96) u120 120),Z671,Z671⟩,⟨Z1386,(R Z5156 u127 127),Z1386,Z1386⟩,⟨(R u109 Z2314 109),(R (R (R Z5849 u56 56) u120 120) u127 127),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z193,Z3735,(R (R Z7431 u16 16) u80 80),Z193⟩,⟨Z971,(R Z4767 u127 127),Z971,Z971⟩,⟨(R u29 Z1567 29),(R (R Z5323 u56 56) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2528 49),(R (R Z6174 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z359,(R Z4030 u112 112),(R Z7634 u92 92),Z359⟩,⟨Z1108,(R (R (R Z4900 u56 56) u120 120) u127 127),Z1108,Z1108⟩,⟨Z1836,(R (R (R Z5477 u56 56) u102 102) u120 120),Z1836,Z1836⟩,⟨(R u126 Z2769 126),Z6414,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z510,(R Z4270 u96 96),Z510,Z510⟩,⟨Z1213,(R Z5022 u102 102),Z1213,Z1213⟩,⟨(R u45 Z2089 45),(R (R (R Z5643 u56 56) u112 112) u120 120),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6740,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3572,(R (R Z7189 u16 16) u80 80),(R u1 Z103 1)⟩,⟨(R Z747 u16 16),Z4651,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1424,(R Z5197 u96 96),Z1424,Z1424⟩,⟨(R u45 Z2338 45),Z5966,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z263,Z3793,(R (R Z7451 u16 16) u80 80),Z263⟩,⟨Z995,(R Z4790 u102 102),Z995,Z995⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5368 u96 96) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2576 49),Z6254,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z389,Z4096,(R (R Z7690 u92 92) u108 108),Z389⟩,⟨Z1133,Z4930,Z1133,Z1133⟩,⟨(R Z1868 u108 108),(R Z5527 u112 112),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2901 49),Z6478,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z542,Z4330,Z542,Z542⟩,⟨(R u29 Z1273 29),(R Z5064 u102 102),(R u29 Z1273 29),(R u29 Z1273 29)⟩,⟨Z2159,(R Z5688 u112 112),Z2159,Z2159⟩,⟨Z3325,Z6796,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3395,(R Z6833 u92 92),(R u65 Z20 65)⟩,⟨Z568,(R (R Z4408 u56 56) u120 120),Z568,Z568⟩,⟨Z1333,(R (R Z5098 u56 56) u120 120),Z1333,Z1333⟩,⟨Z2209,(R (R Z5737 u96 96) u127 127),Z2209,Z2209⟩⟩,⟨⟨Z161,Z3635,(R Z7336 u108 108),Z161⟩,⟨Z904,(R (R (R Z4718 u56 56) u120 120) u127 127),Z904,Z904⟩,⟨(R u93 Z1489 93),Z5251,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6050,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R Z299 u102 102),Z3856,(R (R Z7484 u16 16) u80 80),(R Z299 u102 102)⟩,⟨Z1021,(R (R Z4822 u56 56) u120 120),Z1021,Z1021⟩,⟨Z1765,Z5424,Z1765,Z1765⟩,⟨Z2628,(R (R (R Z6321 u16 16) u80 80) u108 108),Z2628,Z2628⟩⟩,⟨⟨Z455,(R Z4171 u112 112),Z455,Z455⟩,⟨Z1165,(R Z4965 u127 127),Z1165,Z1165⟩,⟨(R u39 Z1980 39),(R (R Z5573 u56 56) u120 120),(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R u126 Z2979 126),(R Z6574 u108 108),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3467,(R (R (R Z6939 u16 16) u80 80) u108 108),(R u1 Z37 1)⟩,⟨(R (R Z615 u92 92) u108 108),(R Z4471 u96 96),(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨Z1365,(R Z5129 u102 102),Z1365,Z1365⟩,⟨Z2253,(R (R (R Z5798 u56 56) u102 102) u120 120),Z2253,Z2253⟩⟩,⟨⟨Z181,Z3708,(R (R Z7415 u16 16) u80 80),Z181⟩,⟨Z932,(R Z4750 u127 127),Z932,Z932⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z5294 u56 56) u120 120),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u113 Z2513 113),Z6118,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z340,Z3990,(R Z7571 u108 108),Z340⟩,⟨(R u93 Z1076 93),(R (R Z4858 u96 96) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1824,(R Z5453 u127 127),Z1824,Z1824⟩,⟨(R u49 Z2682 49),Z6366,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z498,(R (R Z4239 u56 56) u120 120),Z498,Z498⟩,⟨Z1196,(R (R Z4998 u56 56) u120 120),Z1196,Z1196⟩,⟨(R u39 Z2035 39),Z5611,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u124 Z3028 124),Z6658,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3531,(R (R (R Z7075 u16 16) u80 80) u108 108),(R u65 Z69 65)⟩,⟨(R Z695 u16 16),(R Z4556 u102 102),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1407 u92 92),(R (R Z5164 u102 102) u127 127),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2319 109),Z5875,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u1 Z201 1),Z3741,(R (R (R Z7436 u16 16) u80 80) u92 92),(R u1 Z201 1)⟩,⟨Z981,Z4771,Z981,Z981⟩,⟨(R u93 Z1591 93),Z5333,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2532 49),(R Z6190 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z366,(R (R Z4036 u56 56) u120 120),(R Z7640 u92 92),Z366⟩,⟨Z1114,Z4908,Z1114,Z1114⟩,⟨Z1847,(R Z5493 u127 127),Z1847,Z1847⟩,⟨(R u39 Z2801 39),Z6430,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z517,Z4292,Z517,Z517⟩,⟨(R Z1225 u56 56),Z5036,(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨(R u109 Z2116 109),(R Z5656 u96 96),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u126 (R Z3209 u125 125) 126),(R (R Z6779 u16 16) u80 80),(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3585,(R (R (R Z7195 u16 16) u80 80) u108 108),(R u65 Z117 65)⟩,⟨(R Z771 u80 80),(R (R Z4659 u56 56) u120 120),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1437 u60 60),(R Z5207 u127 127),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2382,Z5982,Z2382,Z2382⟩⟩,⟨⟨Z268,Z3800,(R (R Z7458 u16 16) u80 80),Z268⟩,⟨Z999,Z4799,Z999,Z999⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5378 u56 56) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2586 49),Z6270,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z398,(R (R Z4107 u56 56) u120 120),(R (R Z7714 u92 92) u108 108),Z398⟩,⟨Z1140,Z4937,Z1140,Z1140⟩,⟨(R u45 Z1880 45),(R Z5535 u96 96),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2916,(R Z6498 u92 92),Z2916,Z2916⟩⟩,⟨⟨Z546,(R Z4336 u102 102),Z546,Z546⟩,⟨(R u93 Z1287 93),Z5073,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2180,(R Z5697 u127 127),Z2180,Z2180⟩,⟨Z3335,Z6806,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3427,(R Z6856 u108 108),(R u65 Z24 65)⟩,⟨Z575,Z4424,Z575,Z575⟩,⟨Z1350,(R Z5106 u102 102),Z1350,Z1350⟩,⟨Z2233,(R (R (R (R Z5743 u56 56) u96 96) u112 112) u120 120),Z2233,Z2233⟩⟩,⟨⟨Z165,Z3642,(R (R (R Z7400 u16 16) u80 80) u92 92),Z165⟩,⟨Z908,Z4734,Z908,Z908⟩,⟨(R u93 Z1494 93),(R Z5258 u96 96),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2491 49),Z6066,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u39 Z310 39),Z3875,(R Z7494 u108 108),(R u39 Z310 39)⟩,⟨Z1028,Z4831,Z1028,Z1028⟩,⟨Z1800,(R Z5432 u96 96),Z1800,Z1800⟩,⟨(R Z2651 u56 56),(R (R Z6330 u16 16) u80 80),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z466,(R Z4186 u127 127),Z466,Z466⟩,⟨Z1174,Z4973,Z1174,Z1174⟩,⟨(R u39 Z1989 39),(R (R (R Z5583 u56 56) u120 120) u127 127),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u124 Z2987 124),Z6590,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3493,(R (R Z6944 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R u45 (R u29 Z628 29) 45),(R Z4495 u112 112),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1374,(R Z5137 u127 127),Z1374,Z1374⟩,⟨(R Z2266 u60 60),(R (R Z5806 u102 102) u127 127),(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨Z185,Z3718,(R (R Z7420 u16 16) u80 80),Z185⟩,⟨Z941,Z4754,Z941,Z941⟩,⟨Z1553,(R (R (R Z5303 u56 56) u112 112) u120 120),Z1553,Z1553⟩,⟨(R u113 Z2517 113),Z6134,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z349 u103 103),Z3996,(R Z7580 u92 92),(R Z349 u103 103)⟩,⟨Z1091,(R (R Z4864 u56 56) u120 120),Z1091,Z1091⟩,⟨Z1828,(R (R (R Z5460 u56 56) u96 96) u120 120),Z1828,Z1828⟩,⟨(R u113 Z2719 113),Z6382,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z502,Z4256,Z502,Z502⟩,⟨Z1200,(R Z5005 u96 96),Z1200,Z1200⟩,⟨Z2048,(R (R (R Z5621 u56 56) u102 102) u120 120),Z2048,Z2048⟩,⟨(R u124 Z3035 124),Z6690,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨Z88,Z3545,(R Z7088 u108 108),Z88⟩,⟨(R Z719 u80 80),(R Z4595 u102 102),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1411 u92 92),(R Z5177 u127 127),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2326 109),Z5915,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3760,(R (R (R Z7441 u16 16) u80 80) u92 92),(R u65 Z227 65)⟩,⟨Z986,(R Z4775 u102 102),Z986,Z986⟩,⟨(R Z1628 u64 64),(R Z5343 u102 102),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2552 113),(R Z6206 u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z377 u16 16),Z4065,Z7646,(R Z377 u16 16)⟩,⟨Z1119,Z4915,Z1119,Z1119⟩,⟨Z1854,(R (R (R Z5505 u56 56) u120 120) u127 127),Z1854,Z1854⟩,⟨(R Z2809 u56 56),(R Z6450 u92 92),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z524,Z4314,Z524,Z524⟩,⟨Z1239,(R (R Z5043 u56 56) u120 120),Z1239,Z1239⟩,⟨Z2138,(R (R Z5668 u56 56) u120 120),Z2138,Z2138⟩,⟨Z3237,(R (R Z6783 u16 16) u80 80),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3595,(R Z7227 u92 92),(R u65 Z127 65)⟩,⟨Z776,(R (R Z4677 u56 56) u120 120),Z776,Z776⟩,⟨(R u29 Z1471 29),Z5215,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2386 45),Z5998,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z275,Z3816,(R (R Z7464 u16 16) u80 80),Z275⟩,⟨Z1003,Z4803,Z1003,Z1003⟩,⟨Z1730,(R Z5398 u112 112),Z1730,Z1730⟩,⟨(R u49 Z2590 49),(R (R Z6298 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z404 u80 80),Z4128,(R Z7749 u108 108),(R Z404 u80 80)⟩,⟨Z1145,Z4942,Z1145,Z1145⟩,⟨Z1925,(R (R Z5541 u96 96) u127 127),Z1925,Z1925⟩,⟨(R Z2942 u125 125),(R Z6518 u92 92),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z551,(R Z4366 u127 127),Z551,Z551⟩,⟨Z1307,Z5082,Z1307,Z1307⟩,⟨(R Z2185 u108 108),(R (R Z5708 u96 96) u102 102),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3352,(R Z6811 u108 108),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3454,Z6893,(R u65 Z28 65)⟩,⟨Z585,Z4444,Z585,Z585⟩,⟨(R Z1355 u92 92),(R (R Z5111 u56 56) u120 120),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R Z2238 u108 108),(R (R Z5760 u102 102) u127 127),(R Z2238 u108 108),(R Z2238 u108 108)⟩⟩,⟨⟨Z173,Z3651,(R (R Z7405 u16 16) u80 80),Z173⟩,⟨Z923,Z4738,Z923,Z923⟩,⟨(R u29 Z1501 29),(R (R Z5263 u96 96) u112 112),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2505 49),Z6082,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z317,Z3883,(R Z7512 u92 92),Z317⟩,⟨(R Z1037 u92 92),Z4839,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1815,Z5437,Z1815,Z1815⟩,⟨(R u124 Z2662 124),(R (R Z6338 u16 16) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z478,Z4202,Z478,Z478⟩,⟨Z1181,Z4984,Z1181,Z1181⟩,⟨(R u39 Z1996 39),(R (R Z5594 u56 56) u120 120),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u126 Z2991 126),Z6610,(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3500,(R Z6994 u108 108),(R u1 Z45 1)⟩,⟨(R u109 (R u93 Z654 93) 109),(R Z4527 u96 96),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1380,(R (R (R Z5144 u56 56) u96 96) u120 120),Z1380,Z1380⟩,⟨(R u45 Z2299 45),(R (R Z5839 u56 56) u120 120),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z189,Z3726,(R (R Z7426 u16 16) u80 80),Z189⟩,⟨Z967,Z4758,Z967,Z967⟩,⟨(R u29 Z1557 29),Z5314,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2524 49),Z6150,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z353,(R Z4015 u102 102),(R Z7585 u92 92),Z353⟩,⟨Z1101,(R (R Z4885 u56 56) u120 120),Z1101,Z1101⟩,⟨Z1832,(R (R Z5469 u56 56) u120 120),Z1832,Z1832⟩,⟨Z2753,Z6394,Z2753,Z2753⟩⟩,⟨⟨Z506,Z4264,Z506,Z506⟩,⟨Z1206,(R (R Z5011 u96 96) u127 127),Z1206,Z1206⟩,⟨(R (R (R Z2081 u103 103) u112 112) u120 120),(R Z5637 u127 127),(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R (R Z2081 u103 103) u112 112) u120 120)⟩,⟨(R u128 (R u124 Z3083 124) 128),Z6719,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3551,(R Z7124 u92 92),(R u1 Z92 1)⟩,⟨Z724,(R (R (R Z4607 u56 56) u102 102) u120 120),Z724,Z724⟩,⟨Z1416,(R (R (R Z5183 u56 56) u112 112) u120 120),Z1416,Z1416⟩,⟨(R u45 Z2331 45),Z5939,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z255,Z3764,(R (R (R Z7446 u16 16) u80 80) u108 108),Z255⟩,⟨Z991,Z4784,Z991,Z991⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z5358 u112 112),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2556 113),Z6238,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z382,Z4074,Z7664,Z382⟩,⟨Z1127,Z4924,Z1127,Z1127⟩,⟨Z1863,(R Z5520 u127 127),Z1863,Z1863⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R Z6466 u108 108),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z533,Z4320,Z533,Z533⟩,⟨Z1254,Z5057,Z1254,Z1254⟩,⟨Z2152,(R (R Z5675 u102 102) u112 112),Z2152,Z2152⟩,⟨Z3320,(R (R Z6789 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z139,Z3615,(R (R (R Z7296 u16 16) u80 80) u92 92),Z139⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4692 u127 127),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1475 29),(R Z5230 u112 112),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6014,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨Z285,Z3830,(R (R (R Z7470 u16 16) u80 80) u108 108),Z285⟩,⟨Z1007,(R Z4812 u127 127),Z1007,Z1007⟩,⟨Z1736,(R (R (R Z5408 u56 56) u112 112) u120 120),Z1736,Z1736⟩,⟨(R u113 Z2604 113),(R (R (R Z6307 u16 16) u80 80) u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4136,(R Z7797 u108 108),(R u1 Z414 1)⟩,⟨Z1149,(R (R Z4948 u56 56) u120 120),Z1149,Z1149⟩,⟨Z1940,(R (R Z5554 u102 102) u112 112),Z1940,Z1940⟩,⟨(R (R Z2969 u60 60) u62 62),(R Z6541 u108 108),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨Z557,Z4382,Z557,Z557⟩,⟨Z1318,Z5088,Z1318,Z1318⟩,⟨Z2189,(R (R Z5718 u96 96) u102 102),Z2189,Z2189⟩,⟨Z3359,Z6819,Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3375,(R Z6829 u92 92),(R u1 Z11 1)⟩,⟨Z564,(R (R Z4405 u56 56) u120 120),Z564,Z564⟩,⟨Z1328,Z5095,Z1328,Z1328⟩,⟨Z2199,(R Z5732 u96 96),Z2199,Z2199⟩⟩,⟨⟨Z152,Z3620,(R (R Z7305 u16 16) u80 80),Z152⟩,⟨Z883,(R (R Z4706 u112 112) u127 127),Z883,Z883⟩,⟨(R u93 Z1485 93),(R (R Z5243 u56 56) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2456 u64 64),Z6038,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R Z296 u102 102),Z3852,(R (R Z7479 u16 16) u80 80),(R Z296 u102 102)⟩,⟨Z1016,(R Z4817 u102 102),Z1016,Z1016⟩,⟨(R Z1761 u102 102),(R Z5420 u96 96),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2615 113),(R (R Z6317 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4156 u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1160,Z4959,Z1160,Z1160⟩,⟨Z1948,(R (R Z5568 u56 56) u120 120),Z1948,Z1948⟩,⟨(R u124 Z2975 124),Z6558,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3462,(R (R (R Z6935 u16 16) u80 80) u92 92),(R u65 Z34 65)⟩,⟨(R (R Z612 u80 80) u92 92),(R (R Z4456 u56 56) u120 120),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1360,(R (R Z5123 u56 56) u120 120),Z1360,Z1360⟩,⟨Z2247,(R (R (R Z5785 u56 56) u120 120) u127 127),Z2247,Z2247⟩⟩,⟨⟨Z178,Z3682,(R (R (R Z7412 u16 16) u80 80) u92 92),Z178⟩,⟨Z929,Z4744,Z929,Z929⟩,⟨(R u29 Z1508 29),(R (R Z5280 u102 102) u112 112),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2510 113),Z6106,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z331,(R (R Z3959 u56 56) u120 120),(R Z7547 u108 108),Z331⟩,⟨Z1042,(R (R Z4850 u96 96) u102 102),Z1042,Z1042⟩,⟨Z1821,Z5447,Z1821,Z1821⟩,⟨(R u124 Z2674 124),Z6354,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z492,(R Z4234 u112 112),Z492,Z492⟩,⟨Z1191,Z4995,Z1191,Z1191⟩,⟨(R u39 Z2031 39),(R (R (R Z5604 u56 56) u96 96) u120 120),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z3017,(R Z6642 u108 108),Z3017,Z3017⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3512,(R (R Z7070 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R Z692 u16 16),(R (R (R Z4539 u56 56) u96 96) u120 120),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1400,(R Z5158 u102 102),Z1400,Z1400⟩,⟨(R u109 Z2315 109),(R (R (R Z5853 u56 56) u112 112) u120 120),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z194,Z3737,(R (R Z7432 u16 16) u80 80),Z194⟩,⟨Z972,Z4768,Z972,Z972⟩,⟨(R u29 Z1568 29),Z5327,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2529 49),Z6178,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z360,(R (R Z4033 u56 56) u120 120),(R Z7635 u92 92),Z360⟩,⟨Z1111,Z4905,Z1111,Z1111⟩,⟨Z1837,(R (R Z5480 u102 102) u127 127),Z1837,Z1837⟩,⟨(R u126 Z2778 126),Z6418,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z511,(R Z4278 u102 102),Z511,Z511⟩,⟨Z1215,(R Z5023 u102 102),Z1215,Z1215⟩,⟨(R u45 Z2090 45),(R (R (R Z5649 u56 56) u120 120) u127 127),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6741 u108 108),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3575,(R (R Z7190 u16 16) u80 80),(R u1 Z104 1)⟩,⟨(R Z748 u16 16),Z4652,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1425,Z5198,Z1425,Z1425⟩,⟨(R u126 (R u109 Z2361 109) 126),(R (R Z5970 u16 16) u80 80),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z264,Z3794,(R (R (R Z7454 u16 16) u80 80) u108 108),Z264⟩,⟨Z996,Z4793,Z996,Z996⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5369 u56 56) u96 96) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2577 49),Z6258,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z391,(R Z4104 u112 112),(R (R Z7705 u92 92) u108 108),Z391⟩,⟨Z1134,Z4931,Z1134,Z1134⟩,⟨(R Z1869 u108 108),(R (R Z5528 u56 56) u120 120),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u49 Z2902 49),Z6482,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z543,Z4332,Z543,Z543⟩,⟨Z1278,(R Z5068 u112 112),Z1278,Z1278⟩,⟨Z2170,(R (R Z5689 u56 56) u120 120),Z2170,Z2170⟩,⟨Z3326,(R Z6799 u108 108),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3399,(R Z6836 u92 92),(R u65 Z21 65)⟩,⟨Z569,(R Z4418 u127 127),Z569,Z569⟩,⟨Z1341,(R Z5101 u127 127),Z1341,Z1341⟩,⟨Z2210,(R (R Z5738 u96 96) u112 112),Z2210,Z2210⟩⟩,⟨⟨Z162,Z3637,Z7341,Z162⟩,⟨Z905,(R (R (R Z4719 u56 56) u120 120) u127 127),Z905,Z905⟩,⟨(R u93 Z1490 93),(R Z5253 u112 112),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6054,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z300,Z3861,(R (R Z7486 u16 16) u80 80),Z300⟩,⟨Z1022,(R Z4825 u127 127),Z1022,Z1022⟩,⟨(R u39 Z1770 39),Z5425,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2644,(R (R (R Z6322 u16 16) u80 80) u108 108),Z2644,Z2644⟩⟩,⟨⟨Z459,(R (R Z4174 u56 56) u120 120),Z459,Z459⟩,⟨Z1167,Z4967,Z1167,Z1167⟩,⟨(R u39 Z1983 39),(R Z5576 u127 127),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u126 (R u124 Z2983 124) 126),Z6578,(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3488,(R (R Z6940 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R (R (R Z616 u80 80) u92 92) u108 108),(R Z4479 u102 102),(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨Z1368,Z5131,Z1368,Z1368⟩,⟨Z2255,(R (R Z5801 u102 102) u127 127),Z2255,Z2255⟩⟩,⟨⟨Z182,Z3710,(R (R (R Z7416 u16 16) u80 80) u108 108),Z182⟩,⟨Z933,Z4751,Z933,Z933⟩,⟨(R u93 Z1534 93),(R Z5297 u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2514 113),Z6122,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z343,Z3991,Z7572,Z343⟩,⟨(R u93 Z1077 93),(R Z4859 u102 102),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1825,(R (R Z5455 u96 96) u102 102),Z1825,Z1825⟩,⟨(R u113 Z2708 113),(R Z6374 u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z499,(R (R Z4240 u56 56) u120 120),Z499,Z499⟩,⟨Z1197,(R Z5001 u127 127),Z1197,Z1197⟩,⟨(R u39 Z2039 39),(R (R Z5613 u56 56) u120 120),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u124 Z3029 124),Z6662,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3533,(R (R Z7078 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z696,Z4564,Z696,Z696⟩,⟨(R Z1408 u92 92),Z5172,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2321 109),Z5883,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z218,Z3756,(R (R (R (R Z7437 u16 16) u80 80) u92 92) u108 108),Z218⟩,⟨Z983,Z4772,Z983,Z983⟩,⟨(R u93 Z1593 93),Z5334,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2549 113),Z6194,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z369,Z4052,(R Z7641 u92 92),Z369⟩,⟨Z1116,Z4909,Z1116,Z1116⟩,⟨Z1848,(R (R Z5495 u56 56) u120 120),Z1848,Z1848⟩,⟨Z2802,Z6434,Z2802,Z2802⟩⟩,⟨⟨Z518,(R Z4296 u112 112),Z518,Z518⟩,⟨Z1228,(R (R Z5038 u56 56) u120 120),Z1228,Z1228⟩,⟨(R u109 Z2121 109),(R (R Z5658 u96 96) u112 112),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z3232 u64 64),(R (R Z6780 u16 16) u80 80),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3589,(R (R Z7199 u16 16) u80 80),(R u65 Z118 65)⟩,⟨(R Z772 u80 80),(R (R Z4660 u56 56) u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1468 29),Z5208,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2383 45),(R Z5986 u92 92),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z269,Z3810,(R (R Z7459 u16 16) u80 80),Z269⟩,⟨Z1000,Z4800,Z1000,Z1000⟩,⟨Z1712,(R Z5383 u102 102),Z1712,Z1712⟩,⟨(R u49 Z2587 49),Z6278,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z400 u80 80),(R (R Z4108 u56 56) u120 120),Z7733,(R Z400 u80 80)⟩,⟨Z1142,Z4938,Z1142,Z1142⟩,⟨(R u45 (R u39 Z1886 39) 45),(R Z5536 u96 96),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u113 Z2921 113),(R Z6502 u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z547,Z4344,Z547,Z547⟩,⟨(R u93 Z1292 93),Z5074,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2182,(R (R (R Z5698 u56 56) u112 112) u120 120),Z2182,Z2182⟩,⟨Z3337,(R Z6807 u92 92),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3434,Z6857,(R u65 Z25 65)⟩,⟨Z579,(R Z4426 u96 96),Z579,Z579⟩,⟨Z1352,Z5108,Z1352,Z1352⟩,⟨Z2235,(R (R (R Z5746 u96 96) u112 112) u127 127),Z2235,Z2235⟩⟩,⟨⟨Z166,Z3644,(R (R Z7402 u16 16) u80 80),Z166⟩,⟨Z920,Z4735,Z920,Z920⟩,⟨(R u93 Z1496 93),(R (R Z5259 u96 96) u102 102),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2492 49),Z6070,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z314,Z3880,Z7495,Z314⟩,⟨Z1031,(R (R Z4834 u56 56) u120 120),Z1031,Z1031⟩,⟨Z1811,Z5433,Z1811,Z1811⟩,⟨(R Z2652 u60 60),(R (R Z6333 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z471,(R Z4188 u127 127),Z471,Z471⟩,⟨Z1177,(R (R Z4975 u56 56) u120 120),Z1177,Z1177⟩,⟨(R u39 Z1990 39),(R Z5587 u96 96),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u124 Z2988 124),Z6594,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3495,(R Z6960 u92 92),(R u1 Z42 1)⟩,⟨(R u45 (R u29 Z634 29) 45),(R (R Z4497 u56 56) u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1375,(R (R Z5139 u96 96) u102 102),Z1375,Z1375⟩,⟨(R Z2268 u60 60),(R (R (R (R Z5807 u56 56) u102 102) u112 112) u120 120),(R Z2268 u60 60),(R Z2268 u60 60)⟩⟩,⟨⟨Z186,Z3719,(R (R Z7421 u16 16) u80 80),Z186⟩,⟨Z957,Z4755,Z957,Z957⟩,⟨(R u29 Z1554 29),(R (R Z5306 u112 112) u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2519 113),Z6138,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z350 u103 103),Z4002,(R (R Z7581 u92 92) u108 108),(R Z350 u103 103)⟩,⟨Z1095,(R Z4869 u102 102),Z1095,Z1095⟩,⟨Z1829,(R (R Z5463 u96 96) u127 127),Z1829,Z1829⟩,⟨(R Z2731 u125 125),Z6386,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z503,Z4258,Z503,Z503⟩,⟨Z1201,(R Z5006 u96 96),Z1201,Z1201⟩,⟨(R (R (R (R Z2077 u102 102) u103 103) u112 112) u120 120),(R (R Z5624 u102 102) u127 127),(R (R (R (R Z2077 u102 102) u103 103) u112 112) u120 120),(R (R (R (R Z2077 u102 102) u103 103) u112 112) u120 120)⟩,⟨(R Z3051 u127 127),Z6694,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3546,Z7091,(R u1 Z89 1)⟩,⟨(R Z720 u80 80),(R Z4596 u102 102),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1412,(R Z5178 u112 112),Z1412,Z1412⟩,⟨(R (R u109 Z2328 109) u125 125),Z5919,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R u65 Z233 65),Z3761,(R (R (R Z7442 u16 16) u80 80) u92 92),(R u65 Z233 65)⟩,⟨Z988,Z4777,Z988,Z988⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5348 u56 56) u120 120),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2553 113),Z6210,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z378 u16 16),Z4068,Z7654,(R Z378 u16 16)⟩,⟨Z1121,(R (R Z4917 u56 56) u120 120),Z1121,Z1121⟩,⟨Z1856,Z5509,Z1856,Z1856⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z6454,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z525,Z4316,Z525,Z525⟩,⟨(R (R Z1251 u96 96) u120 120),(R Z5046 u127 127),(R (R Z1251 u96 96) u120 120),(R (R Z1251 u96 96) u120 120)⟩,⟨Z2145,(R Z5671 u127 127),Z2145,Z2145⟩,⟨Z3317,(R (R Z6784 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3596,(R Z7231 u108 108),(R u65 Z128 65)⟩,⟨Z830,(R (R Z4678 u56 56) u120 120),Z830,Z830⟩,⟨(R u29 Z1472 29),(R (R Z5218 u56 56) u120 120),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z6002 u108 108),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨Z276,Z3817,(R (R Z7465 u16 16) u80 80),Z276⟩,⟨Z1004,(R Z4804 u102 102),Z1004,Z1004⟩,⟨Z1733,(R Z5402 u127 127),Z1733,Z1733⟩,⟨(R u49 Z2591 49),(R (R Z6302 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z405 u80 80),Z4130,(R Z7751 u108 108),(R Z405 u80 80)⟩,⟨Z1146,(R Z4943 u102 102),Z1146,Z1146⟩,⟨Z1931,(R (R Z5547 u56 56) u120 120),Z1931,Z1931⟩,⟨Z2946,(R Z6522 u92 92),Z2946,Z2946⟩⟩,⟨⟨Z554,Z4370,Z554,Z554⟩,⟨Z1309,(R Z5083 u112 112),Z1309,Z1309⟩,⟨(R Z2186 u108 108),(R Z5710 u96 96),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3353,Z6812,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3455,(R (R Z6902 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R Z587 u16 16),Z4448,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1356 u92 92),(R Z5114 u127 127),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R Z2239 u108 108),(R Z5769 u112 112),(R Z2239 u108 108),(R Z2239 u108 108)⟩⟩,⟨⟨Z174,Z3672,(R (R Z7407 u16 16) u80 80),Z174⟩,⟨Z924,Z4739,Z924,Z924⟩,⟨(R u29 Z1502 29),(R (R (R Z5264 u56 56) u96 96) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2506 113),Z6086,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u39 Z320 39),Z3884,(R (R Z7515 u92 92) u108 108),(R u39 Z320 39)⟩,⟨Z1038,(R Z4840 u102 102),Z1038,Z1038⟩,⟨(R Z1817 u103 103),(R (R Z5439 u56 56) u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u124 Z2663 124),(R (R Z6341 u16 16) u80 80),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z486,Z4203,Z486,Z486⟩,⟨Z1182,(R (R Z4987 u56 56) u120 120),Z1182,Z1182⟩,⟨(R u39 Z1998 39),(R Z5597 u127 127),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2999,Z6614,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3501,(R Z7009 u108 108),(R u65 Z62 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R Z4528 u96 96),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1381,(R (R Z5147 u96 96) u127 127),Z1381,Z1381⟩,⟨(R u45 Z2300 45),(R Z5842 u127 127),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z190,Z3729,(R (R (R Z7427 u16 16) u80 80) u108 108),Z190⟩,⟨Z968,(R Z4759 u102 102),Z968,Z968⟩,⟨(R u29 Z1564 29),(R Z5316 u96 96),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2525 49),Z6154,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z354,(R Z4016 u102 102),(R Z7613 u108 108),Z354⟩,⟨Z1102,(R Z4888 u127 127),Z1102,Z1102⟩,⟨Z1833,(R Z5474 u102 102),Z1833,Z1833⟩,⟨(R Z2757 u56 56),Z6402,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z507,Z4265,Z507,Z507⟩,⟨Z1207,Z5014,Z1207,Z1207⟩,⟨(R (R (R Z2082 u102 102) u112 112) u120 120),(R Z5638 u112 112),(R (R (R Z2082 u102 102) u112 112) u120 120),(R (R (R Z2082 u102 102) u112 112) u120 120)⟩,⟨(R u128 (R u124 Z3089 124) 128),Z6723,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3559,(R Z7145 u108 108),(R u1 Z99 1)⟩,⟨Z741,(R (R (R Z4608 u56 56) u102 102) u120 120),Z741,Z741⟩,⟨Z1418,(R (R Z5186 u112 112) u127 127),Z1418,Z1418⟩,⟨(R u45 Z2333 45),Z5954,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z256,Z3765,(R (R Z7447 u16 16) u80 80),Z256⟩,⟨Z992,Z4785,Z992,Z992⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5359 u56 56) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2557 113),Z6242,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z383,(R Z4078 u96 96),(R Z7669 u108 108),Z383⟩,⟨Z1128,Z4925,Z1128,Z1128⟩,⟨(R Z1865 u108 108),(R Z5521 u96 96),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z6470,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z536,Z4322,Z536,Z536⟩,⟨(R u29 Z1255 29),Z5058,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2156,(R (R (R Z5676 u56 56) u102 102) u120 120),Z2156,Z2156⟩,⟨Z3321,(R (R Z6791 u16 16) u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z141,Z3616,(R (R Z7298 u16 16) u80 80),Z141⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4693 u56 56) u112 112) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1476 29),(R (R Z5231 u56 56) u120 120),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6018,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨Z287,Z3841,(R (R (R Z7471 u16 16) u80 80) u108 108),Z287⟩,⟨Z1008,Z4813,Z1008,Z1008⟩,⟨Z1737,(R (R Z5411 u112 112) u127 127),Z1737,Z1737⟩,⟨(R u113 Z2605 113),(R (R Z6309 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z429,Z4142,(R Z7798 u108 108),Z429⟩,⟨Z1152,(R Z4951 u127 127),Z1152,Z1152⟩,⟨Z1943,(R (R (R Z5555 u56 56) u102 102) u120 120),Z1943,Z1943⟩,⟨(R Z2970 u60 60),(R Z6542 u108 108),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z558,Z4384,Z558,Z558⟩,⟨Z1321,Z5089,Z1321,Z1321⟩,⟨Z2191,(R (R Z5719 u96 96) u102 102),Z2191,Z2191⟩,⟨Z3363,Z6820,Z3363,Z3363⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39718 ok39718)
