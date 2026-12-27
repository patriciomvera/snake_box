import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s38477 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1024097) (lf 138005084799024) (lf 57349)) (node (lf 990878240020267148) (lf 963869287243235380) (lf 1108004263508508704) (lf 990878240020267148)) (node (lf 1564851) (lf 783713201815928862) (lf 1564851) (lf 1564851)) (node (lf 14832738461) (lf 8265096208204882935862) (lf 14832738461) (lf 14832738461))) (node (node (lf 11342520453) (lf 3309861) (lf 828737101985218568) (lf 11342520453)) (node (lf 127004935774343) (lf 9297870665461944008728) (lf 9076770962947600744504) (lf 127004935774343)) (node (lf 14228750468) (lf 95668786495534) (lf 14228750468) (lf 14228750468)) (node (lf 16443547813) (lf 117656200593480) (lf 16443547813) (lf 16443547813))) (node (node (lf 14161207443) (lf 3490133) (lf 78068547059726) (lf 14161207443)) (node (lf 26941189316623) (lf 1008889885857742872) (lf 26941189316623) (lf 26941189316623)) (node (lf 12396716473473078771784) (lf 819749698637578284) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 1957999) (lf 1130531058946473992) (lf 1957999) (lf 1957999))) (node (node (lf 6715326495144419672198) (lf 963859940656201752) (lf 972859988789952534) (lf 6715326495144419672198)) (node (lf 1499191) (lf 9297942725255005323292) (lf 1499191) (lf 1499191)) (node (lf 53332287332377) (lf 8855401021365870575662) (lf 53332287332377) (lf 53332287332377)) (node (lf 1135041812513849524) (lf 828744803063103510) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 729663413244969092) (lf 3514795) (lf 1044949473161969744) (lf 729663413244969092)) (node (lf 999886538786652302) (lf 105564056043584) (lf 972867685371478052) (lf 999886538786652302)) (node (lf 8389107765) (lf 9297978755151535980574) (lf 8389107765) (lf 8389107765)) (node (lf 123160269340830) (lf 963875879145504832) (lf 123160269340830) (lf 123160269340830))) (node (node (lf 9887652997285959254020) (lf 3178801) (lf 8707800026287440527368) (lf 9887652997285959254020)) (node (lf 101716168319113) (lf 774702704026288152) (lf 8781713147352444665944) (lf 101716168319113)) (node (lf 5973286921) (lf 105564391145536) (lf 5973286921) (lf 5973286921)) (node (lf 16577781927) (lf 963882478899740748) (lf 16577781927) (lf 16577781927))) (node (node (lf 99516071190675) (lf 3375457) (lf 7969930266636251168782) (lf 99516071190675)) (node (lf 1071952929991475342) (lf 8265096191712208519192) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 64327403610133) (lf 9298077842039919706156) (lf 64327403610133) (lf 64327403610133)) (node (lf 62129856946281) (lf 936833944040112140) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 18143619751945) (lf 89620667678748) (lf 972859988790083606) (lf 18143619751945)) (node (lf 101717107859607) (lf 7896071240443822080028) (lf 101717107859607) (lf 101717107859607)) (node (lf 123159866687640) (lf 7822284277342989189172) (lf 123159866687640) (lf 123159866687640)) (node (lf 1112522164304265398) (lf 114357464334368) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1220741) (lf 3260685) (lf 1130533264412213352) (lf 1220741)) (node (lf 10625756967207516225560) (lf 123153758814243) (lf 8781623046772594769956) (lf 10625756967207516225560)) (node (lf 4362592303) (lf 86869874901022) (lf 4362592303) (lf 4362592303)) (node (lf 123709823844560) (lf 7896161332227578953792) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 1171471) (lf 3359035) (lf 9002677717688710758412) (lf 1171471)) (node (lf 15772000427) (lf 783709906502271000) (lf 15772000427) (lf 15772000427)) (node (lf 12249124497688531386380) (lf 1135019267558703180) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7315742763) (lf 138546921832526) (lf 7315742763) (lf 7315742763))) (node (node (lf 7822230218758660702340) (lf 3342703) (lf 828743699054985236) (lf 7822230218758660702340)) (node (lf 12282388627) (lf 7084261378811794538524) (lf 12282388627) (lf 12282388627)) (node (lf 16443416725) (lf 9297969756748374245422) (lf 16443416725) (lf 16443416725)) (node (lf 7584161841) (lf 747682759824424974) (lf 7584161841) (lf 7584161841))) (node (node (lf 101715094462601) (lf 100066833752118) (lf 747687700647411744) (lf 101715094462601)) (node (lf 4362543159) (lf 85770363322396) (lf 4362543159) (lf 4362543159)) (node (lf 1810635) (lf 98964502855732) (lf 1810635) (lf 1810635)) (node (lf 7852466233) (lf 1044925283906158628) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 10134610055) (lf 3440925) (lf 1130538762775740532) (lf 10134610055)) (node (lf 125905692565637) (lf 8855139800492854706200) (lf 1062963868517138480) (lf 125905692565637)) (node (lf 1581121) (lf 963857190132301854) (lf 1581121) (lf 1581121)) (node (lf 1089999768121016482) (lf 1008918473160097864) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 14026924173) (lf 3375437) (lf 8707800028486463782924) (lf 14026924173)) (node (lf 90673421238059478307651596) (lf 8264961083723387158552) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5436465167) (lf 1135039058768003184) (lf 5436465167) (lf 5436465167)) (node (lf 132507057873069) (lf 698134917183275016) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 87421443301523) (lf 3473791) (lf 1044916484390125588) (lf 87421443301523)) (node (lf 93091568025196665124454420) (lf 1134999475544096796) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1108004270019068054) (lf 864786794422992942) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16577880243) (lf 828743703551475732) (lf 16577880243) (lf 16577880243))) (node (node (lf 1286299) (lf 1080958479508570156) (lf 129749620228128) (lf 1286299)) (node (lf 106115288604825) (lf 864783498035593246) (lf 106115288604825) (lf 106115288604825)) (node (lf 8389402717) (lf 9298023804341949300790) (lf 8389402717) (lf 8389402717)) (node (lf 1139548161054572732) (lf 1130537658029604902) (lf 1139548161054572732) (lf 1139548161054572732))))) (node (node (node (node (lf 155659) (lf 8389402689) (lf 138005219033136) (lf 155659)) (node (lf 1302559) (lf 98966986276916) (lf 1108013059601661984) (lf 1302559)) (node (lf 1466539) (lf 783713205037154334) (lf 1466539) (lf 1466539)) (node (lf 6510338127) (lf 8855401025763917086774) (lf 6510338127) (lf 6510338127))) (node (node (lf 1138699) (lf 3260711) (lf 1062924286098145288) (lf 1138699)) (node (lf 127005875298439) (lf 864783497632940056) (lf 8707908152260916215888) (lf 127005875298439)) (node (lf 5839118409) (lf 819754099502661684) (lf 5839118409) (lf 5839118409)) (node (lf 860263) (lf 1135039055815114824) (lf 860263) (lf 860263))) (node (node (lf 29139004465171) (lf 3424599) (lf 738668407435853838) (lf 29139004465171)) (node (lf 61026049810447) (lf 918817892102406168) (lf 61026049810447) (lf 61026049810447)) (node (lf 16174948557) (lf 8265006130714777223212) (lf 16174948557) (lf 16174948557)) (node (lf 61030076637231) (lf 1098963530357309448) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 7896026205551489900678) (lf 89620399243288) (lf 738672805482364950) (lf 7896026205551489900678)) (node (lf 65424767508503) (lf 8855247889082935050268) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510288969) (lf 1008901982499110958) (lf 6510288969) (lf 6510288969)) (node (lf 8523800663) (lf 1044920335768289302) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 2483101701) (lf 3211529) (lf 1130534362313244752) (lf 2483101701)) (node (lf 18144022470681) (lf 1008918477656555596) (lf 7674674287159932289060) (lf 18144022470681)) (node (lf 12953559221) (lf 864777995108745246) (lf 12953559221) (lf 12953559221)) (node (lf 6510288977) (lf 105561572573248) (lf 6510288977) (lf 6510288977))) (node (node (lf 10537246859) (lf 3375413) (lf 8707836055084459556872) (lf 10537246859)) (node (lf 828755251310133384) (lf 9297933715856727310360) (lf 9076897081329353392216) (lf 828755251310133384)) (node (lf 57729796874249) (lf 1080969474960392256) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282160193960349040712) (lf 1080976069211586636) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 86321931657349) (lf 3162467) (lf 8781695092272004923406) (lf 86321931657349)) (node (lf 62125695688749) (lf 8265105198911463276568) (lf 62125695688749) (lf 62125695688749)) (node (lf 12544308438262711230484) (lf 8855401020266358947884) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 7584211049) (lf 1044920335097200652) (lf 7584211049) (lf 7584211049))) (node (node (lf 48929945329673) (lf 810737553727979550) (lf 7969930271034297679894) (lf 48929945329673)) (node (lf 135801968320663) (lf 85767142047772) (lf 135801968320663) (lf 135801968320663)) (node (lf 1007709) (lf 864790092957876276) (lf 1007709) (lf 1007709)) (node (lf 7986913337) (lf 129752774836256) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 1543577607) (lf 3326223) (lf 1130537662458789992) (lf 1543577607)) (node (lf 1368227) (lf 138549404876924) (lf 9003056033251550101540) (lf 1368227)) (node (lf 4228309023) (lf 918821193858514974) (lf 4228309023) (lf 4228309023)) (node (lf 876647) (lf 954868682575216704) (lf 876647) (lf 876647))) (node (node (lf 25840603750407) (lf 3506491) (lf 936825693675978764) (lf 25840603750407)) (node (lf 1417261) (lf 7527082313574408159256) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 138549740404814) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040943819) (lf 9298239993616737894484) (lf 16040943819) (lf 16040943819))) (node (node (lf 17044108140563) (lf 3187075) (lf 1071938082556870676) (lf 17044108140563)) (node (lf 1482805) (lf 7895918118056491204636) (lf 1482805) (lf 1482805)) (node (lf 6376071255) (lf 819750794927980590) (lf 6376071255) (lf 6376071255)) (node (lf 132507192107217) (lf 936833944174329870) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 119307280490633) (lf 117659019796566) (lf 972867685371379744) (lf 119307280490633)) (node (lf 3825639449) (lf 8855401011470265925660) (lf 3825639449) (lf 3825639449)) (node (lf 1827019) (lf 8855401024664405458996) (lf 1827019) (lf 1827019)) (node (lf 7047159865) (lf 91269867372582) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 1122313) (lf 3359007) (lf 7969660047360073564168) (lf 1122313)) (node (lf 8412526040113556504708) (lf 6346391613663047041048) (lf 1062968266563715120) (lf 8412526040113556504708)) (node (lf 4362543153) (lf 9298239963929923944478) (lf 4362543153) (lf 4362543153)) (node (lf 7047258149) (lf 117653516173384) (lf 7047258149) (lf 7047258149))) (node (node (lf 114358739894408) (lf 3490125) (lf 9076842996352382992396) (lf 114358739894408)) (node (lf 130303739125901) (lf 864774696171208728) (lf 130303739125901) (lf 130303739125901)) (node (lf 1712209) (lf 6715398563727063498796) (lf 1712209) (lf 1712209)) (node (lf 132507057823917) (lf 85221278220296) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 100615985504407) (lf 734173610880778264) (lf 9076626827968315326484) (lf 100615985504407)) (node (lf 103916265447589) (lf 6715389547731715719196) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332287348821) (lf 1135002771931070510) (lf 53332287348821) (lf 53332287348821)) (node (lf 8389566517) (lf 1062934734143586324) (lf 8389566517) (lf 8389566517))) (node (node (lf 1286173) (lf 819750800632234030) (lf 972878680487821344) (lf 1286173)) (node (lf 864792845495894168) (lf 1134999475678314526) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 6241820701) (lf 963870381587365942) (lf 6241820701) (lf 6241820701)) (node (lf 115457101795695841518534718) (lf 138001057775664) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1204357) (lf 7584096321) (lf 1062950677531951160) (lf 1204357)) (node (lf 86440483642843358226989070) (lf 1008906383028650038) (lf 747687701318516772) (lf 86440483642843358226989070)) (node (lf 2056363) (lf 8264952079822667284510) (lf 2056363) (lf 2056363)) (node (lf 8523604055) (lf 9298167919530025418806) (lf 8523604055) (lf 8523604055))) (node (node (lf 9597722763) (lf 3391789) (lf 9002749773083725561864) (lf 9597722763)) (node (lf 8486322021408760414342) (lf 1080956279747117080) (lf 8781713142954398154832) (lf 8486322021408760414342)) (node (lf 1468220762757857286) (lf 1008905283852566580) (lf 1468220762757857286) (lf 1468220762757857286)) (node (lf 974951) (lf 1080976068271784012) (lf 974951) (lf 974951))) (node (node (lf 29139004465157) (lf 3277145) (lf 8560027918612425900046) (lf 29139004465157)) (node (lf 91277957943850287122169870) (lf 9298077831044803428376) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12470512451469814947858) (lf 954857684640268332) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 132507192058031) (lf 698136016963354636) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 13745439023113) (lf 783715955829489692) (lf 8560027923010472411158) (lf 13745439023113)) (node (lf 65424633159703) (lf 7896026204447548293148) (lf 65424633159703) (lf 65424633159703)) (node (lf 103971162662587912732344344) (lf 7084369478396991160372) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 69826975031351) (lf 1130537656955863062) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 9463472261) (lf 3326217) (lf 1044953871208480856) (lf 9463472261)) (node (lf 53328528793625) (lf 1008922875703066708) (lf 7969930278730879074340) (lf 53328528793625)) (node (lf 12685058221) (lf 864777998329970718) (lf 12685058221) (lf 12685058221)) (node (lf 106389051217826615441096736) (lf 8265060184905422045248) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 10537246853) (lf 3506485) (lf 9003056017858387312648) (lf 10537246853)) (node (lf 1044936279962468488) (lf 7084333434206809341976) (lf 9076870068527682142312) (lf 1044936279962468488)) (node (lf 5302214667) (lf 116559507521608) (lf 5302214667) (lf 5302214667)) (node (lf 1080992019110461608) (lf 116556688949326) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 117108257235077) (lf 3211625) (lf 9076870019049658892302) (lf 117108257235077)) (node (lf 1369155862660497452) (lf 8855446045267516456984) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 16443416787) (lf 9298167914032467279916) (lf 16443416787) (lf 16443416787)) (node (lf 62129856716849) (lf 1130534357749841932) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 48932092911641) (lf 89620801503262) (lf 9002983967960930648086) (lf 48932092911641)) (node (lf 9076626847213796245654) (lf 1080949679992668188) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1007711) (lf 1080962874132201524) (lf 1007711) (lf 1007711)) (node (lf 7986815065) (lf 138005219033120) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 2617368583) (lf 3162391) (lf 1130537662727225452) (lf 2617368583)) (node (lf 10773132750418740527108) (lf 6641530511643681980440) (lf 828753594659766310) (lf 10773132750418740527108)) (node (lf 8523341855) (lf 86869874950174) (lf 8523341855) (lf 8523341855)) (node (lf 1990885) (lf 963875881829974080) (lf 1990885) (lf 1990885))) (node (node (lf 9961593105864873598982) (lf 3408193) (lf 7674584201973245181964) (lf 9961593105864873598982)) (node (lf 24741897609229) (lf 8855247886883911794712) (lf 24741897609229) (lf 24741897609229)) (node (lf 14832771277) (lf 1135023665605214292) (lf 14832771277) (lf 14832771277)) (node (lf 68727060930605) (lf 1008923972731666518) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 47830836371475) (lf 3441021) (lf 738671705970737172) (lf 47830836371475)) (node (lf 64324987412517) (lf 711654511487467548) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426781003799) (lf 9297978763947629002798) (lf 65426781003799) (lf 65426781003799)) (node (lf 1085498367919587536) (lf 1130531059349127182) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 972861642219094152) (lf 783720904101576748) (lf 1107975676205760544) (lf 972861642219094152)) (node (lf 101717107974313) (lf 9298167905236374257692) (lf 101717107974313) (lf 101717107974313)) (node (lf 2056403) (lf 1008905281033994292) (lf 2056403) (lf 2056403)) (node (lf 2072827) (lf 1130517866820010022) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1188989884648439812) (lf 3490079) (lf 9002677715489687502856) (lf 1188989884648439812)) (node (lf 10847144907794593103878) (lf 7084261376612771282968) (lf 1071984262045827120) (lf 10847144907794593103878)) (node (lf 106115624304824) (lf 864785697729937452) (lf 106115624304824) (lf 106115624304824)) (node (lf 15906709733) (lf 8456355912) (lf 15906709733) (lf 15906709733))) (node (node (lf 13959790728) (lf 3457359) (lf 666610812324053006) (lf 13959790728)) (node (lf 1062952877763674276) (lf 7896071238244798824472) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 53331750412361) (lf 810742495758942252) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104127590573) (lf 85221278351368) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 118209782161559) (lf 783709901133471768) (lf 9003074038853966594068) (lf 118209782161559)) (node (lf 103915996881045) (lf 7822194192156302082076) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332287348809) (lf 963865983540903982) (lf 53332287348809) (lf 53332287348809)) (node (lf 139104664576213) (lf 1130538756333289492) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 33537319477261) (lf 1135002774548742190) (lf 1107986671322202144) (lf 33537319477261)) (node (lf 1007667) (lf 7527046288075924013086) (lf 1007667) (lf 1007667)) (node (lf 15101305045) (lf 100064014434358) (lf 15101305045) (lf 15101305045)) (node (lf 8523849793) (lf 138003205521456) (lf 8523849793) (lf 8523849793))))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 1107986671658254392) (lf 1335431)) (node (lf 86441664369572064459407374) (lf 963875884313002048) (lf 8560036937906308562980) (lf 86441664369572064459407374)) (node (lf 4362575917) (lf 819741998432305182) (lf 4362575917) (lf 4362575917)) (node (lf 8523603999) (lf 1135007170112225334) (lf 8523603999) (lf 8523603999))) (node (node (lf 7453250302387237781643) (lf 3408175) (lf 1107960283043069960) (lf 7453250302387237781643)) (node (lf 128104447402149) (lf 6715389545532692463640) (lf 8707908156658962727000) (lf 128104447402149)) (node (lf 5973352521) (lf 963870387090407478) (lf 5973352521) (lf 5973352521)) (node (lf 16577798375) (lf 9298113888429124780108) (lf 16577798375) (lf 16577798375))) (node (node (lf 83418980840616371656237074) (lf 3473755) (lf 7969741115451901263886) (lf 83418980840616371656237074)) (node (lf 131404458746023) (lf 1080947480969461784) (lf 131404458746023) (lf 131404458746023)) (node (lf 14430134419) (lf 1135001672419442732) (lf 14430134419) (lf 14430134419)) (node (lf 131957436268718) (lf 738675560435449868) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 31338296188951) (lf 89620667236380) (lf 747680004737122326) (lf 31338296188951)) (node (lf 101717107957927) (lf 819740902544556060) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709622493337) (lf 8855256909476329340980) (lf 123709622493337) (lf 123709622493337)) (node (lf 135805928259766) (lf 10402267168) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 10000375941) (lf 3522827) (lf 1130534362850115672) (lf 10000375941)) (node (lf 53330676293661) (lf 1135024764781297750) (lf 9002947946860493013028) (lf 53330676293661)) (node (lf 16980091053) (lf 963857187447832606) (lf 16980091053) (lf 16980091053)) (node (lf 1013431976714764496) (lf 1008911876090347584) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 13758603405) (lf 3424567) (lf 9076861008551869251592) (lf 13758603405)) (node (lf 3154468875) (lf 7895990173451506008088) (lf 3154468875) (lf 3154468875)) (node (lf 1679437) (lf 138549740404808) (lf 1679437) (lf 1679437)) (node (lf 131957033566376) (lf 1135030259721961550) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 117110136348821) (lf 3244397) (lf 9002686729286012026900) (lf 117110136348821)) (node (lf 3691421747) (lf 1080947481909264408) (lf 3691421747) (lf 3691421747)) (node (lf 14564368533) (lf 1135001672554086444) (lf 14564368533) (lf 14564368533)) (node (lf 7584194641) (lf 698140415144149006) (lf 7584194641) (lf 7584194641))) (node (node (lf 84628054252200188107210760) (lf 89620801896478) (lf 9076861016248450646038) (lf 84628054252200188107210760)) (node (lf 35737953558581) (lf 8855355975473992138780) (lf 35737953558581) (lf 35737953558581)) (node (lf 679963) (lf 918833288486420532) (lf 679963) (lf 679963)) (node (lf 958553) (lf 936838892849070116) (lf 958553) (lf 958553)))) (node (node (node (lf 319495) (lf 3424537) (lf 1130538762238869612) (lf 319495)) (node (lf 95119098552453) (lf 7526974227183351070744) (lf 9076861025044543668262) (lf 95119098552453)) (node (lf 12819292335) (lf 9298113863140357341214) (lf 12819292335) (lf 12819292335)) (node (lf 1892515) (lf 9298239982621621616704) (lf 1892515) (lf 1892515))) (node (node (lf 11745222791) (lf 3227975) (lf 828739301008605196) (lf 11745222791)) (node (lf 59926672416781) (lf 819738699897421848) (lf 59926672416781) (lf 59926672416781)) (node (lf 15906480269) (lf 117659019493462) (lf 15906480269) (lf 15906480269)) (node (lf 110016382146554406048989228) (lf 9298240000213807661152) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 84022336846697872777953286) (lf 3359103) (lf 8707601874500905631764) (lf 84022336846697872777953286)) (node (lf 64324987297813) (lf 92369446305820) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804653084887) (lf 864786791201767470) (lf 135804653084887) (lf 135804653084887)) (node (lf 1990771) (lf 1130538755930636302) (lf 1990771) (lf 1990771))) (node (node (lf 1269787) (lf 94568939323436) (lf 101158828245024) (lf 1269787)) (node (lf 101717107875993) (lf 1134992876461064220) (lf 101717107875993) (lf 101717107875993)) (node (lf 9224371956932425629850) (lf 864791188845625398) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8389566573) (lf 1130531060959739942) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 10268778631) (lf 3178789) (lf 8707538817509052563464) (lf 10268778631)) (node (lf 96218610196615) (lf 7822131139562495524888) (lf 1099008059235991600) (lf 96218610196615)) (node (lf 12953551032) (lf 1008900885806055468) (lf 12953551032) (lf 12953551032)) (node (lf 16443613413) (lf 116556688949320) (lf 16443613413) (lf 16443613413))) (node (node (lf 10134659219) (lf 3342675) (lf 6051207674188580175886) (lf 10134659219)) (node (lf 1062952877763625100) (lf 864774699795087384) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 62128917192781) (lf 810742499382820908) (lf 62128917192781) (lf 62128917192781)) (node (lf 8855504637150434525356) (lf 936833943771676680) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 100615985488007) (lf 864780748853870616) (lf 738672804677025814) (lf 100615985488007)) (node (lf 9002857885867424759956) (lf 9297933718055750565916) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106505241) (lf 95665967972398) (lf 48934106505241) (lf 48934106505241)) (node (lf 139104664330421) (lf 1130494776001740822) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 85837127663781805736280084) (lf 98966985834548) (lf 1044953867785797664) (lf 85837127663781805736280084)) (node (lf 1548467) (lf 774706005782396958) (lf 1548467) (lf 1548467)) (node (lf 14832804045) (lf 963870381587415094) (lf 14832804045) (lf 14832804045)) (node (lf 8523751521) (lf 130852286480432) (lf 8523751521) (lf 8523751521)))))) (node (node (node (node (node (lf 90117) (lf 1024065) (lf 135247849455643) (lf 90117)) (node (lf 990895282651873428) (lf 1008905283517022260) (lf 1062977062656868384) (lf 990895282651873428)) (node (lf 1564843) (lf 8264925058224903012382) (lf 1564843) (lf 1564843)) (node (lf 16980353181) (lf 8855392018564662329398) (lf 16980353181) (lf 16980353181))) (node (node (lf 92919001325701) (lf 3162407) (lf 936823494652723208) (lf 92919001325701)) (node (lf 100617059360903) (lf 711652312464211992) (lf 9076861034940148318264) (lf 100617059360903)) (node (lf 15302492292) (lf 95668786544686) (lf 15302492292) (lf 15302492292)) (node (lf 1876133) (lf 1080987063388209224) (lf 1876133) (lf 1876133))) (node (node (lf 7748434236364146507923) (lf 3539285) (lf 1071934784021987342) (lf 7748434236364146507923)) (node (lf 61026184060967) (lf 1080947480969412632) (lf 61026184060967) (lf 61026184060967)) (node (lf 12396716473473078755400) (lf 864785691287486508) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 69826572574799) (lf 1062934733338279944) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7895918115861830975622) (lf 1008895936929988632) (lf 1062931982679539734) (lf 7895918115861830975622)) (node (lf 31339772796967) (lf 783712105525526556) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973385289) (lf 963865986225324078) (lf 5973385289) (lf 5973385289)) (node (lf 1103514964915290292) (lf 1130504671606538262) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 1089541) (lf 3547567) (lf 1130531063778312272) (lf 1089541)) (node (lf 999903581552459926) (lf 10939383880) (lf 1044925280483147812) (lf 999903581552459926)) (node (lf 4094009373) (lf 819742002056183838) (lf 4094009373) (lf 4094009373)) (node (lf 1843297) (lf 1008911876090298432) (lf 1843297) (lf 1843297))) (node (node (lf 9887797112474035109892) (lf 3211569) (lf 9002947931467330224136) (lf 9887797112474035109892)) (node (lf 128105521160357) (lf 7895981166252251250712) (lf 9003074076237361938520) (lf 128105521160357)) (node (lf 7047028745) (lf 918839888374759488) (lf 7047028745) (lf 7047028745)) (node (lf 1108016365787996326) (lf 8855446073854818779212) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 117108257235091) (lf 3408225) (lf 8560226076996030562318) (lf 117108257235091)) (node (lf 1071961176664260750) (lf 8855392002071987912728) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12544308438262711230546) (lf 1080958476085739564) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 7584211053) (lf 1130517865075179532) (lf 7584211053) (lf 7584211053))) (node (node (lf 31338296188949) (lf 92369916772382) (lf 1071939182068629526) (lf 31338296188949)) (node (lf 135802102669479) (lf 8265006121918684200988) (lf 135802102669479) (lf 135802102669479)) (node (lf 123159866671256) (lf 8265006135112823734324) (lf 123159866671256) (lf 123159866671256)) (node (lf 974965) (lf 138003205521440) (lf 974965) (lf 974965)))) (node (node (node (lf 1351813) (lf 3293453) (lf 1071984265065775208) (lf 1351813)) (node (lf 303139) (lf 123156242088032) (lf 9002983975657512042532) (lf 303139)) (node (lf 4362592287) (lf 8265060166213724373022) (lf 4362592287) (lf 4362592287)) (node (lf 843877) (lf 8265096213702441074752) (lf 843877) (lf 843877))) (node (node (lf 25840603750411) (lf 3391803) (lf 738667307118886924) (lf 25840603750411)) (node (lf 11745452171) (lf 6715425574329711493144) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939109294114947084) (lf 112161461354572) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040960235) (lf 8855401042256591503444) (lf 16040960235) (lf 16040960235))) (node (node (lf 7822230220957683957892) (lf 3482023) (lf 972858889278324756) (lf 7822230220957683957892)) (node (lf 16308953267) (lf 711654507863588892) (lf 16308953267) (lf 16308953267)) (node (lf 9003002018649834406036) (lf 810743598894448686) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129454063665) (lf 1130494775464869902) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 119307280507017) (lf 105564391891008) (lf 90163174998048) (lf 119307280507017)) (node (lf 3825655833) (lf 8265096193911231774748) (lf 3825655833) (lf 3825655833)) (node (lf 2056413) (lf 8265096207105371308084) (lf 2056413) (lf 2056413)) (node (lf 860249) (lf 1062939682415673380) (lf 860249) (lf 860249)))) (node (node (node (lf 11208351879) (lf 3473693) (lf 5534689829625983565832) (lf 11208351879)) (node (lf 6641602578041397330052) (lf 9297861658262689251352) (lf 1071971067906097200) (lf 6641602578041397330052)) (node (lf 35738221944865) (lf 8855446048566051340318) (lf 35738221944865) (lf 35738221944865)) (node (lf 1876069) (lf 1080976068271767624) (lf 1876069) (lf 1876069))) (node (node (lf 14026924169) (lf 3391821) (lf 8781587004781436207116) (lf 14026924169)) (node (lf 90673421238057828838834188) (lf 8855256894083166552088) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 61028331806735) (lf 131952670654576) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104127639757) (lf 698136016694919176) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 100615582834835) (lf 3506559) (lf 1062930883168043028) (lf 100615582834835)) (node (lf 93091568025198314593222676) (lf 92369446748188) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1108007568621101206) (lf 963865983540854830) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 2007157) (lf 936833944576983060) (lf 2007157) (lf 2007157))) (node (node (lf 1302683) (lf 1135001675037114412) (lf 130849266073632) (lf 1302683)) (node (lf 864792845495992488) (lf 92369580523550) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 6510321693) (lf 864791192469504054) (lf 6510321693) (lf 6510321693)) (node (lf 1139548160517701820) (lf 1130538757541249062) (lf 1139548160517701820) (lf 1139548160517701820))))) (node (node (node (node (lf 9518673074317735018500) (lf 925793) (lf 1130517868027969592) (lf 9518673074317735018500)) (node (lf 18144022421519) (lf 864791194952532022) (lf 1108015258624950304) (lf 18144022421519)) (node (lf 1466523) (lf 810734799177547806) (lf 1466523) (lf 1466523)) (node (lf 8523620447) (lf 9298122883533751631926) (lf 8523620447) (lf 8523620447))) (node (node (lf 1006739467) (lf 3309863) (lf 1098953083653980168) (lf 1006739467)) (node (lf 6715398561535624495238) (lf 92369177870360) (lf 8781695128555888640080) (lf 6715398561535624495238)) (node (lf 6912860233) (lf 864790095776448564) (lf 6912860233) (lf 6912860233)) (node (lf 7047274535) (lf 131949851967560) (lf 7047274535) (lf 7047274535))) (node (node (lf 29139004497941) (lf 3490135) (lf 6789140487533087719438) (lf 29139004497941)) (node (lf 34637770711055) (lf 7896125281440327368728) (lf 34637770711055) (lf 34637770711055)) (node (lf 16175079633) (lf 8855301941074556616748) (lf 16175079633) (lf 16175079633)) (node (lf 69826438094895) (lf 1130537656016338952) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 7896026205551422750854) (lf 734173611149213724) (lf 6789140491931134230550) (lf 7896026205551422750854)) (node (lf 30239992635415) (lf 9297969746852769595420) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287234073) (lf 9298239972726016966702) (lf 53332287234073) (lf 53332287234073)) (node (lf 8523800631) (lf 1130531059885998102) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1409392645) (lf 3227913) (lf 1098992668690514000) (lf 1409392645)) (node (lf 35736342749213) (lf 112161125810252) (lf 7969822192339821985828) (lf 35736342749213)) (node (lf 12953559213) (lf 7896071241543333707806) (lf 12953559213) (lf 12953559213)) (node (lf 53332287299617) (lf 918839882334961728) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 11610988683) (lf 3391797) (lf 9076770936559321677832) (lf 11610988683)) (node (lf 1044936279962468516) (lf 774702707247513624) (lf 8781713156148537688168) (lf 1044936279962468516)) (node (lf 1663051) (lf 1135012670488936512) (lf 1663051) (lf 1663051)) (node (lf 132506789404841) (lf 1135019264740130892) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 99516339658901) (lf 3195235) (lf 9076842997451894620174) (lf 99516339658901)) (node (lf 62126769446959) (lf 8855401009271242670104) (lf 62126769446959) (lf 62126769446959)) (node (lf 14564368595) (lf 9298122878036193493036) (lf 14564368595) (lf 14564368595)) (node (lf 62129856913489) (lf 1130531059214909452) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 48932092846101) (lf 819744752982736926) (lf 8560226081394077073430) (lf 48932092846101)) (node (lf 7010591510958326464662) (lf 954848888547246108) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761883) (lf 918833285130944564) (lf 761883) (lf 761883)) (node (lf 974953) (lf 135247849324571) (lf 974953) (lf 974953)))) (node (node (node (lf 2617319431) (lf 3424531) (lf 1130538761970434152) (lf 2617319431)) (node (lf 1400995) (lf 5829873772398985314328) (lf 9003074047650059616292) (lf 1400995)) (node (lf 8523341879) (lf 1008893184392675358) (lf 8523341879) (lf 8523341879)) (node (lf 13060808272824844976162) (lf 8265105220901695832128) (lf 13060808272824844976162) (lf 13060808272824844976162))) (node (node (lf 43433863667727) (lf 3522875) (lf 1062926485121400844) (lf 43433863667727)) (node (lf 26941055131685) (lf 810731501045317656) (lf 26941055131685) (lf 26941055131685)) (node (lf 15906480331) (lf 11275321422) (lf 15906480331) (lf 15906480331)) (node (lf 9224444023324234301610) (lf 1080980467258097748) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 30238650343447) (lf 3219847) (lf 1098959680723746836) (lf 30238650343447)) (node (lf 31339638579237) (lf 8264852999531353325596) (lf 31339638579237) (lf 31339638579237)) (node (lf 7986683991) (lf 7896026214343152943150) (lf 7986683991) (lf 7986683991)) (node (lf 132507192074449) (lf 1130517865209397262) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 119309428007061) (lf 123156577935456) (lf 1044925280483049504) (lf 119309428007061)) (node (lf 4362543129) (lf 9298122869240100470812) (lf 4362543129) (lf 4362543129)) (node (lf 2056415) (lf 963869284760207412) (lf 2056415) (lf 2056415)) (node (lf 1024123) (lf 137999849750566) (lf 1024123) (lf 1024123)))) (node (node (node (lf 40133852209157) (lf 3408159) (lf 8559955857719852957704) (lf 40133852209157)) (node (lf 1368103) (lf 6420178589958019465240) (lf 1071975465952673840) (lf 1368103)) (node (lf 4362543137) (lf 1080950780444147742) (lf 4362543137) (lf 4362543137)) (node (lf 7852630117) (lf 123151745400904) (lf 7852630117) (lf 7852630117))) (node (node (lf 114358739894408) (lf 3539277) (lf 9003074034455920082956) (lf 114358739894408)) (node (lf 103915460010125) (lf 7527136356769936703512) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535523156041) (lf 7084333445201925619756) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104396091597) (lf 738675560167014408) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 118208171548823) (lf 92369177567256) (lf 9076734914359372414996) (lf 118208171548823)) (node (lf 101716973625493) (lf 7084324429206577840156) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106603593) (lf 95665967923246) (lf 48934106603593) (lf 48934106603593)) (node (lf 7852564533) (lf 1130534358286712852) (lf 7852564533) (lf 7852564533))) (node (node (lf 18143888187405) (lf 864786796906020910) (lf 1062950674377408544) (lf 18143888187405)) (node (lf 864792845361676440) (lf 92369580965918) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 8389369933) (lf 1008906378532159542) (lf 8389369933) (lf 8389369933)) (node (lf 1040509) (lf 114359611818032) (lf 1040509) (lf 1040509))))) (node (node (node (node (lf 1335429) (lf 3162371) (lf 1130533261190987832) (lf 1335429)) (node (lf 86441664234464075638292494) (lf 1135007172595253302) (lf 6789149506826970382372) (lf 86441664234464075638292494)) (node (lf 9224227824150015983770) (lf 8855247890182446678046) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6376054815) (lf 1008906380545622070) (lf 6376054815) (lf 6376054815))) (node (node (lf 11476770955) (lf 3457325) (lf 972852292208689160) (lf 11476770955)) (node (lf 8486322024707295297670) (lf 1134999475275661336) (lf 9076861048134287851600) (lf 8486322024707295297670)) (node (lf 1468229558850879494) (lf 1135006073419169844) (lf 1468229558850879494) (lf 1468229558850879494)) (node (lf 7986798631) (lf 112158642389068) (lf 7986798631) (lf 7986798631))) (node (node (lf 46732801187861) (lf 3359067) (lf 8781388847497343172622) (lf 46732801187861)) (node (lf 91277957943849737030778894) (lf 918817895323631640) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14430150867) (lf 963864884029227052) (lf 14430150867) (lf 14430150867)) (node (lf 131957436268774) (lf 698139315498287116) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 31337759301653) (lf 810737553593761820) (lf 8707601875600417259542) (lf 31337759301653)) (node (lf 93694038668630720082395158) (lf 8264961085922410414108) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123709622509781) (lf 819754093060210740) (lf 123709622509781) (lf 123709622509781)) (node (lf 135805995245751) (lf 1130538756467507222) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 10000343173) (lf 3391755) (lf 1130531064315183192) (lf 10000343173)) (node (lf 53330676293663) (lf 1135023665269669972) (lf 8560226089090658467876) (lf 53330676293663)) (node (lf 12685058205) (lf 918821190503039006) (lf 12685058205) (lf 12685058205)) (node (lf 123710025179345) (lf 8855355995265201438784) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 11610988677) (lf 3522869) (lf 9076842994153359736840) (lf 11610988677)) (node (lf 1044936279962452104) (lf 783709902878392344) (lf 9076897090125446414440) (lf 1044936279962452104)) (node (lf 15772262603) (lf 117659019165768) (lf 15772262603) (lf 15772262603)) (node (lf 1080992019110461608) (lf 1080981565829988430) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 117110136316053) (lf 3309929) (lf 675621310113693716) (lf 117110136316053)) (node (lf 1369155863667154990) (lf 9298167903037351002136) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 14295916693) (lf 1008900882987483180) (lf 14295916693) (lf 14295916693)) (node (lf 7584194665) (lf 1098963530625744908) (lf 7584194665) (lf 7584194665))) (node (node (lf 48932092846089) (lf 1008895937332641822) (lf 9076770944255903072278) (lf 48932092846089)) (node (lf 9076653869361651826838) (lf 1134992876326420508) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778267) (lf 1135006070465953844) (lf 778267) (lf 778267)) (node (lf 7986815033) (lf 90170355744804) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 122887) (lf 3277079) (lf 1108015258624950299) (lf 122887)) (node (lf 10773348923200854310916) (lf 6715317487938654404632) (lf 972868784883105830) (lf 10773348923200854310916)) (node (lf 12953575607) (lf 7896161313535881281566) (lf 12953575607) (lf 12953575607)) (node (lf 1876131) (lf 8855446067257749012544) (lf 1876131) (lf 1876131))) (node (node (lf 10671480971) (lf 3547567) (lf 7969732107153134878732) (lf 10671480971)) (node (lf 33538393350181) (lf 9297969744653746339864) (lf 33538393350181) (lf 33538393350181)) (node (lf 15906513101) (lf 1008923975550238806) (lf 15906513101) (lf 15906513101)) (node (lf 62129722466349) (lf 9298239994716249522262) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 47832446984211) (lf 3473789) (lf 7674584206371291693076) (lf 47832446984211)) (node (lf 31339638464533) (lf 774711505353801756) (lf 31339638464533) (lf 31339638464533)) (node (lf 7986667543) (lf 819750798149206062) (lf 7986667543) (lf 7986667543)) (node (lf 132507124990160) (lf 1062934733740933134) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 972878684850667668) (lf 810742501865848876) (lf 91262686642208) (lf 972878684850667668)) (node (lf 101717107974297) (lf 1008892086894460956) (lf 101717107974297) (lf 101717107974297)) (node (lf 1728667) (lf 9298239976024551850036) (lf 1728667) (lf 1728667)) (node (lf 2056435) (lf 972868789379727398) (lf 2056435) (lf 2056435)))) (node (node (node (lf 9740205143286557491204) (lf 3522847) (lf 675614713043927048) (lf 9740205143286557491204)) (node (lf 10847144912192639614982) (lf 711652308840333336) (lf 1099005860212703280) (lf 10847144912192639614982)) (node (lf 106115624304824) (lf 94569274867756) (lf 106115624304824) (lf 106115624304824)) (node (lf 16443580645) (lf 1008922871206674504) (lf 16443580645) (lf 16443580645))) (node (node (lf 1204243) (lf 3539279) (lf 6051198666989325418510) (lf 1204243)) (node (lf 1062944631225090188) (lf 8265006119719660945432) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62127843434569) (lf 7527082324569524437036) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104127393965) (lf 137997836484616) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 100615985488019) (lf 783715955561054232) (lf 9076861015148939018260) (lf 100615985488019)) (node (lf 134702322458773) (lf 7895981168451274506268) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510288983) (lf 1008901980485697582) (lf 6510288983) (lf 6510288983)) (node (lf 139104664576181) (lf 82471626735638) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 51129505521677) (lf 95668451393582) (lf 972891874627551264) (lf 51129505521677)) (node (lf 1007659) (lf 8264916051025648255006) (lf 1007659) (lf 1007659)) (node (lf 15101305037) (lf 8265060179407863906358) (lf 15101305037) (lf 15101305037)) (node (lf 1040497) (lf 127553751547952) (lf 1040497) (lf 1040497))))) (node (node (node (node (lf 1204363) (lf 3326211) (lf 1130538758749208632) (lf 1204363)) (node (lf 105014031999119) (lf 1008911880586788928) (lf 9002758795676143108132) (lf 105014031999119)) (node (lf 4362575901) (lf 7896026205547059920926) (lf 4362575901) (lf 4362575901)) (node (lf 15101321431) (lf 918839882200711232) (lf 15101321431) (lf 15101321431))) (node (node (lf 1155085) (lf 3457327) (lf 7969822176946659196936) (lf 1155085)) (node (lf 101716168335497) (lf 7084324427007554584600) (lf 8781695132953935151192) (lf 101716168335497)) (node (lf 7047094345) (lf 1008906383364194358) (lf 7047094345) (lf 7047094345)) (node (lf 15638257831) (lf 954875279644983372) (lf 15638257831) (lf 15638257831))) (node (node (lf 83418980840614172431630340) (lf 3490139) (lf 972855590743572494) (lf 83418980840614172431630340)) (node (lf 131403384938639) (lf 1134990677303214104) (lf 131403384938639) (lf 131403384938639)) (node (lf 1089988771796639890) (lf 94566456295468) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 131957436235950) (lf 747682759690207244) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 48930482233367) (lf 1008895937198424092) (lf 6789149499130388987926) (lf 48930482233367)) (node (lf 135802102669491) (lf 864776895194464284) (lf 135802102669491) (lf 135802102669491)) (node (lf 123159866687700) (lf 819754096684089396) (lf 123159866687700) (lf 123159866687700)) (node (lf 135805928128694) (lf 101163324604448) (lf 135805928128694) (lf 135805928128694)))) (node (node (node (lf 11074117765) (lf 3178765) (lf 1108004263508508699) (lf 11074117765)) (node (lf 53330676293657) (lf 117658683949142) (lf 9076734923155465437220) (lf 53330676293657)) (node (lf 16980091037) (lf 1008893184392626206) (lf 16980091037) (lf 16980091037)) (node (lf 123709958095064) (lf 1080969471202017344) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 13758734477) (lf 3506487) (lf 9076870015751124008968) (lf 13758734477)) (node (lf 7181033515) (lf 8264925054926368129048) (lf 7181033515) (lf 7181033515)) (node (lf 59928820162573) (lf 11275321416) (lf 59928820162573) (lf 59928820162573)) (node (lf 1925227) (lf 123153758814286) (lf 1925227) (lf 1925227))) (node (node (lf 6641530511650192507012) (lf 3162479) (lf 738671705165398036) (lf 6641530511650192507012)) (node (lf 3691405331) (lf 1134990677437808664) (lf 3691405331) (lf 3691405331)) (node (lf 134704738771093) (lf 7084360467899201519662) (lf 134704738771093) (lf 134704738771093)) (node (lf 7584194609) (lf 1130485979371716622) (lf 7584194609) (lf 7584194609))) (node (node (lf 84628054252200188107194376) (lf 94569275613228) (lf 9003083047152732979222) (lf 84628054252200188107194376)) (node (lf 31339772813337) (lf 9298077833243826683932) (lf 31339772813337) (lf 31339772813337)) (node (lf 104576584825608356753915930) (lf 1008905279020580916) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 958521) (lf 936838890701586468) (lf 958521) (lf 958521)))) (node (node (node (lf 9597689991) (lf 3490073) (lf 1130537662861443182) (lf 9597689991)) (node (lf 125905692598437) (lf 702645109988229144) (lf 1062950674377408560) (lf 125905692598437)) (node (lf 12819292319) (lf 954849990877544478) (lf 12819292319) (lf 12819292319)) (node (lf 1990891) (lf 1080969472141819968) (lf 1990891) (lf 1990891))) (node (node (lf 11745353871) (lf 3260743) (lf 936825693676109836) (lf 11745353871)) (node (lf 59926403915789) (lf 7527091320773662916632) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854109071898132620) (lf 1080987067146436704) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 110016824881924623630434348) (lf 1080987064327864416) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 84023517438318590189256710) (lf 3383707) (lf 9002749779680795328532) (lf 84023517438318590189256710)) (node (lf 93089501971846011145191444) (lf 963862689703706652) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 135804250415255) (lf 8265006131814288850990) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577896691) (lf 738675560972320788) (lf 16577896691) (lf 16577896691))) (node (node (lf 237595) (lf 94568939372588) (lf 114354578391072) (lf 237595)) (node (lf 106115288703145) (lf 774711505488019486) (lf 106115288703145) (lf 106115288703145)) (node (lf 1810525) (lf 7896071254737473241142) (lf 1810525) (lf 1810525)) (node (lf 114852565098911132447113276) (lf 1062940781927301158) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 11342520455) (lf 3195173) (lf 9002686722688942260232) (lf 11342520455)) (node (lf 127005338443943) (lf 7895918115857467949080) (lf 1108015258624950320) (lf 127005338443943)) (node (lf 15369674957) (lf 1080958479844114476) (lf 15369674957) (lf 15369674957)) (node (lf 1941733) (lf 1008923970718318664) (lf 1941733) (lf 1941733))) (node (node (lf 12013707411) (lf 3375445) (lf 9076473702282449567758) (lf 12013707411)) (node (lf 1433647) (lf 83568118792216) (lf 1433647) (lf 1433647)) (node (lf 12396644407632502292552) (lf 7084369473998944649260) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 9298240007368015970476) (lf 972862740790706184) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 118208171532423) (lf 89620398800920) (lf 747680004065984534) (lf 118208171532423)) (node (lf 9002839869819446395028) (lf 774704906270769180) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5973401625) (lf 8265096203806836424750) (lf 5973401625) (lf 5973401625)) (node (lf 134705544077493) (lf 85222217875478) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 85837127663781805736280076) (lf 918833290969448500) (lf 1062968266563715104) (lf 85837127663781805736280076)) (node (lf 1548459) (lf 6641611579735509680158) (lf 1548459) (lf 1548459)) (node (lf 16980353237) (lf 1008906378532208694) (lf 16980353237) (lf 16980353237)) (node (lf 8523751489) (lf 130850138996784) (lf 8523751489) (lf 8523751489)))))) (node (node (node (node (node (lf 155653) (lf 8389533793) (lf 135250333057072) (lf 155653)) (node (lf 990895282651873420) (lf 1080962877555081268) (lf 1071984262045827104) (lf 990895282651873420)) (node (lf 1564827) (lf 8855220868584682405918) (lf 1564827) (lf 1564827)) (node (lf 1826911) (lf 954863185017077814) (lf 1826911) (lf 1826911))) (node (node (lf 11342651529) (lf 3211559) (lf 972852292208558088) (lf 11342651529)) (node (lf 127005875364007) (lf 783718704340123672) (lf 8560262142076933308496) (lf 127005875364007)) (node (lf 15302557828) (lf 963865989043896366) (lf 15302557828) (lf 15302557828)) (node (lf 1892455) (lf 1135030259721961544) (lf 1892455) (lf 1892455))) (node (node (lf 1220629) (lf 3359063) (lf 1107963581577822222) (lf 1220629)) (node (lf 61026184060943) (lf 1134990677303164952) (lf 61026184060943) (lf 61026184060943)) (node (lf 132506252353741) (lf 7527136367765052981292) (lf 132506252353741) (lf 132506252353741)) (node (lf 69826572574767) (lf 1071941932593037320) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7896026205551489900690) (lf 1080953530968047640) (lf 1107967979624333334) (lf 7896026205551489900690)) (node (lf 31339772698647) (lf 810733699665920028) (lf 31339772698647) (lf 31339772698647)) (node (lf 48933972287513) (lf 8855446057362144362542) (lf 48933972287513) (lf 48933972287513)) (node (lf 1135041811574325428) (lf 936833944711200790) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 872488965) (lf 3383707) (lf 1062963871671484496) (lf 872488965)) (node (lf 999903581552459918) (lf 123156241842248) (lf 1062939679261065252) (lf 999903581552459918)) (node (lf 8389107757) (lf 864777994706092062) (lf 8389107757) (lf 8389107757)) (node (lf 6510321753) (lf 1080969471201968192) (lf 6510321753) (lf 6510321753))) (node (node (lf 9887797121270128132100) (lf 3244337) (lf 9076734907762302648328) (lf 9887797121270128132100)) (node (lf 128104447385737) (lf 8264916047727113371672) (lf 9076861052532334362712) (lf 128104447385737)) (node (lf 57730333810761) (lf 954868685393788992) (lf 57730333810761) (lf 57730333810761)) (node (lf 1908841) (lf 1008918475173527628) (lf 1908841) (lf 1908841))) (node (node (lf 99516339626131) (lf 3473761) (lf 8560262105793049591822) (lf 99516339626131)) (node (lf 1071961176664227982) (lf 9298113859841822457880) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102762974726248130400632852) (lf 8265096202707324796972) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856946257) (lf 972862741059141644) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 48930482233365) (lf 774708756708950046) (lf 1107967979624464406) (lf 48930482233365)) (node (lf 135802102669463) (lf 8855301932278463594524) (lf 135802102669463) (lf 135802102669463)) (node (lf 761939) (lf 8855301945472603127860) (lf 761939) (lf 761939)) (node (lf 7986913385) (lf 127553751547936) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 1105927) (lf 3162383) (lf 1130534363923857512) (lf 1105927)) (node (lf 319523) (lf 1135039058432458864) (lf 9076770951952484466724) (lf 319523)) (node (lf 8523358271) (lf 8855355976573503766558) (lf 8523358271) (lf 8523358271)) (node (lf 876645) (lf 8855392024062220468288) (lf 876645) (lf 876645))) (node (node (lf 43432789794827) (lf 3440955) (lf 76969035431948) (lf 43432789794827)) (node (lf 15772016811) (lf 7084360455804573614104) (lf 15772016811) (lf 15772016811)) (node (lf 12249124504285802504204) (lf 123156577386574) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 15906726091) (lf 9298167936022699835476) (lf 15906726091) (lf 15906726091))) (node (node (lf 7822230220957885309060) (lf 3252619) (lf 1044916484389994516) (lf 7822230220957885309060)) (node (lf 16308920467) (lf 7526983236581629083676) (lf 16308920467) (lf 16308920467)) (node (lf 1761367) (lf 7084369475098456277038) (lf 1761367) (lf 1761367)) (node (lf 7583965233) (lf 85221681004558) (lf 7583965233) (lf 7583965233))) (node (node (lf 119309428007063) (lf 112161461657676) (lf 828752495148040224) (lf 119309428007063)) (node (lf 35737953542169) (lf 8855392004271011168284) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810587) (lf 954862085505450036) (lf 1810587) (lf 1810587)) (node (lf 860217) (lf 1071946881670430756) (lf 860217) (lf 860217)))) (node (node (node (lf 11208417415) (lf 3490077) (lf 666607513789169672) (lf 11208417415)) (node (lf 8412490009117514285188) (lf 702645113209454616) (lf 1098992666072973360) (lf 8412490009117514285188)) (node (lf 4362575921) (lf 9298167906335885885470) (lf 4362575921) (lf 4362575921)) (node (lf 7315726437) (lf 1135019264605519944) (lf 7315726437) (lf 7315726437))) (node (node (lf 14026907785) (lf 3440973) (lf 9002947933666353479692) (lf 14026907785)) (node (lf 95119232770189) (lf 9297978751853001097240) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731087) (lf 138549740421244) (lf 7449731087) (lf 7449731087)) (node (lf 139104127639725) (lf 698139315229851656) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 118207768879251) (lf 3539327) (lf 1098959680723877908) (lf 118207768879251)) (node (lf 101716973740197) (lf 6420241642551826022428) (lf 101716973740197) (lf 101716973740197)) (node (lf 1108007568553951382) (lf 1008901980485648430) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7852679221) (lf 1044920335634071572) (lf 7852679221) (lf 7852679221))) (node (node (lf 1269907) (lf 94568939765804) (lf 134148203610144) (lf 1269907)) (node (lf 864792845495992472) (lf 1008898686111711262) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6241820749) (lf 918834384642572342) (lf 6241820749) (lf 6241820749)) (node (lf 9335178535360133824700) (lf 101165472088112) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1106053) (lf 925761) (lf 1130522266074546232) (lf 1106053)) (node (lf 34636696838159) (lf 100066497511478) (lf 1108016358136594464) (lf 34636696838159)) (node (lf 2056371) (lf 810734799580200990) (lf 2056371) (lf 2056371)) (node (lf 6510338079) (lf 963870384271835190) (lf 6510338079) (lf 6510338079))) (node (node (lf 5033271307) (lf 3326247) (lf 1107960283042938888) (lf 5033271307)) (node (lf 8486322024707362447522) (lf 92369177919512) (lf 9003056057440805912656) (lf 8486322024707362447522)) (node (lf 5302198279) (lf 98967321378868) (lf 5302198279) (lf 5302198279)) (node (lf 909415) (lf 138546921832520) (lf 909415) (lf 909415))) (node (node (lf 46731190542357) (lf 3539287) (lf 7674584203072756809742) (lf 46731190542357)) (node (lf 61026049777679) (lf 8265060162915189489688) (lf 61026049777679) (lf 61026049777679)) (node (lf 1728595) (lf 864785694911365164) (lf 1728595) (lf 1728595)) (node (lf 110620845065368920025317422) (lf 1107970729612066824) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1253401) (lf 92369916755996) (lf 7674584207470803320854) (lf 1253401)) (node (lf 65424633258023) (lf 810733703289798684) (lf 65424633258023) (lf 65424633258023)) (node (lf 6510288921) (lf 1080959576537169966) (lf 6510288921) (lf 6510288921)) (node (lf 7986667575) (lf 1062934734277804054) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 2483134469) (lf 3260681) (lf 1130537660848177232) (lf 2483134469)) (node (lf 53328528793629) (lf 131952334995534) (lf 8560118002699601379364) (lf 53328528793629)) (node (lf 12953559197) (lf 8265006123018195828766) (lf 12953559197) (lf 12953559197)) (node (lf 6510288929) (lf 7822338327135587500096) (lf 6510288929) (lf 6510288929))) (node (node (lf 13758472331) (lf 3424565) (lf 8707908112678497615880) (lf 13758472331)) (node (lf 1044928033423917192) (lf 6641611576436974796824) (lf 9076861061328427384936) (lf 1044928033423917192)) (node (lf 5302231115) (lf 105564391587904) (lf 5302231115) (lf 5302231115)) (node (lf 132506789388457) (lf 1008922871206674510) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 117108525703317) (lf 3342691) (lf 8781713106670514438158) (lf 117108525703317)) (node (lf 62126769446957) (lf 9298122867041077215256) (lf 62126769446957) (lf 62126769446957)) (node (lf 134704738771155) (lf 963864886713696300) (lf 134704738771155) (lf 134704738771155)) (node (lf 62129856913457) (lf 1062934733606715404) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 31338296188937) (lf 864780749256523806) (lf 9076734915458884042774) (lf 31338296188937)) (node (lf 9076653869361651925158) (lf 963856087936204828) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778323) (lf 954862082686779444) (lf 778323) (lf 778323)) (node (lf 974937) (lf 135250333057056) (lf 974937) (lf 974937)))) (node (node (node (lf 73735) (lf 3195157) (lf 1130534364192292972) (lf 73735)) (node (lf 1466531) (lf 6346382606463792283672) (lf 9076861023945032040484) (lf 1466531)) (node (lf 4228243487) (lf 1080950779504345118) (lf 4228243487) (lf 4228243487)) (node (lf 1892581) (lf 8855401031261475225664) (lf 1892581) (lf 1892581))) (node (node (lf 9961448981879698046982) (lf 3350935) (lf 1107962482066194444) (lf 9961448981879698046982)) (node (lf 26941055131661) (lf 7896017195049270280216) (lf 26941055131661) (lf 26941055131661)) (node (lf 13758980237) (lf 1008922876038611028) (lf 13758980237) (lf 13758980237)) (node (lf 1941613) (lf 1135023662786642004) (lf 1941613) (lf 1941613))) (node (node (lf 47830836387863) (lf 3375485) (lf 1107966880112705556) (lf 47830836387863)) (node (lf 31339638579221) (lf 8855148809891132719132) (lf 31339638579221) (lf 31339638579221)) (node (lf 5973401623) (lf 8264961095818015064110) (lf 5973401623) (lf 5973401623)) (node (lf 132507057856721) (lf 972862741193359374) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 119309428007049) (lf 138549740724348) (lf 1062939679260966944) (lf 119309428007049)) (node (lf 11511056563710617616408) (lf 963856090620674076) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1826971) (lf 8855446060660679245876) (lf 1826971) (lf 1826971)) (node (lf 1040507) (lf 1130504672680280102) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1188963496369373188) (lf 3440927) (lf 8707529810309797806088) (lf 1188963496369373188)) (node (lf 30239724199943) (lf 6641539518842936737816) (lf 1108004263508508720) (lf 30239724199943)) (node (lf 4362477601) (lf 1134993975972691998) (lf 4362477601) (lf 4362477601)) (node (lf 7315693605) (lf 131948912164936) (lf 7315693605) (lf 7315693605))) (node (node (lf 13959807116) (lf 3359055) (lf 9076861010750892507148) (lf 13959807116)) (node (lf 130303739076749) (lf 864774696573861912) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750412365) (lf 8264925065921484406828) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104396091565) (lf 747682759421771784) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 100615582834823) (lf 92369916723224) (lf 9003056024455457079316) (lf 100615582834823)) (node (lf 134702591025317) (lf 7527046286976412385308) (lf 134702591025317) (lf 134702591025317)) (node (lf 5973401685) (lf 8265060175009817395246) (lf 5973401685) (lf 5973401685)) (node (lf 7852433461) (lf 1098963531162615828) (lf 7852433461) (lf 7852433461))) (node (node (lf 33537319477269) (lf 95668451000366) (lf 1071957873766367264) (lf 33537319477269)) (node (lf 516147) (lf 6420241643651337650206) (lf 516147) (lf 516147)) (node (lf 6241755165) (lf 1080963973643829302) (lf 6241755165) (lf 6241755165)) (node (lf 8523849841) (lf 138002668585008) (lf 8523849841) (lf 8523849841))))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 1130534360702631992) (lf 1138823)) (node (lf 86441664369572614550798358) (lf 100066497904694) (lf 7674593222366639472676) (lf 86441664369572614550798358)) (node (lf 1548349) (lf 9297969747952281223198) (lf 1548349) (lf 1548349)) (node (lf 8523604047) (lf 9298239977124063477814) (lf 8523604047) (lf 8523604047))) (node (node (lf 13624254603) (lf 3506477) (lf 1044909887320358920) (lf 13624254603)) (node (lf 101716168335525) (lf 92369178312728) (lf 9076870055333542608976) (lf 101716168335525)) (node (lf 1468229559387750406) (lf 98967321821236) (lf 1468229559387750406) (lf 1468229559387750406)) (node (lf 843815) (lf 8265096220299510841420) (lf 843815) (lf 843815))) (node (node (lf 83417800140907063963435012) (lf 3391835) (lf 9002749776382260445198) (lf 83417800140907063963435012)) (node (lf 96218744414351) (lf 963853888912998424) (lf 96218744414351) (lf 96218744414351)) (node (lf 14295916691) (lf 1008900880974020652) (lf 14295916691) (lf 14295916691)) (node (lf 1080995317913796782) (lf 1130484879725854732) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 48929945346069) (lf 819744752848519196) (lf 9002749780780306956310) (lf 48929945346069)) (node (lf 93696104730989123407855654) (lf 8855256896282189807644) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441764505) (lf 819754093462863924) (lf 119311441764505) (lf 119311441764505)) (node (lf 135805189939383) (lf 90170355646496) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 11074084997) (lf 3457291) (lf 1062968269717995608) (lf 11074084997)) (node (lf 35736342732825) (lf 116559172321364) (lf 8707800041680603316260) (lf 35736342732825)) (node (lf 16980091061) (lf 86866653675550) (lf 16980091061) (lf 16980091061)) (node (lf 123709890961617) (lf 918839885556187200) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 13758472325) (lf 3359031) (lf 8781713103371979554824) (lf 13758472325)) (node (lf 1400875) (lf 7527055291976643887128) (lf 9076870070726705397868) (lf 1400875)) (node (lf 13758980235) (lf 123156577386568) (lf 13758980235) (lf 13758980235)) (node (lf 128108541542568) (lf 1135024762163740750) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 99516339626117) (lf 3342697) (lf 7969669061156398088212) (lf 99516339626117)) (node (lf 1369155863667154988) (lf 1008889887871205400) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 14832836821) (lf 9298239971626505338924) (lf 14832836821) (lf 14832836821)) (node (lf 62129722695761) (lf 1130537656284774412) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 84628054252200188107210772) (lf 1080953531370700830) (lf 8781695096670051434518) (lf 84628054252200188107210772)) (node (lf 9076653868811560468630) (lf 85770363273244) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 680011) (lf 98964502806580) (lf 680011) (lf 680011)) (node (lf 7986683961) (lf 828752501791981604) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 2617434119) (lf 3375385) (lf 1108015261108060268) (lf 2617434119)) (node (lf 10773348927598900822020) (lf 7084252369413516525592) (lf 1107976775717486630) (lf 10773348927598900822020)) (node (lf 12953575599) (lf 8265096195010743402526) (lf 12953575599) (lf 12953575599)) (node (lf 1925351) (lf 9298167925027583557696) (lf 1925351) (lf 1925351))) (node (node (lf 11745222795) (lf 3162439) (lf 8707601870102859120652) (lf 11745222795)) (node (lf 26941055082509) (lf 810731504266543128) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027432077) (lf 1080981569588297814) (lf 14027432077) (lf 14027432077)) (node (lf 68726792233005) (lf 1080981566769725526) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 47832447049751) (lf 3506557) (lf 7969732111551181389844) (lf 47832447049751)) (node (lf 64325255864357) (lf 819747501627588636) (lf 64325255864357) (lf 64325255864357)) (node (lf 103367511432038939215151126) (lf 864786790799114286) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507124957392) (lf 1071941932995690510) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 972878684850667656) (lf 819749701120606252) (lf 1071947978161569824) (lf 972878684850667656)) (node (lf 106115288719529) (lf 9298239962830412316700) (lf 106115288719529) (lf 106115288719529)) (node (lf 2056395) (lf 1080962875072053300) (lf 2056395) (lf 2056395)) (node (lf 2056427) (lf 1130522264866586662) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1188989885655097350) (lf 3178785) (lf 7969669054559328321544) (lf 1188989885655097350)) (node (lf 88859811120685952352403462) (lf 7526983234382605828120) (lf 1108013059601662000) (lf 88859811120685952352403462)) (node (lf 12953567420) (lf 918828893258481708) (lf 12953567420) (lf 12953567420)) (node (lf 1908965) (lf 1080980466318344264) (lf 1908965) (lf 1908965))) (node (node (lf 1543675923) (lf 3178833) (lf 9002677718788222386190) (lf 1543675923)) (node (lf 1062952877763674252) (lf 8855301930079440338968) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 62128917192783) (lf 810742496161595436) (lf 62128917192783) (lf 62128917192783)) (node (lf 9298240007368016167116) (lf 828747552714588168) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 118208171532435) (lf 810737553325326360) (lf 9076870022348193775636) (lf 118208171532435)) (node (lf 6936804533563976614036) (lf 8264916049926136627228) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332287348761) (lf 1080959575597367342) (lf 53332287348761) (lf 53332287348761)) (node (lf 139104664461525) (lf 738675561106538518) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 85835946946058649289785356) (lf 819754099167117364) (lf 1044949469739221024) (lf 85835946946058649289785356)) (node (lf 94905178124558540946620442) (lf 8855211861385427648542) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16980386013) (lf 8855355989767643299894) (lf 16980386013) (lf 16980386013)) (node (lf 1040481) (lf 138004279394352) (lf 1040481) (lf 1040481))))) (node (node (node (node (lf 1335435) (lf 3449251) (lf 972891879123910736) (lf 1335435)) (node (lf 122606218043535) (lf 1080969474624847936) (lf 828752495148138532) (lf 122606218043535)) (node (lf 4094074925) (lf 8264961087021922041886) (lf 4094074925) (lf 4094074925)) (node (lf 15101321375) (lf 105558351347776) (lf 15101321375) (lf 15101321375))) (node (node (lf 42333143932939) (lf 3506479) (lf 7969930263337716285448) (lf 42333143932939)) (node (lf 128105521160359) (lf 774702703623634968) (lf 9003056061838852423768) (lf 128105521160359)) (node (lf 5436416009) (lf 1080963977402253366) (lf 5436416009) (lf 5436416009)) (node (lf 16577847527) (lf 8855401037858544992332) (lf 16577847527) (lf 16577847527))) (node (node (lf 83418980840616371656237060) (lf 3539291) (lf 1071934784022118414) (lf 83418980840616371656237060)) (node (lf 855780147877691534) (lf 83571340066840) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1744981) (lf 7896125292435443646508) (lf 1744981) (lf 1744981)) (node (lf 131407344877742) (lf 85221546786828) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 31337759301641) (lf 1080953531236483100) (lf 9076545764274534137878) (lf 31337759301641)) (node (lf 105015777091751) (lf 7527136358968959959068) (lf 105015777091751) (lf 105015777091751)) (node (lf 1008925627905638552) (lf 864790089333997620) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 1112522164304265398) (lf 138001057775648) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1155205) (lf 3195149) (lf 1130538760896692312) (lf 1155205)) (node (lf 10625612834976808796184) (lf 1080987066810892384) (lf 8560262117887677497380) (lf 10625612834976808796184)) (node (lf 1564735) (lf 1080950779504295966) (lf 1564735) (lf 1564735)) (node (lf 123709958095056) (lf 1135012667535769664) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 112710479093893) (lf 3277113) (lf 666609712812425228) (lf 112710479093893)) (node (lf 11745468587) (lf 8855220865286147522584) (lf 11745468587) (lf 11745468587)) (node (lf 12249124504285802504266) (lf 1008918477992099916) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 7449976939) (lf 1135039055815114830) (lf 7449976939) (lf 7449976939))) (node (node (lf 7822122132367603810436) (lf 3244399) (lf 747678904554356756) (lf 7822122132367603810436)) (node (lf 12282405043) (lf 6346391615862070296604) (lf 12282405043) (lf 12282405043)) (node (lf 16443482325) (lf 8264952088618760306734) (lf 16443482325) (lf 16443482325)) (node (lf 62129722499121) (lf 85221680873486) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 84122774184073) (lf 95668787241006) (lf 9076870023447705403414) (lf 84122774184073)) (node (lf 3825655861) (lf 918820094346887196) (lf 3825655861) (lf 3825655861)) (node (lf 1827037) (lf 1080962874132250676) (lf 1827037) (lf 1827037)) (node (lf 7852597337) (lf 1130517866685792292) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 10134560903) (lf 3375389) (lf 1108016358136594459) (lf 10134560903)) (node (lf 99517145063557) (lf 7895909108658213191704) (lf 1107986671322202160) (lf 99517145063557)) (node (lf 12819226783) (lf 8855401012569777553438) (lf 12819226783) (lf 12819226783)) (node (lf 1925283) (lf 1135012667670364224) (lf 1925283) (lf 1925283))) (node (node (lf 783713206178758790) (lf 3293511) (lf 1098955282677366796) (lf 783713206178758790)) (node (lf 90671650296583557193433100) (lf 819738700300075032) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5436465227) (lf 1135030262674980960) (lf 5436465227) (lf 5436465227)) (node (lf 110016824881924623227781164) (lf 1135030259856408672) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 84023517546404981246148614) (lf 3408255) (lf 9002758786880050085908) (lf 84023517546404981246148614)) (node (lf 93091568025198314593337380) (lf 1008898685977493532) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1108007568621101266) (lf 8855301942174068244526) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 16443662547) (lf 1130494775867523092) (lf 16443662547) (lf 16443662547))) (node (node (lf 253979) (lf 963864889196724268) (lf 118753161773088) (lf 253979)) (node (lf 106115288703129) (lf 783718704742776862) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510321749) (lf 8265006136212335362102) (lf 6510321749) (lf 6510321749)) (node (lf 1139548161054703836) (lf 1071947981182058534) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 92919001325703) (lf 3227941) (lf 9076473698983914684424) (lf 92919001325703)) (node (lf 100616656707719) (lf 8264852997332330070040) (lf 1108016358136594480) (lf 100616656707719)) (node (lf 14295867525) (lf 1135001675372658732) (lf 14295867525) (lf 14295867525)) (node (lf 15906676901) (lf 1080981565829988424) (lf 15906676901) (lf 15906676901))) (node (node (lf 14161191059) (lf 3391829) (lf 738668406630514702) (lf 14161191059)) (node (lf 26941189349415) (lf 954846689523990552) (lf 26941189349415) (lf 26941189349415)) (node (lf 12396716465226540220488) (lf 8264961094718503436332) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 9298226494919463764140) (lf 1130522262853320712) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 118209782210711) (lf 89620398850072) (lf 82466593570838) (lf 118209782210711)) (node (lf 9002857884217955877012) (lf 783712101901647900) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287332425) (lf 8855392014166615818286) (lf 53332287332425) (lf 53332287332425)) (node (lf 1135041812513980628) (lf 82471626866710) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 85837127663780156267462668) (lf 98966985883700) (lf 1071975465952673824) (lf 85837127663780156267462668)) (node (lf 1548443) (lf 6715398556030482104350) (lf 1548443) (lf 1548443)) (node (lf 14832803997) (lf 1080963973643878454) (lf 14832803997) (lf 14832803997)) (node (lf 8523620417) (lf 138004682096688) (lf 8523620417) (lf 8523620417)))))) (node (node (node (node (node (lf 286725) (lf 8389533761) (lf 135248185573424) (lf 286725)) (node (lf 8117414155484147122316) (lf 1135006073083625524) (lf 1099005860212703264) (lf 8117414155484147122316)) (node (lf 2056383) (lf 9297942726354516951070) (lf 2056383) (lf 2056383)) (node (lf 6510338135) (lf 8265105215404137693238) (lf 6510338135) (lf 6510338135))) (node (node (lf 756688309476966532) (lf 3227943) (lf 1044909887320227848) (lf 756688309476966532)) (node (lf 127005338427527) (lf 819747501359153176) (lf 9076770976141740277840) (lf 127005338427527)) (node (lf 125358554316932) (lf 1008901985317683246) (lf 125358554316932) (lf 125358554316932)) (node (lf 7449944167) (lf 123153758814280) (lf 7449944167) (lf 7449944167))) (node (node (lf 15944596496403) (lf 3408215) (lf 6125057700878335901710) (lf 15944596496403)) (node (lf 25841409253391) (lf 83571340017688) (lf 25841409253391) (lf 25841409253391)) (node (lf 15101206733) (lf 7896071249239915102252) (lf 15101206733) (lf 15101206733)) (node (lf 62129856700463) (lf 1130534357481406472) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 7896026202252887867526) (lf 1134996726496591896) (lf 6125057705276382412822) (lf 7896026202252887867526)) (node (lf 65424767508519) (lf 8264952078723155656732) (lf 65424767508519) (lf 65424767508519)) (node (lf 5973385241) (lf 9298167915131978907694) (lf 5973385241) (lf 5973385241)) (node (lf 2023543) (lf 1130517865746268182) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1409359877) (lf 3178761) (lf 1130533262801600592) (lf 1409359877)) (node (lf 8191210140077751713934) (lf 10939777096) (lf 1098968476816900132) (lf 8191210140077751713934)) (node (lf 8389107741) (lf 7527136360068471586846) (lf 8389107741) (lf 8389107741)) (node (lf 53332555735073) (lf 1135012667535720512) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 9887797121271134789636) (lf 3309873) (lf 8560262102494514708488) (lf 9887797121271134789636)) (node (lf 128105521160329) (lf 8855211858086892765208) (lf 9076870059731589120088) (lf 128105521160329)) (node (lf 48933703852041) (lf 1008911880922333248) (lf 48933703852041) (lf 48933703852041)) (node (lf 7584161865) (lf 9298239989218691383372) (lf 7584161865) (lf 7584161865))) (node (node (lf 117108525670547) (lf 3514795) (lf 8781623034677966864398) (lf 117108525670547)) (node (lf 35737416622125) (lf 954846692342661144) (lf 35737416622125) (lf 35737416622125)) (node (lf 12544308436063486623764) (lf 954857687458938924) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 62129856946225) (lf 1130522263121756172) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 31337759285257) (lf 783715955963707422) (lf 9076626829067826954262) (lf 31337759285257)) (node (lf 100617327796375) (lf 864776898818342940) (lf 100617327796375) (lf 100617327796375)) (node (lf 761931) (lf 9298023803242437673012) (lf 761931) (lf 761931)) (node (lf 7986913369) (lf 138004279394336) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 1006706695) (lf 3244303) (lf 1099005862830047336) (lf 1006706695)) (node (lf 1351843) (lf 131952335110256) (lf 8707908128071660404772) (lf 1351843)) (node (lf 4228309039) (lf 9298077834343338311710) (lf 4228309039) (lf 4228309039)) (node (lf 827427) (lf 9298113881832055013440) (lf 827427) (lf 827427))) (node (node (lf 43433863536651) (lf 3473723) (lf 828739301008474124) (lf 43433863536651)) (node (lf 8633859947400709554314) (lf 810731500642664472) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027432139) (lf 131952670539854) (lf 14027432139) (lf 14027432139)) (node (lf 15906726059) (lf 1008922873220038740) (lf 15906726059) (lf 15906726059))) (node (node (lf 1237015) (lf 3449251) (lf 1062930883167911956) (lf 1237015)) (node (lf 8929043885775664726162) (lf 711654508266242076) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5973401683) (lf 819750794525327406) (lf 5973401683) (lf 5973401683)) (node (lf 132507192107241) (lf 137998239137806) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 101715094446217) (lf 116559508168788) (lf 936838887815544864) (lf 101715094446217)) (node (lf 4362543157) (lf 954848891365916700) (lf 4362543157) (lf 4362543157)) (node (lf 1827027) (lf 8265105214304626065460) (lf 1827027) (lf 1827027)) (node (lf 729145) (lf 1098968479434702884) (lf 729145) (lf 729145)))) (node (node (node (lf 747680011046158471) (lf 3522845) (lf 6789068426640514777096) (lf 747680011046158471)) (node (lf 8412526037914533249156) (lf 756691609017630744) (lf 1044953867785797680) (lf 8412526037914533249156)) (node (lf 35737953509409) (lf 1008893186406088734) (lf 35737953509409) (lf 35737953509409)) (node (lf 7852597349) (lf 112158642372680) (lf 7852597349) (lf 7852597349))) (node (node (lf 9530605704) (lf 3457357) (lf 9003056020057410568204) (lf 9530605704)) (node (lf 130303739125925) (lf 819738703521300504) (lf 130303739125925) (lf 130303739125925)) (node (lf 100949364644900102929465358) (lf 6641611587432091074604) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104396091621) (lf 698140414741495816) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 87421443301511) (lf 734172511369134104) (lf 7969822183543728963604) (lf 87421443301511)) (node (lf 134702322573461) (lf 6641602571436743295004) (lf 134702322573461) (lf 134702322573461)) (node (lf 1777753) (lf 1080959575597318190) (lf 1777753) (lf 1777753)) (node (lf 8389566549) (lf 1130531059751780372) (lf 8389566549) (lf 8389566549))) (node (node (lf 1269899) (lf 810743601377476654) (lf 135247849455648) (lf 1269899)) (node (lf 833265998702641304) (lf 1080956280149770270) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 8389369941) (lf 100060793208886) (lf 8389369941) (lf 8389369941)) (node (lf 8523800687) (lf 101163324604464) (lf 8523800687) (lf 8523800687))))) (node (node (node (node (lf 1138821) (lf 794689) (lf 1130531062167699512) (lf 1138821)) (node (lf 52228882882575) (lf 963870386754863158) (lf 1108019656671526944) (lf 52228882882575)) (node (lf 1400987) (lf 7822230222052832739358) (lf 1400987) (lf 1400987)) (node (lf 6376054863) (lf 8855446061760190873654) (lf 6376054863) (lf 6376054863))) (node (node (lf 80396297311661228071944203) (lf 3375405) (lf 7674584199774221926408) (lf 80396297311661228071944203)) (node (lf 8486285992611741450374) (lf 1008898685709058072) (lf 9076843033735778336848) (lf 8486285992611741450374)) (node (lf 6912925769) (lf 954862088324022324) (lf 6912925769) (lf 6912925769)) (node (lf 7449927719) (lf 1008918473160114252) (lf 7449927719) (lf 7449927719))) (node (node (lf 46732801155093) (lf 3178841) (lf 7969732108252646506510) (lf 46732801155093)) (node (lf 91277957943850287122169894) (lf 8855355973274968883224) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5839167571) (lf 918828887084433452) (lf 5839167571) (lf 5839167571)) (node (lf 132507192090799) (lf 1130538755527983112) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 18143619768341) (lf 774708756574732316) (lf 7969732112650693017622) (lf 18143619768341)) (node (lf 34638307581975) (lf 819740898920677404) (lf 34638307581975) (lf 34638307581975)) (node (lf 5973286937) (lf 1135002772065714222) (lf 5973286937) (lf 5973286937)) (node (lf 65428660084791) (lf 1130534358420930582) (lf 65428660084791) (lf 65428660084791)))) (node (node (node (lf 2483200005) (lf 3293449) (lf 1130538760359821392) (lf 2483200005)) (node (lf 35736342749209) (lf 10939777102) (lf 8707691955289546227748) (lf 35736342749209)) (node (lf 16980123837) (lf 8855301933377975222302) (lf 16980123837) (lf 16980123837)) (node (lf 6510223393) (lf 7896125303430559924288) (lf 6510223393) (lf 6510223393))) (node (node (lf 112710479093899) (lf 3473717) (lf 8781695088973470040072) (lf 112710479093899)) (node (lf 8560118005452542083208) (lf 6715398552731947221016) (lf 9003083092232709718120) (lf 8560118005452542083208)) (node (lf 7181279307) (lf 11274928200) (lf 7181279307) (lf 7181279307)) (node (lf 131957033582820) (lf 1080980466318344270) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 99516071190661) (lf 3178857) (lf 9076861011850404134926) (lf 99516071190661)) (node (lf 1369129474381430828) (lf 963853891597418520) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 119311307530389) (lf 8855446056262632734764) (lf 119311307530389) (lf 119311307530389)) (node (lf 7584210993) (lf 1071941932861472780) (lf 7584210993) (lf 7584210993))) (node (node (lf 48930482233353) (lf 918823944785068062) (lf 8560262110191096102934) (lf 48930482233353)) (node (lf 9076653869361651925142) (lf 1008892084880998428) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778315) (lf 1008905279020531764) (lf 778315) (lf 778315)) (node (lf 974905) (lf 135248185573408) (lf 974905) (lf 974905)))) (node (node (node (lf 1543626759) (lf 3277077) (lf 1099008061853302892) (lf 1543626759)) (node (lf 1351717) (lf 6420169582758764707864) (lf 9003083054849314373668) (lf 1351717)) (node (lf 8523341871) (lf 1134993975838097438) (lf 8523341871) (lf 8523341871)) (node (lf 1925349) (lf 9298122889031309770816) (lf 1925349) (lf 1925349))) (node (node (lf 9961593105863866925062) (lf 3375425) (lf 6789140486433576091660) (lf 9961593105863866925062)) (node (lf 59926672416811) (lf 8264952076524132401176) (lf 59926672416811) (lf 59926672416811)) (node (lf 130305886871693) (lf 1080980470076670036) (lf 130305886871693) (lf 130305886871693)) (node (lf 68727060930637) (lf 9298167937122211463254) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 47832447000599) (lf 3416479) (lf 6125057704176870785044) (lf 47832447000599)) (node (lf 29140480991253) (lf 9297870667660967264284) (lf 29140480991253) (lf 29140480991253)) (node (lf 5839151127) (lf 8855256906177794457646) (lf 5839151127) (lf 5839151127)) (node (lf 132507124990184) (lf 1044920335231418382) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 828746454143238280) (lf 11275624574) (lf 1098968476816801824) (lf 828746454143238280)) (node (lf 106115288719541) (lf 8855446047466539712540) (lf 106115288719541) (lf 106115288719541)) (node (lf 1728715) (lf 9298167918430513791028) (lf 1728715) (lf 1728715)) (node (lf 1007723) (lf 936839992360697894) (lf 1007723) (lf 1007723)))) (node (node (node (lf 9740205143286557491204) (lf 3473695) (lf 8781316786604770230280) (lf 9740205143286557491204)) (node (lf 10846928735012479320070) (lf 6715326495137909162008) (lf 1062977062656868400) (lf 10846928735012479320070)) (node (lf 96716463925156082222497824) (lf 783720904437121068) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7852564517) (lf 138546787237960) (lf 7852564517) (lf 7852564517))) (node (node (lf 13959807112) (lf 3408207) (lf 9076870017950147264524) (lf 13959807112)) (node (lf 846771849111306380) (lf 7822284261949826400280) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 62127843434573) (lf 8855220876281263800364) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057627309) (lf 1130494775062216712) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 118207768879239) (lf 774708756306296856) (lf 9076843000750429503508) (lf 118207768879239)) (node (lf 134702591025301) (lf 774704903049543708) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106603545) (lf 918829989951537198) (lf 48934106603545) (lf 48934106603545)) (node (lf 68727329169461) (lf 1130537656821645332) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 51129505521685) (lf 1080959579020197934) (lf 1098979471933243424) (lf 51129505521685)) (node (lf 417835) (lf 774706002158518302) (lf 417835) (lf 417835)) (node (lf 8389369885) (lf 1135007169977581622) (lf 8389369885) (lf 8389369885)) (node (lf 8523849825) (lf 118757658394672) (lf 8523849825) (lf 8523849825))))) (node (node (node (node (lf 1204359) (lf 3195139) (lf 1130537659237564472) (lf 1204359)) (node (lf 86441664369572614550798350) (lf 105564055601216) (lf 7969741127546529169444) (lf 86441664369572614550798350)) (node (lf 4362575925) (lf 810734802801426462) (lf 4362575925) (lf 4362575925)) (node (lf 6375989279) (lf 1080963974583681078) (lf 6375989279) (lf 6375989279))) (node (node (lf 13624270987) (lf 3522861) (lf 1098953083654111240) (lf 13624270987)) (node (lf 92919941079177) (lf 6420241640352802766872) (lf 9076897076931306881104) (lf 92919941079177)) (node (lf 1468229559387799558) (lf 100066833006646) (lf 1468229559387799558) (lf 1468229559387799558)) (node (lf 16040927463) (lf 8855392030659290234956) (lf 16040927463) (lf 16040927463))) (node (node (lf 83418980732527781374738436) (lf 3440987) (lf 9076536752677232869390) (lf 83418980732527781374738436)) (node (lf 131403384971431) (lf 1008889885857792024) (lf 131403384971431) (lf 131403384971431)) (node (lf 16309215443) (lf 1080958476085690412) (lf 16309215443) (lf 16309215443)) (node (lf 1080995317913796782) (lf 85221546655756) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 18143619768329) (lf 864780749122306076) (lf 9076536757075279380502) (lf 18143619768329)) (node (lf 93696104730989123407855638) (lf 9297978754052024352796) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709622509721) (lf 8264961099116549947444) (lf 123709622509721) (lf 123709622509721)) (node (lf 135805928259798) (lf 137999849668640) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 1122437) (lf 3490059) (lf 1130533263338471512) (lf 1122437)) (node (lf 53328528777241) (lf 1080981569252753494) (lf 8781587017975575740452) (lf 53328528777241)) (node (lf 12684992669) (lf 954849988058873886) (lf 12684992669) (lf 12684992669)) (node (lf 1013431976714764496) (lf 963875879145553984) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 11611119757) (lf 3408183) (lf 9003074032256896827400) (lf 11611119757)) (node (lf 3154485291) (lf 783709903281045528) (lf 9076897092324469669996) (lf 3154485291)) (node (lf 128656552321162) (lf 131952670539848) (lf 128656552321162) (lf 128656552321162)) (node (lf 131957033582760) (lf 117656200593486) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 117108525670533) (lf 3195245) (lf 8707538824106122330132) (lf 117108525670533)) (node (lf 1466419) (lf 9298239960631389061144) (lf 1466419) (lf 1466419)) (node (lf 16443449557) (lf 1080958477025542188) (lf 16443449557) (lf 16443449557)) (node (lf 62129722695729) (lf 1130538755796418572) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 84628054252196339615170568) (lf 1134996726899245086) (lf 9076843001849941131286) (lf 84628054252196339615170568)) (node (lf 1515577) (lf 8265060165114212745244) (lf 1515577) (lf 1515577)) (node (lf 1007699) (lf 8265060178308352278580) (lf 1007699) (lf 1007699)) (node (lf 958569) (lf 936838887815544859) (lf 958569) (lf 958569)))) (node (node (node (lf 188423) (lf 3408153) (lf 1108015258960576620) (lf 188423)) (node (lf 99517413531813) (lf 702645109585575960) (lf 8781623047872106397734) (lf 99517413531813)) (node (lf 12953575583) (lf 8855392005370522796062) (lf 12953575583) (lf 12953575583)) (node (lf 1990887) (lf 1008911878103760960) (lf 1990887) (lf 1990887))) (node (node (lf 10671480967) (lf 3211591) (lf 9002749775282748817420) (lf 10671480967)) (node (lf 59926672416805) (lf 7084369463003828371480) (lf 59926672416805) (lf 59926672416805)) (node (lf 15906611405) (lf 1135024765116842070) (lf 15906611405) (lf 15906611405)) (node (lf 110016824881924623630630988) (lf 1135024762298269782) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 47832446984199) (lf 3539325) (lf 8560027921910960783380) (lf 47832446984199)) (node (lf 64325255864341) (lf 864783497901375516) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804250415315) (lf 7527136368864564609070) (lf 135804250415315) (lf 135804250415315)) (node (lf 132506990739664) (lf 1130534357884059662) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 972878684850651272) (lf 864785697394393132) (lf 1107976775717404704) (lf 972878684850651272)) (node (lf 106115288719513) (lf 1080949680932519964) (lf 106115288719513) (lf 106115288719513)) (node (lf 1663131) (lf 1135006070600597556) (lf 1663131) (lf 1663131)) (node (lf 2072701) (lf 1044926383417786406) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1188989885655097348) (lf 3244321) (lf 8559964864919107715080) (lf 1188989885655097348)) (node (lf 100617059377319) (lf 711652309242986520) (lf 1071986461069115440) (lf 100617059377319)) (node (lf 12953567416) (lf 94569274916908) (lf 12953567416) (lf 12953567416)) (node (lf 15638241445) (lf 1135023662652096584) (lf 15638241445) (lf 15638241445))) (node (node (lf 82814444134824463330082835) (lf 3244369) (lf 675618011578810382) (lf 82814444134824463330082835)) (node (lf 8707709974640019669132) (lf 9298023787849274884120) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750395977) (lf 8264952087519248678956) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298240007368016167084) (lf 1130504670667014152) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 118209782145171) (lf 819744752580083736) (lf 9076897043945958047764) (lf 118209782145171)) (node (lf 9002857885867424759972) (lf 8855211860285916020764) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5973401673) (lf 1135002771931119662) (lf 5973401673) (lf 5973401673)) (node (lf 139104664461493) (lf 747682760361295894) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 85837127537679366701088780) (lf 864790095440904244) (lf 1107999865461932064) (lf 85837127537679366701088780)) (node (lf 1564861) (lf 9297933719155262193694) (lf 1564861) (lf 1564861)) (node (lf 15101304989) (lf 918834387998048310) (lf 15101304989) (lf 15101304989)) (node (lf 1040449) (lf 129752774836272) (lf 1040449) (lf 1040449))))) (node (node (node (node (lf 1335443) (lf 3482023) (lf 1130522267685158992) (lf 1335443)) (node (lf 855771350710796430) (lf 1135012670153392192) (lf 936838887815643172) (lf 855771350710796430)) (node (lf 4094074909) (lf 8855256897381701435422) (lf 4094074909) (lf 4094074909)) (node (lf 14967038111) (lf 954868679756546112) (lf 14967038111) (lf 14967038111))) (node (node (lf 42334217805837) (lf 3522863) (lf 8560226073697495678984) (lf 42334217805837)) (node (lf 128104447402121) (lf 7527046284777389129752) (lf 9076843038133824847960) (lf 128104447402121)) (node (lf 7047159881) (lf 100066833449014) (lf 7047159881) (lf 7047159881)) (node (lf 16040911015) (lf 9298122895628379537484) (lf 16040911015) (lf 16040911015))) (node (node (lf 86321931657363) (lf 3318163) (lf 1107963581577953294) (lf 86321931657363)) (node (lf 1071961176664260774) (lf 7896161310237346398232) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327135158293) (lf 8265060173910305767468) (lf 64327135158293) (lf 64327135158293)) (node (lf 1974385) (lf 76974068727820) (lf 1974385) (lf 1974385))) (node (node (lf 48929945346057) (lf 1134996726765027356) (lf 828744798566744086) (lf 48929945346057)) (node (lf 105015777091735) (lf 864776895597117468) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311374647448) (lf 864790089736650804) (lf 119311374647448) (lf 119311374647448)) (node (lf 135805122822326) (lf 114359611818016) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 11074183301) (lf 3244301) (lf 1062977065811017832) (lf 11074183301)) (node (lf 10625756950164884652056) (lf 1135030262339436640) (lf 8707836070477622345764) (lf 10625756950164884652056)) (node (lf 4362592311) (lf 1134993975838048286) (lf 4362592311) (lf 4362592311)) (node (lf 123709958062288) (lf 105561572622400) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 7527046286980775231620) (lf 3309881) (lf 8707529812508821061644) (lf 7527046286980775231620)) (node (lf 11611234443) (lf 9297942723055982067736) (lf 11611234443) (lf 11611234443)) (node (lf 12249052440094493458444) (lf 1080976072030158924) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 7315742795) (lf 131949851967566) (lf 7315742795) (lf 7315742795))) (node (node (lf 7822230220957885309074) (lf 3285391) (lf 81367081943060) (lf 7822230220957885309074)) (node (lf 12148170899) (lf 6420178592157042720796) (lf 12148170899) (lf 12148170899)) (node (lf 14832803989) (lf 8855247898978539700270) (lf 14832803989) (lf 14832803989)) (node (lf 7584161873) (lf 738675560569667598) (lf 7584161873) (lf 7584161873))) (node (node (lf 101715094462613) (lf 98967322124340) (lf 9076897045045469675542) (lf 101715094462613)) (node (lf 35737953558553) (lf 1080949679992717340) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810643) (lf 1135006070466002996) (lf 1810643) (lf 1810643)) (node (lf 7852597305) (lf 972867689868099620) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 11208302727) (lf 3391773) (lf 1130538762373087342) (lf 11208302727)) (node (lf 99517413499013) (lf 8264843990133075312664) (lf 1044949469739221040) (lf 99517413499013)) (node (lf 864796144030826654) (lf 9298122870339612098590) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1990819) (lf 954875276826345544) (lf 1990819) (lf 1990819))) (node (node (lf 9597722761) (lf 3342663) (lf 8707691942095406694412) (lf 9597722761)) (node (lf 90673421238059478307651620) (lf 7896026202248525037592) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7449747535) (lf 123156577632352) (lf 7449747535) (lf 7449747535)) (node (lf 139104396091627) (lf 1135039055949430896) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 84023517546408279781031942) (lf 3441023) (lf 828743699055116308) (lf 84023517546408279781031942)) (node (lf 93091568025198314593337364) (lf 1080956280015552540) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 999917878962176150) (lf 9298023799943902789678) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 16443662515) (lf 85222083657748) (lf 16443662515) (lf 16443662515))) (node (node (lf 221195) (lf 1008900885470511148) (lf 127550328537120) (lf 221195)) (node (lf 101716973658265) (lf 810740302507048990) (lf 101716973658265) (lf 101716973658265)) (node (lf 6510321741) (lf 8855301946572114755638) (lf 6510321741) (lf 6510321741)) (node (lf 1139548161054703804) (lf 1130534359494672422) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 10268778629) (lf 3260709) (lf 738665108095631368) (lf 10268778629)) (node (lf 127005875314855) (lf 8855148807692109463576) (lf 1108019656671526960) (lf 127005875314855)) (node (lf 15302557900) (lf 94569275310124) (lf 15302557900) (lf 15302557900)) (node (lf 2007269) (lf 1135024762163740744) (lf 2007269) (lf 2007269))) (node (node (lf 12013723795) (lf 3424597) (lf 747675606019473422) (lf 12013723795)) (node (lf 34637904994343) (lf 963853888912949272) (lf 34637904994343) (lf 34637904994343)) (node (lf 12396716473473078771788) (lf 8855256905078282829868) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 9298240007367613317292) (lf 1044920334828765192) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 118209782145159) (lf 954852741401444376) (lf 828744798566613014) (lf 118209782145159)) (node (lf 9002857885867424645268) (lf 8264925057125391384604) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510288981) (lf 954858786970566702) (lf 6510288981) (lf 6510288981)) (node (lf 1135041812513980596) (lf 137998776008726) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 846763051944411276) (lf 954862087988478004) (lf 1098997064119549984) (lf 846763051944411276)) (node (lf 2056381) (lf 783713201413275678) (lf 2056381) (lf 2056381)) (node (lf 16980353229) (lf 100064014483510) (lf 16980353229) (lf 16980353229)) (node (lf 1024113) (lf 134150821412912) (lf 1024113) (lf 1024113)))))))
set_option maxRecDepth 524288 in
private def p38477 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x454c29c94138cea12129c4c245033a0e149c48074a823013491887c72452504490a82490d360a749a18291231a0e8c0cf923b00ea4dbca025411a4624fe434c804d27ee01d4418882f119a247c46f888b28161d6ca07c7b9247150361808270a817091434a8273092a0e042a2879ca8130bec06e53f9a462013491d940511aa252441393f8a80f23749ff8270a80b1a442a58494a807003433f8537090950063db9238a7ff247c44553fd831a07340e3923122a6153407a93e68f431a743d093fb8cb61c72003c065242a1a54030910d00060004003830127ba09c4104888d119a237c24a85450a9606141d2923aa7f301d49fbc1af238d4fd61818270a7e71cbc199456386ae046a2b0c5610b8e158a9f8c75b0cfe19829f7c199238d4fb633f853726d54fae0cb91c6a7a30e449e853e98052009486853e7892a056c1bf88daa7cb067c2a68afea7c71a442a98494a7c3247c41743b38386017404343b1876210041d953df8ce61ad29abc24326ad4f4612293d0a7bb09141808271019a4f6e44393d9928a211a9ebc011001a06029eac00d03054f4e1228271270e01ca9e8c68b00aa09ca9e7c24501ea064c1c28273279b0574444837f927e214a1bdc37f07f20dea9e5c5f10c3618e29e4c6750d5d4f1e9e388090ffa33929e3ccdd0fe2337a9e2c189228206a48f44189834e06cc8a141858312005c0c2508ba0ca422c1ac907e8f0b03e409d47818f0a19443c046ff803602bc96c46fb8dfe193c37d48939286224a723c7690eda391a44bc8d3112d4f0e15b8310a7831a0c13453bf8a661762112c3fd07ee187411253bd88b6117414953bb88b20eaa9dcc0f903054ede3278714a76b233449a4253848600b416d8252a76703e40a053b182720de29d7c0f924c70244010479f8eb61e0a3cdc79b0cae1e7a930d26124c61c8492f53ad88ae11d2971c1e325c617629d0c12727414eae12486a105254ea657b86418fd62be231fc6410b7a18fa9d3c96511970fd446988caa74b257c45cc94711714e8e33f84870bfa150495d53a18bfa4aea102c1e104094e7e1ed8784a73b092c15f8020a6e301349b8539ba57a0f8409d5399870e09ca9cbc45508e14e5600c8660a7271a54249537980524de29c8c05909294e3e19e8412a71b092434f8660a71709140cb839100da4e2613993878e36209a9c2c49d26d94e0e1fe85d8a7030a6c34f805f051d4dfe043937d80b603b29bdc52b26d54de6121849d0096094c9bbc07110f721ec4a58828914b25144525375929222829b6d36926da01c29b9d36311e94dc6249807126df23549b6c949104d23fe4a388fea6d700dc2425369848a220c46a82730f1a12529b3c6970d614d961e191f0a6c7252446a53619c4a30f41178b02a6bf090c129535d97362d0c1178a56a6b71a5c357475d8fa61d729acc83f10f91d763ae85d8a6af0d4c334802f04a94d563bc87e0827b03e409e52d188b64b429a9c1dd0892052c10a535183ba11340658216898b1dd43b886608447078c11144c18982169c262481d8aaa2074436534fa69a395c72987ed1ca94d369a68edb0fe23b629a6c7fb100e3b723f1c5ff0fc505163e887e10fc61d6c33c8660827f04fc008814488f3091c01a868106da0a84133447788f20fdc23b534b808212029a4c8291033002c40c8816a68f1b2425b4859928e21629a2c67508fd4d0e12483a1053a0a429a0c66904a514f629d859c8a6314c429e85d8a67f0d0c209533d8bf2136a99dc33d07594ce6020854102814cde00d8182a66b03e40c348bd927e22f2999c24700860082998c2bd05dd4cbe4a5884c9277252449d4f559eae3d542ec532d8d06010c241532b929621ea994c75b0f394c9e07d8412a64b00fc1b981408133079c04c4911927e244298dc01b031521a698d8868a597207c43748f1a59623c2991c6c30e254c863508290a63f092414947618ec2198298ec0f903014c6e4ad8920826f04dc0938020a633048c0988020a62f0af419142038bfa080a984c1e126114c562168474a6271bb417a483f928a20fa983c42f08e924e60f0930691db256c476484f927e213a459c9451271208e41188b2a62317d421a930f8fa21f8a986c85f1245207e40f88f09123253c448490b924e242a40ec81d12114c2e485892711754c0e0f09302a6131804983c42d04094c16456894710c14c0e301843b04094c06456894712a14bfe34c86aea5fb19343cc46b98b0e39d235bc6b70c9a1ae297dc6570cb61c4a97cc64d0c9e1c4a97bc82112a94bd634e8798a5e710ac23852f187ba438a977c24b049a104a976c2bd05e94bae1fd831ea5d310fc96b52e791a2217e4a7885ea5cb095c21882eea5c7040411148ab929e22aa970c33906bd4b7e2b6850f0a494b7619e82bd0862104a96dc1db0bde07e2482c43302564aea412c825120a155296cc205040210cc0a052d786720e5a96ac3d903a94b4e09981d6a5a3078c0b48222a59f19cc35752cd8cfe1212494c8790e37252444147198e32195438d489f9046227a40ac8151252192a965c94312c1226e4a1889aa59303e401052c783c60892962c5130a854b0e46792c192b621a295fc96310e3249c438495992b6256295ec3db21c710a423850e188620bc2410c82110c9436e87090db0e4e438a101c1e1025a080a95dc1e104054ae6365840f0bb1) (ReplayFast.packedGroup 6 0x4852a36d3f7092951ae9148059031a4fbc8c691c7034606c48a9923101f251ac348d41f00ee0e04348923aa8d71a5402c9469911a233446f84950a8a519629c859ea8c7124ca2bc0cf27b2236243ad22910ea518c8c6946528ad519e2fe8200a8af515c03f8a8aa8cb0a7c90a90d1243e48a4040808528ca44348e3846715d2519c20083f70436114c56c931d077a0dd45635467a452487c8e3846715d211c495e842d14ae1e140f59152a8cb1a5402c82450602022c13893dd110a2234104894b119a205c46f84950a8a4ee40c1915301e600ac0055463a452051ca2a9453242a0e14a30d1c72452487c2338c9728b63282a2cc409063951560a39229053e48541c2921f2452021456c91c728b6119c5744875806248a4a2a8875231a5164a2b545f84e20ccc9bad3751105515e1d99457246248ec3e0869927be48e2a2cc0852452487c8e38467242a2ba406f910d06022acc22a847107f60c7243ad2150d2a016491493f9070a48eca0f8699111a220c466894911be21d424a85450a9a48c4a2c945d8d6a19443cb5459a38e48a490f846728b1516e22983ab07f211c2a2cc08501be1684886862304160902a2ac03104920a7c34d829128aa46341d4923b28af0ecc3da9230a8ab1a6c14f824905220a3c22c91c7028e3ee406f910d043e082c5f154538d360a7ca26544592922142a20c38504e550f6272870ca863156c1d28184a8430dbc29d8782a83350149fb8077848a01daa05c65900414fe61c893e3283e4fde9ff88dca7d300f4a0546918ab6061a323d2330c8e1a429b6c69b0d694d0e9b780008d630134a0246478c8601349b686b127f201349fb941500e24d0c90a8647243d4d0e91d804d282a01c441888cd11be4f8c8c69343117f1ebc91446b1a7ee198c35888bf242a0134331921f0c8e01c401193e92817136424146478c8e190c417891f111609c417d8303246e24ae3a39430917f0924a22824924620134a0c46b1809a4fdc33186470c8650549b88071105220c441788271296233448f8949102e237c44588bf114e214424a85450d62485413894410d5d1ac612494450492198ca0586b1051e1c7c49582fb0666487aa05d415243e509433186470eb61e741c08277075246340ce942101ea454c29d8783069211a41e653f78c8601349fb936d8d361a6490a923b27f250549b653f7809a48d433592390cc6190ca29923127ee20c446688df280a48ec3ad940aa7ef4fdc000540b8c8620c441788cd123e237c4458495281615142a6943d2429514e02694150a6e01c42429345106200f446688df092a15142cd85f309b651462e4863ca89f0924148544d8cea1ad2a0ed41d24514e66026854d092a235446d8949127e209c4299398a89748e43d1923aa893454ca23c1a1238d4e66037800502b901de349939880eb1b0c37c400180ea000403b5445a4520a74a21c3a3052151063a3943b246d50c63618716a85b06fc99a47098e8e1a5c38b4691a4661c243485419836601d4418882f119a247c46f88a728320a4c17d921f282e1abaa0cd40524761a6c33883a9231a153424a868d246e1d1c361936704ee1c5aa0bc71f283124ae234921e8e1319c4a169229282e48543848023004e4fa4a0a9153246213642438541281d1c2634a8245009a50c413882fb00e24dc44148831104e252c46689491256237c9b4923b0d32502c32d87590c961c2491b943f8e8e1c5aa18c04d111a220c466894911be209c24a807500e215eca0a9230a82f0134124869b26860a748c68291074648ec9f187ad11aa48c44a48827282d50b602687c7246250540388831105e209c466891f1292237c445942d242a1a549b4923b0d32509ca05542d809a1f1c918941500e220bc48f88a7117e19c4124869b28620e041e0942ca86350a490f943f286206340ce81a7231a454c2ad9334a87f487c1d4918d033a50c2a1ec79d07524632a1dc303243d50e63d6923aa86f217c4355435858a104aa0ec7c72461504610591c68d2348d4919804d282250540388831105e233448f88df11161a441c0941f242a507491483a3074248ec9f1918ca83b0134919941500e220c446688df283a46349f1819d105e247c34888bf247648cc1c09431243d50ce0208484a8631eec2349239079a19cc3ad8349285f14dc3c1541d809a5054038882f123e222c3488381283e4854453941d28531ebc91d541f848a1a541394691809a5054038882f123e229c41888cd11be01a4348918d27c648eca0f92150d2a1e3e24a86bf8a8a1e6a348c82f123e229c41389490d2248a40e286bf0f1e4854360c69b26851afe417891f114e222c41888cd11be20a44a5881712563edc34c941d0ab648543ce8187048a1a549c9875901e6192c24a8271243e002c35e86bf0d82183c18084e711de03c44a7809b1066023a348d42924761a449b487a9242a48e4339921f28461a6c124942da43e0a4c17d833328571c7c35754298d32156c3ce94278eb650963dd9238a847119c8e3542182b2002c1048089018a0374886541f8d3609241488293053a0bec90f941b2451507634d824926860ea4914829305f6487ca0dc73b283311a419954158046009ca0a478fa4761a541228829106220bc4a588cd123e24ac46f888b092a09cc138878f05f6192c35d86bd246e1a5c38e541780ea01c40c88023282b)) (q (ReplayFast.packedGroup 6 0x48dc3a3923508da0cd416c90d1007a120c24285f9099a14ac36b821d0bb123069ba83308ec30714a1846d78d2a0914a0f827107020bec0c0846580360372046d233062a454c8c681910cea1ad414e92150d2a5054026806d011a20bc9ff879e82b70e442a993cd283d023602692330cea1ad4357829d242a1a548c688bf062a454c07a8191048a1c7ca0a8fbb1f6e01b44148831105e209c4a588cd123e252449b8817109a237c44588a710a2002ca0f827101120e041c8838b071e0bf4181923b246e1d1c91a86d7007a434404682d9066a118423283e507ea0d24461811b129e1474477859f0a8a125c0ad861709cd1b5e91a8fbd1f72120c24284b90bf214ac29b92390fba1f6433589870dae008435d8761020522fe919831522a6064414e9215048a1c7c33a941507b2471c036938b105e48ec48f888b114e09c418192370e8e48d4236833505b2434401e84850b2a1e6a07fc0ff283921d6122945e8d2307242b1c033010d14d629b859e862b19d42b1429191062524413806c81ff48cc33a8291117e423c43a81c3242a48a490f869500b209149198535221a0c04138888d1106221c4668949128a237c4508847062a1abc34b8699246e139424b80d10a8a08240c2818301fe0eb48e3845308b2119c55893b90346454a29ac291117e423c43a81c3242a48a490f92330a6a03e48e384670d22220c4a488a111821abc34b923706064fca348c0590d2114d614888bf211e21d40e1915324523ee49f6936b24720dec29a80df06ae08048e390d1034607ac5284875a46619d443a415f81a20024244815e921f00240ac48758522485402c9229243e4634a3d8889127e214c44189491142223446688df117e423c34a9233121e48ec1d88553279e125c8a981c9006621d4886830109ca0c549ad923690eb0e1491988c10d5e471c32c8697033248dc0ae830301e621d4557490f8522485402c9229243e4634a3d88831292228491986990d5e243c8868301062b1c7c18a490fa4661a643578291242a0164914921f231a51ec4418949114222fc84788c18e3e037c8e390d108ce0ccc19a830305b251c491b48bfa42a48a490f8059246601a415486b70cea1c7c35a86970d3248dc91d830300ee220c4a488a1062b508c1994291a452001c91982490d3614849188291009a015c029848d211e4634886829f07661ad414793df006600c490f8671062a48e48a9837b21a248d4179835705b233d2290c00724661284a29908e8523487c9148521052222fc91d45638a7250ca149c95b11820fd2148d2330d3609242ad83a90f3a0a44328829f0d5e423ca0a829300da06340d3859f0a72454a149c69b04920ea414982fb105e247c45394168a43487c9199453231a48cc34d82492452423ca0a819d0cea1abc0368829105e209c4a5891f1292213445388510a4250cc2b1838105260beca0b4563a31a454c07a9229211e06740ae8545039e167a290c51d0a7214dc8a9923901ea158a037c6732849001e290923327de001c02f921500b6443490f83010d2a01748c68045238e01bc918819b27cd01be90f910d238e463410583010d2a01bc12282a71f72243c0c7915328d209d41c0839124761a6435a86510f31243e5399455156501bea0893fc800f48cc29093ef211e51dc90a8695281e01bc90f8061221a01143cf88831292209c0389415000e48c23cfc245281901be847918d27d651dc8c6921527de0114a1c86952462153424a88d51292243c413908f273201bc1c880272476454c3cf91c6a873423ca0a804500e620c441788cd123e237c4459438a8c31d6c3cb5439808a4634a3b92150d2a1254033940f283e055406b8a72a81f0634a3b92150d2a423c9f78045287207140b681bf2462454c013806f1062233446f849528d6503aa1cc18d28ee485434a908f27de01148c694612462153424a88d51292243c8e381d128721e7e918862d0b221ee428e92390ce60dbc3cf5461831a5054037918d0d2a20c441788cd123e237c44593e3092a48ec2a2869928c2507c1c0879d0ca21ad2a30d18d1062233446f93e324761a5424a854507b21e6aa2ac45d043d4fbea3e805f00ba463491493ef242a48a48c6838528aa5182a36c54d28d951fe34684e5092551f6a3e806101dd51f68c6908f24520114a3e8695271151b634a946d28f551f6a3b9214a8f70e14a0f547780c603baa39c1bd010d506602c941890eb0354010464788560bba290c647211e48cc43a852128e646340c682a7010e00cc8a99477246206948e354778d824854153808700624344019915300221a5402c8fb9238e07aca3b849511ba247c445947907020f9c1f4842903fe2d62a3cc059283d51de2a285a10b3e060c2f894758c3a18f2a39c18d054e021c0199153031e471a290d2330c8e423c2908874a8d715142a5923b28971a6499453e780a61534105849527ce23640048945108e0332290c2a70a4246340e0946e8a430a9ca2592150d2a0164a3590d10a4251be01b808691af454c8688fb9238e07ac52b82010bfa17dc2d14521839a071c03f923122a6471c2a680f5005607ac24a88d71296213408b851d0a4248e43398484a8d700c406f8087238e443410593fca897092434d829127be0e8ca254875a45221d4a35946ea8e31d1c91a546f831a021c01991530346471aa35c29f28d6) (q (ReplayFast.packedGroup 6 0x20e40474835906e023a409c835011d002e409800a9037206c00552358d2a01642708492a4670784a33523180a651fa914c59327951ac625086b0a43f09249de5215848e4f028e3c2492701094e3368252a31b01649c947e38fa21f8a8a9c61726a1040e0f28102858f092c163428f84920a3a146c249051907fe0f081fe84030784100420783c2081a134c24704d1099e123826684cb091c132428b84920a2a365c7d50d951f863e887e08fbf1f443ef47dd8fa21f721a3c24d068d098e12382628443078c110422783c6089a10fc1e3043d1f963e887e4875301941d446c180ca1b02886c05300b2441a868c4d50905423e1f3842907d13ef6289855c9f770584010415f82be120217cc0d300410bce17983fb05f133d62dd83f519ea246a7dcc6c30de93ede33d93e89b27116496e486590ca0fd467ac9271191294616480a09093017c14d88489283082c533488d919a223249fc5bf0ab924f6019805d02bf03e409e80210172180425a84da800f001c3e19231000e50049f6815e926f24cc49ac7410d51242601b83b2875309241d4932091fb09249de821e91af09241d186a105191bfe30086fe9093092442448d5924622fe4a788fc91434b9c237453f8a7e4efa441c7290d5109ce122827290a70914345944090a30914a3f830d280d057e90f815f0f86001a423c027035201ca419c54d0929205e12293f48ec316ec4848947122d1b5e345879e84eb02542ec415fa462423c026800709461a240af88170dae485442392290ec2151424a88dd11aa09d448f89491116209ca0f838107ce4fac8c6855b24761e9491c836f22a620be01380708ec3211c91486d7242a205c847815f106646343b09449102e51923b0c00709460004026800709461a244178827123e25244459369283e1e7c91d8381221a1d841f383e904362136214847490931a84a2146d7908e48a484788330dae4632419d08f27d6205c84780070946057c5454817a11e013400384a30d123edc0c68275092a124c307884d105220c4417894b119a247c40b89351116212490a824504e21e7c18182fd108e48a40e581c522a6463401380f501e2002c04d84b109ce023c477894f106521260038689092a15144239229038a46342a9923b0d420e8c42493290d52199c91c484d831a001c251800090931d0400348478f8a001a0afc0070d4a0acc0af918d055a423c36bc04d000e128c34483a1038a01941248fb90dae211c2a2849511aa2524413944722a603e403880230a72120401085a3027a17cc37f4847838a061c07c94488daf013400384a30d120e840e280651f7a3ee413a8ad9092a15143c685210b42167c0c38185247617c400881010c3a1a843ce85d90ca2235c266848282bf423c9f5815e8ac720c49da86a882bf423c00386a505660ab40af83810ac51aee9da88308cd71e2c58345638092001c34484a304ea4f8c24a923b0a8a1a8499494008a43072ca324275800e128c9a1415f84ea454c07a80270092001c34484a302be01cc1ef83e107b220a44188827238e37646c9894b119a252442688df10a24f8c24a81592476151411586a12652045c3b6923884eb072c0afc049000e128c56c83a324764d0c9f1415d838e158a046c055279d01be2fc8542800f023402292330a42423c02e805f00b6463490a910d048a1a5400386970d3248dc91d830d09ca154c1c8815c800f487c290908f00de48cc00382a70d6a1944046805b221a017c90a805d231a01140af8275072248ea13ac3810f31057e1808695048a09d44438889128a24fc4238853238e082c0af80cc8ab30c0434a824509ca19ac49e8941128a233446c88871092125c13a815501a101be0468521211e017c90a869500b6443402e918d008a48cc914947b111a233446f806f0d2e1a6491b923b09ca154c24b406fa43e48a4a14923300de1562335c4e50d7a1c9c3864559811a1484847804500ba463402f921528f6220c4a488a1111a23344a0805b221a0c0434a801924661abca13871f0cc21aeca1e92370e8e506c91a4521811a01140039233094248c4a0a831522a61484342869b0d2e485491b824514a2487a290c007094248c404692330cea0c548a99415008a1ad4290829d243e485434a85592476056c8c68061221a1b5c3cf4559811a011400384a1246248cc33a86b50d5e148490f829d242a1a5445f800d090a14ac24185f9280648e47de8fb90ab24634030855b0ec244342d082090c3a4f742ec808b099a43422acc695048a1c7c25c831522a650547de8fb9032233d4a0f827107020c0c91b8747246a19ac3ec893721a213342ec85590f3524de16c806d0dba20a44a5893699eb0c548a98191282a0a4245fc1c5117e4632290c08d000e1284918940324721eec914415d84ea03fe9fb8496811b001c91980ff011a48c42508521211e48541538037289a091402c8695010e1a5c34c818d0382071c91b923b231a454c2a580f507220574429893f111250ec13a484592922112046d233011a0a9c0e6946e811b487c919908f009a505418a9153011a1a1434d8697242a48dc1228a51860609c436bc8831292209c8e381a100d9056e026819101ea056a046d21f211e02340e292330cea1ad414e92150d2a0914357871f062a454ca0a804d1f7a3ee48e381a100da20bc48f888b114e1e7c138910d0606) (ReplayFast.packedGroup 6 0x8e46255195a316465404287a90d6a1a648cb515793624fb40af8007039a0dec9f2934325b2082c8ab80ed1f6e087c22b8007010a488c923875708ce32a28abc49b22ad4b761a08102936303b4018815f000e45549749347041619d4242848309c217e497481d3054e26c403c92e9054e00c405693f9004126c632c89b127be4b7411053f98a2a040c1fc840106820cfc23a83e2a7ef39ac9f38c34a7eb172431c53f389c2153473453418c5643f22c8c5910f7a14749a053e78c3a08829dec0f50056022c40c53998a824b329b4c697289948ae24c922aa68f12648c75157a492455c270835718194d0e24d9190a45b10241da5225a316082c8e2415f82be23d601880ec89f71a548e5415f80ba001c0af84fb11ea021c1d981c12456442c8e2862b0932138431f8e6aa21b1adc46c871f27cd23d614f82a7243a484c885869500a20c0427082712396221c9ec88f7019e19d40458483219e12e426c922f238a1cf4886887489f701740af800711ea021c1d981c125d248ac885922d238a18ac029868909c2124c46c88f70a0213ec39a84b9247248ba47ac05d000e057c9f9808501da23d4912829b09c2442a912c00709c2489429ad1110a6a1edc88a44cd812a13349a35225a1fa0aac003910f0c5648940d29399285a4da41d293bd1cf5489600390fd221e18ac9a148f580ba021447a829b221648b490e80530e861a2427ec49311b24d8c47b892f09fa434e35484b90cc6120a47ad3f52796434c91288f4a1a74f2c91290d2a7eb4f0457d862b034a39ac9b49398a7e7057c00393e50536001c076924725b2488c9f1849b00a6486434a830127df11b443a510d846613fa47ac8f52222441c3a1894fa79a463247ac94f0a0223d49b1910d231a4862886d10d27d71a2424946d780a21b5a9f4c68b04e1253e3a192190d2a472c4a793dca1a748448c690d327994f9e47b8500a7cb126c91653e389364442923d2231f6e491a911c49b24454f6e344874309264f369b98500a3970144180827127b603420afc00702be472c9e693cf07654f768c693d3a7ee51e29e7c29f21fa470c07691c100a60c0434a8271110e22947db941b23994f36003815f239643f48aa84e1195e4e2e14f93c0a3974b649c581c321fa13848e553cba21a443c91093bf242d4f0687e91c12386014c9dfc69506022236446918ca47319ec24151cba1fa472c8e180530d121d0c91c52478e861cf492353bd8a96445a9c5d1c90f92472a96cc49b2395455624c91c882bf001c0af83b322aa18fc65784e1221e18ac65a5155800e4ba40768fb728a6123e88684992442443c90b92d9247d057e02e83b7000e123c124815f010a03b48aa85a126d24ef4270910921e6119c9c553bd876e2bec0d19151276b119c23b8e1ca2ab0edc9de9369276a06c40d19154a77b4ef4270910f0c5606c458053bd95f639ac0d881a3046e45545d480f9129302a4010415f891e0a7c124805d000e4ba40e180ed0936444427093ed1f6e252429c815e929349241db915706f6068c9c0448f876e0174003848f010a25242d093692732068c9dacafb09c244249c2c46727094e66886915121e6453c9c9d2350d2a0c04446535195f6387411d8e6a9293001c9a88948a5f74bec3cb538b83464e1623b8ae892b74be49ad448f876e001c02e808501da443424c89490b424da44ad871f08ee123c88490f308ce068c576848915e1123e270938508ce2bb471b81a3091e453c180887492b744341db846b2726442487981a327da4e2c1bd911509e6256a9c9c4e1270a4e2c0d1914f0d2a0c047db88750e7a45629c5c74516314e161db915103464fb41bd922727030d5c565536981f24ee40c3845b26ab18749634949a442443c23384e112914d4631581b1268718fc5805341890a19fc88a53298bee0802889c4e109be444a990c0cf27b609c2974c499093648f296ec5c70a85223646f888d04e14b6634a846706024ae639e8874a4771a7c14752398926236447b92378a02489631185a0a1a7488c39a8fb72449256e1ab8ad0929f08241c0818492972bcc53e822b14bd252691092170602014434a887504e21cf4443923f27b2033c0458fb721a524f60de893c928f1a4c9c2455980a215624a2c05127b9250e02593d2925b078496c48fd83c623f2428c68d10a1249e25093e4923f0164a36491d8faa4ae248dc0470dad2466025879e922f01649fc491580b251ea489c243268106260d6818892031f449aa41f983b607e2108c1dd0421085e0ee82168fb71f2c3ed42518486094212ac24304a907ee0ed81fa83fb076c0fe41f583b607d20fbc1db03ed234e1dc92e88433077410c421583ba0852109c1dd042509be122826e84e3091413847e98f9a1fa2047c8d3011d21ce469887290cf234c43348c5924e231241ac927106923a64938900919b249c474485b924e216a40dc8cd103520c6466883091bb247c46e4843923e210a409c9431025239e4a188e681ef251c07b48ad928e22b2461c94f118520de4a7883691c7253c47148c792b6231a45ac95b116923de4a288f690ef251443b483d929620f2005c9490015192e496864a8b7724742dd48f9922e16ea464c9190b75231e48985ba918b246c2dd48c3922a16ea288c8f90a210fd646483f4909723141fa4839918e0fd241bc8c307e903de42580f6811f)))) (q (q (ReplayFast.packedGroup 6 0x21424a857b1539129689792a5094a18ac90544a580a61384952927b094a4ab424c8199243232ba252d2a524f612949ed523fa25e4a9491f92932416138424c862b0416051c9fb4d13828e4a942b0854d0932344a920d29309322a7291fc147225e093c952927b01ca43b4179920b05aa066c105804f22e648fc04281c72506119c5ed884918e148fe5348a9d04424f9c30f8aa50ae22a8a027c08b05aa00b4027824301ea07ac050800b1075243e0278845288a243c066523b8b8e18e291bc2a7010d205e34a8816a46b06f40e0928306a645ca915c05106021a2c43a522585d6098a911c4d525254886949867521a1486614f9258a2af0a841529156a42f1d0c94952138d3619dc6c9d44f051e099c6c98264a4231a0c13351c18d0609928cbc7c52559464e3df9282a3231edc95b5157a2ae4ab243fc84f10fd463e1db83b1070a32628c4c7c52505461e3df92b6a2f31f2495251578f924a0a8aac7bd256d445e414882726561c6c12a935f04e209cc20e834f056e111c887c837221b22dc1cb488d8d2a016418184df111913f6344849b09f9442e18d91098d3e4c7a17cc0f905f24ee2883c31b247520ce07a819302b1015e02b8832a1fb0f5c23850f988260ba617486c7012543ce22984729223224c41c48f580a648c4182945690a70cf41ba45918a82121a29ac6550de9024e04982c681a3013c06841f38d3a4bea068c20b01a107c60f881f319e913fe2fa87dc86ff0fec102435780aa214a0ccc051272505460a8881882bf057c2c8835706fe017c27f90f911ea0a6c884910b21fa06649c244ff86fe017c2c89155000e057c2c8835706fe455c02f946f23221a2402984e10926236447b829b280e46243a1923686ff0d5c2c8815f000e0dfc27f85352226244487c90fd220e2bfc0c7819b21e60c5488751078d2e154ca2e911692230a9c88390f922160e1488490fd0332119c56c945b15d114d627f837f220e057c87c83570b22463446c88f70a6a43f40038afb033644348874535854e4fe488544ff86ae16440af800709c214d427f91868a6b001c2c8815f06ae0dfc29a891122af001c27084ff89fe2bea488d23511b223dc2708911221b1adc2d0871f22ad14d615384e1280214d415392132716066457d453580a64efc9fc921c8a43148461c814b1bd114860a7814d183113fe734814f029a379c9fe8c3486ff0d5c2c8815f09fe43e41bf84ff0556057c87c83570b2243f429a818f033643cc290910e8a6b43e457f854d0a6a443a27fc00702be0d5c27f8591221a0dfe1bf93fd091d455e3118500a21b0d5c2c8815f000e138400384ff009e4f041058afb221a087c9f3845726a144361558c39029e4f7460c921924220f543448743184a124c11d93cc89ff1384a00448f951632cc0a68be286ff2a2c659814f192d0d5e2c8800706fe0d5c883805f27c600dc14f808686af057c1bf90f9091e1644003805527c61a5433a915109720d5c2ac85a10d6e513488b86230e3e1a5c2a99113092e4dcc27f435782be0dfc87c80070b22123c9f1831521e64fb488a8695054e442c1bd819306ae02342448aca86ff16441bf910d00be455614f88f591ea021a886c37f00be123c2c8815f006e021c14d800724464f949a192d90332082c23385a127ce11dc538437f86fe443407686b7289a3edc34b8752a2a300dc8a7c675090544463fb8c5089f70664546437f800e1384003815f221a0a9c2c8848f01da44441bf9213238206649f6831524360dec9c0914e86ff4434153815f06fe487491284fa86ff001c0af910d054e123c0769111279e082c0cc8385009e0c5434a8915239622248a8837f01ea0562888d18b230e46248bc80530d2a3edc18084672572464a886c007221a057c9a1800724460c0434a804f25b203b492393eea21b126c90c49b186024c82247c591000e26c42478499221d26c601b805f010e0a7c97445598d321ad2247c48f000e057c97482a70cea4d1c91080ed1f6e126490b923f0ab2490434b86b4891f001c915915501da3edc2474591936216440e693ff010a43f4885910908ce11dc65048db885a4aea424c457043d16462c8815f21f2443c2a689b1000e43f4315863f1cf516462c889b102be001c46d915722222124270918f221a4724922820b0aa630e28c7d1971cd1444600384e1222244348e4820b186944468bc918b276a462246dc15f1362236a886d3f3000d24462709179231e461c315910d2469236e00384e12796001c27093f3280116464d880ed006206340af800727fe43e4888910f0d12153402b849511b624449a08590a80f463c8c587c92321465e8c7854b232d50068c38051277e46229ffc9b1000e02142708caea7fb116c10f53f9870a4f726cac33f020526c60af8007136243e49f18499221e07240e693ed28a643cc885911506f6441c1ab838527f2444c6ca53f98d2e4ff2910c499244135266b881551a914dee34c9460936303b47db8031000e26c40e481c722aa4ba49158675090a120c0918079015a123c8cac2490041455e02f869b11f926c6076803102be001c4d881cd27da0dec8ab8675090a4dec2cc9453232a4fe489d91c52382473c270838506ae36566ca83b10d324ff6042944ca7f319d48ca80310906082c0428079015a02e435a86590042138408183f9080211c410f8c29168e) (ReplayFast.packedGroup 6 0x139426f912f01c24a4a9c2ca8700e54e063de92a4a6ff14e49a55373809e42e4014924d248f1a0c9a14d138a82344a63bc6752685033e067927b256a013c85c905920aa013463b84fb094243b49528025062a45cc9b98829104e4cac38d881724b21a6c03180d1249a0b5492282510cde0d4c9235373862a45cc02790b921da0094543806c98ef4ad4346804f2172013493d867518ee4964181888d04e24a4c44593e126864d46038802521d931de95a868d009e42e402680cf20b2415403180d1249a4d440148c772525034602180d0a6a319d49a190ed24f6013c85c924d005201c4414932b05e60b54922825118e619bc14e92b725060d4c8b9934780824e629a1c03d21a1491e94192b7053a4f7a909c66f248926c692680d18532484a067d27b256a013c85c912f060a033c94189b10e36211492392590d8246e427280d09363033c9419341009e42e493d8047256a209c41d807100da13ec876808b268645cc0c891b90d1a139436089b124b14d0e27d90ed268219d402092fb0906493425c82d501494d0602790b9004600a4013924d22e64bee151867706d6099a067c04f21724ad406790ed2682008c0148027249a45cc33b8315254a06cc97d88270002129c8689292a683033c876804f21724ad402392b9104e4bee9b192faa6434b3c91a92b6a5f713ec91852478d1e246291ac3552469033e02790b924f64ad41828047004a022c95c8827108a491c06752b9809e42e403681b3034e4a9418a9172a48f139495a52358cde095243fc87f023548969f0806c89f700f427d4889909e22220d6c1ad241548863e392a4a43317d498751cb80e24e1c13851978d1a31de26f937097bf19dc35a4a878342482a49ac04f217206740c8928306d645ca27dc04f2172127491042f9832e482a07fc3692449013e027803105f203fc94181cd09f61a2434a92ad24b20a9c02f808689f7013c01882f901fe4a0c0e6927b09f64ab415380e501be021c1d99293225e482c02f91b909c2082c8e5925889f7013c93d923509f6017c02d9259225e1b5c38d892f032603949494745925e24d227dc04f00620be407f9283039a49ec043829b01ca037c92c9293225e126c0cc404f809e03fc941829b24b249ec3a291b900aa0a9c956868b05424934876802d05aa244c43c871b0f3e44bc9958931246a13ea027c745237243b493d8a872526038c897920b0116082c027805f24b21a544a2404f950e4a4c17c80ff2506073490580e3225e1d148dc90ed24f605740439173006a013c9264a8789d20be407f9283039a00dc9bf4745a1da0be448480ff250649ec15082a70536493495692590cd21a2c922887926561c6c49886d7225e13ee071929303271d0c24d86a881ff13ec07f9197076e0be433a831528a64dac484917324b20ec42cc91b903260e1454344fba32e49ec152829f010a493492c84fb225e037c87682f305aa465c17c8675062a4bec9b544fba48e4a4c95c927b00a20c0490584670e8a21d207fd24725260be48cb92b924f631dc89784e109f60a7c04292590b4201443cf854501fd13ee9059197248e4a4c17c8c77225e138495c83b724f6416482a80ed00620ecc8dc84fb041601e40e491cb22e6496490c869b11fa49349ef835306f62f7a63bc0df21da016c17c919724f631dc1528085249a0bcc2d182d5062a4bee90590ed22e648cc0d1924183d6293263bd0ed248e4a4c17c927b0d22490492682f305aa31cc63b84f118f1490690590ed22e607ac8cb83b705f2416482a8035243219dc920826704ca49648dc83b108620e140ff8b54a48f4bec95a927b248e496495c80e501c643b4897808b00a213944d852fba4f6491c92c919725721a5c3a586b70d5e0a9407280e30cc64934876912f248a0144494879ea5d31d2c3575247a32e0a7c34d9246a5734ae434492aca5731a1434a9259053e491e9ef87bb256d0346068920aa48b00b416a935e8e8b1d1493d5241806a0a941d9523f80aa0e14139523585f2199c9f692b691f323fc47c51558d02099a5d6c33d08b20eba49ec43125d9236609992c48c57059408142f9927a455417c924d006a4a9493d905920aa0a9433b82670862486492c869500b218ac24c9293265a038c07285090a0e44bc87692ed0d660c040458697256a13940678d7327b215c446c84968c570be49269155054a00d433b8267086249ec315912f00b6037c043920b05ea100c9788bad2506119c6504bada1da482c8aa843105f24934952836b038245cc0ff91b90ac207ac2a68bac8c57415482c82f9249a486492c9155054a00d433b8267086249ec180862b252603949768c80929f01740e080868c57415482c82f9249a486492c82a50cee4a9493d84e1241618ac4a7871f0e621acc34b92b4a4330a9401a805f2425455e33b8264a2ab0be492692a522ae0be49268035254a099433b868122aa4ab2689d155254924f695682f9249a4a943de92b70f9211e494144a5a65624c435442f9a54a1294071929301be093c179927b21da0b5424c920b0c56016c01b8d1313b234548dc8c73010a49040d2917305f248a449e8480894b44bc252929301ca43b4045927b05aa00b412782f3247e46e402e8037254a014c92292ad22a212e4052883b10861c6c440935f04a2190c91a879f2432021a922c9130d12127c43c8c7326c6)) (q (ReplayFast.packedGroup 6 0x12142408683097249340518885123249ea051c04f2172009441e932b014648d412a81e925060d240e5813e81ef140418a92a5009e42e425080c524b21a5433a912f011600940208105048a011c8299057090612e49ec8829104e20f440c871b26c60294051827128f2015c24a8423060e0c2c19d854701ee212a441c35304a114068b98501255a220c93d490f8d064f2a47ed30b0aa9220e0629259009e42e4013912f108b011c36b888b27c21d7e25180708a03013c85c8027018a49648978047019e1a5c34a927b0f3e222c9f08071074f127494983998e964f221b8c74b2525045e337835900da03fe43d8254818f00fc97d40c5818a4ab40639283053a03fc35b40c7809e42e40d680c5255a031c926912f01fe033c34f8116862f187c96340c7818a4ab407f80c7019d0bae3af8346815f00e42a08021090e02bc0a14117809e42e4014804700da20a49959320818f19dc06340cd8cc61aba063c29926cd031602790b9225e033c34f80cd277e03140c68001104e482c063828f289e0bec1c0811723720e748c441178416243a063d3bf009e42e489780c5031a00044139363008e0034344849309c24a4c0638029004a4934876868321a1031e34493bf009e42e4062818d0002209c9b180652372015c08b92a4818b033402790b9019e1a7c82c905506e245cc1cc924d018a01941ce828f289e4a0c18c8317074e069c209804f24f6482c073846700760bac544842904c503169df804f217244bc023837122e6009c0388829019a033c8dc819101ea25ac40c8a8d018a031c5338a850632087a1ccd3bf009e42e4897804724f60dc48b9802700e220a499580cd01fe033c34f866926ae0954489928306920e748dc819115220ca454283e705060e621cec0650742513a1b8d3bf019a013c85c912f019e1a7c023905920aa0e7403280f9051e513c18c831707420e9c209928306e24934014866900e220a4995923504aa4adc1a4933886e300fc1b88263086e1e121ced3bf019a013c85c912f008e46e41ce8501108a008c01492112499211602790b9225e011c93d80ff019a4efc8dc839d0a0201c4414882b265621dc422924d0082244c9058399032e082c00b8a9102760cb40f4823c908b4efc02790b9225e011c06691b9073a140401f92108a034adc33383490a0220a4995888304aa2112441d2b7009e42e40148845a49a0dac8c94501809e42e40388001005224d4926439da372033402790b9225e011c280924d005219a41ce834906de09549418881033a48921cec041073a46e402790b9028214ec9528561124d140601f868106e6099a1cec017073346e4066804f2172033c34f912f241623f40cb8940851b00f424040cd809e42e493d912f019a4a9408b8029004a49348768295265a4a0c26a92170739045e08b86630cd2199c9e6924c822f013c85c84a30d1244bc023927b00e24f8449b40cd809e42e42518689225e011c93d8399104e4d8c02b91b900ca124c2709293092a151442288292656033c34f87c925060a541d0924d263e50b4121802912260d9417d9173059243b40d4856d007a135408b80f300120334104818a81ff013c85c912f24f6011c38f80ff051a4ad49268295250645e41cec04f2172011c95a924d00861a0c2428537230d045e9978819022e02240f480be8733013c85c8071000200a40d9938b24990d96334924486671a0c0218486851b1c7c02790b9008e4ab43568299053a4934941802908d24ae4414882b2656229491a8335256e0b54876803d090a14dc91040ff8e3e44bc93d80cf01fe4ab43a59293051a4a0c02790b9008e138402790b9093a4d041998070851b013c85c804708d20a3403291b9093a13840ce8001066720ac47b85010c5e482a146c04f2172033c34f905920aa0a3c17d8333114e4f8495c8023005226c207fc7c5009e42e438f80cf0d3e011c82c905525060e64146944f06320c5c00b800d256a493407f841306ca0d1c328826687334a0c02790b90e3e033c023905920aa0e741cc8883062e104c8699351008649329a8c04f256a42e2869c0ff25050da6452833081ff013c85c8047256a493407f836921da098c16490d2a56b1a2425192b491070e641ce80cf0d3e013c85c8047051e005400684a30d12220c92692b5805219a49e04883a0b2415444182c921a643b407f9372a1a71a2402790b90946009404593d910524f8441e893321a60292441c26304ca0da432782c7858e104a343c6750d6513f632d864f0f05033e067804f2172013402790b909fa43b49da893327c24f6a067d2b5276a033c9569351249a19a43438882a7b300949e7c04700e14d4695a80cf255a1ca49ec92a526a24f8449993cea7b34d44413871b256a013c85c93d924b2012c40b927aa7b34f649a893e112664ed495a80cf255a1a1c35486630cce1f2402192b725060db414a8266a6a3013c85c804d276a013c85c84fd26a14f6e0128070a7b3033c95692b50e5a49ea9e7d3b5256a033c95686870d52198c33393cda56e14dc9e5c04309090be617c8072a783158c03853bf809e128c85c53b5809e42e406784a3255913f606792ad009e42e425184fc90ff21fc12a5393809e01c485c4a87809e2a1c85c538b852a4a0a9b9c2e5082513f695a80cf255a1a1c02790b9009a4e2c9b8802326e64a4c39584fca717) (q (ReplayFast.packedGroup 6 0x22434b80cc85ff07c40678089047a0cbc0578697009e42e40c883a683e31acc06780a3067602241c19283053a496434a927b047a07b4121832f015e030402790b920a6415c38f874b252601c49b888751052209c41584dd05fa0bfc38d88a528f20cd416a82d303e203d41c58819102620e20f8c3cd254a0cec044838325060a7492c8695047a02bc197804f217201c44139363092a15140f6905320ae46e488b81c50cde07c42cf43cd8146022419d8383250649ec0f686b3009e42e4067874b25261c7c11e80af065e01c441588a5066a0b548768877104e4d8c14e92590d2a21d417d80570c5246e40308686874f01cc413871b035a1c5c32786ae870708f40f6824f065e033c05180af0676013c85c8353034e01cc41688bd070611a493d4383876e0f341c08143055108f606780890d2e013c1d390b883db033c0448697009e42e41d38089067649341519283009e42e42319173034e028c14c92590d2a49ec19780af20a6415c9c98943104e20ac17d82fd05fe1c6c9b18877114a51e448a918d092a0e041c191b90a8a0ccc104920b08ce08f412081eb03da43b441c889305c6038419a84f52525118e01f80a301120cec14c92590d2a0a8c9418677065e02bc02790b920b2415418a8485254a12840d99393123e250c41391b905f61c6c9b1806101f251e424a93330702151404b8333043a14fa197c0a301120cec02790b9004600a40138025268249348b990ed2506091c14c8315012213ec92c92a5123e46e415cc061259108fe29f8484835b02bc05180cf05f60c6c92c81598d2a09c20a8c0af272504569bb9244815f013c02690b88113013c85c804d0111023e07d83468113299c92692ad009e42e40448023004e45cc34184850a72344a044c04f21724ab4251868914ce493419d80a3019e4e4c414882710561c6c9b19445114a12540d680af028e015c952808f27d24964031831b052a050c93d928307021efc95b86810112073c905803f06e6119c13482c9065d02260518089041220cc0ac917301e60452044c97101ba29ac044815083e314dc95b414380c6442a08ac53b2649023e533924d255a0cec905808f24b20a548c4408fa55a1a2402790b909464e4c4139363092a02bc2a7871b035a124c30793e1126620ac43b8829107a028c06080cf0e02414c82b824528f2111c1c5815502a6002c25882b924f6023c0f8823e811f12c4047883511e616ec1fa84e70c4e118c12040afa416028c9568689009e42e42518a67249a4e4c4139363092a15148dc871b015e4964a3c838127d20bec199820900c220a441e932f105621dc9f08933035a050c941942d22e649ec23290ed022a02449994115a1da013c85c871b27d20bf48dc868909464d8c24a854528f20e040518061250650b48b98447048a124c060905301e6002c258808f106a038448188bb25260e5c0c983390cce045408d81ef0ada143c291446583d608fa199c06108ca062a11fc04f21724ab4251868914ce493411e823f06560c9c35480a70cce15cc25c92b7254a14dc1994143809e0cec1db82b0815f028c0308a67249a013c85c92ad09464e4c413871b0d124d8c24a81ad105a22f44158877105220f419d80cf22160c6c14a927b250602bc8b98143003605cc06e414394ce493495687bf256e1a041c080a300c2091c9058467079a0d240a190ed0076498a0a1c46703d608f410480dd001e02245288268815f299c92692ad06760a5494187bf256e1a040518061048e00fc1b980f904d202bc2a0939d05ea10dc0a141ad8a8a299c926833b009e42e45438a892372140414a81ac8a03013c19d9259056251e41c0942d0a012a2619d804f217206740a7928328f20a5492c4a878146018c03092592372053ca3c4a67a55a299c876804f21720134251927b150b00a49bb836494cf013c85c804d255a028c93d80e1242e4ad24d8c61f044525ae885831b02fa037249bc311113620e239fc68b0cd21d0c35446b3a41611b493d46878146013c85c809101ba482c10481af04810cee19d924d019e1cfc95686970d0e19bc49b4687819e1cfc956927b01460c2c92c8695009e42e40258371067649340148687252601c4413871b04e20bf417f9363092a51e4414932b26e2137412280c120a6415c9bc8255248a0b4c193833910960fd465088b9106a11dc00583b702a60e5a343c0cf0d2e1d2c35986630d0d1cfe19d924d0cd21cfc34392928e7f028c19d924d019e0c2c92c804f2172012c39f871f25691cfe1b8873f196d1a1e1b8804f21720cec9268029019e028c1859259009601c4070882924f643b4995924486e3013c85c84a3255a033c34b804f217212741b8868692831d2c35949358e9603c219dc0cf126a0cec9564937a7be4ada49ad18912360db48c8491b8d06010c13341ad835a4a0a280ca8722e50cee34b8bde8617018c88340f791520d7a062c65b0f05028e28080c524b2013c85c912f008e414c82b80a321da03dc95283150a724ab419d924d00520c2c03884a924464d2a185c66900521a2c0238829104e4cac38d891304aa246c9f4827306721074183830b124f0a4c44782e08677140402080f7254a14e4341848481ef140402093990f724ada051c501008203dc9569399256e4e0407b92ad0a0201049cc92b70cce031492c868b009e42e4897808b0a72) (ReplayFast.packedGroup 6 0x141c27485db0bea4eb454384751d7a3a9c76f8c69198e100c30a84ad035a139c47788e3097a34a425f42ff82a610ac2328d230bb617c42fb847708ea0edc20182ff0fd637545eb8e171d960ce4210876f02260d7c45888ad104225440fe87db1a53026c36682f49a470bfc0a9842b074e1f5c9d687eb1baa2f5c7458ebf18d6122476a861b0d7218ec76587810b2e1da4089813f167208a48a54d17821607e2689d30106bd33863f58b3889eb026c17941d98a0e1ae45ef415383b210a4232850709d22a1c0a985f112021ae49d68bdf09ea3af470a8edf18d2331c76984ad0c2a11240d6879111e3139c47887e897bf398c74884891d3913ee09c92ba89eb076417fc47707b61fac67141538a0e076421481530c6a17dc2fa93ad08ee0f741ed82ff0df62f9c27d8ce086e31b545ea415383b210a454384650a0e13a45ef81531a263aa20a9ce6d0a0e07642148bdf0df6415c0a992bb025611dc2cf82ff07b60dbc27a415389d2119428381d917be39b482b86fb1a2e109436a815320b211dc73a8e031d860f6c3c6879b06e1345e68b8d23091234a282cc5eb0ece1f6c4a988e70981054e0a9809f176212245e450579d7a3a24829c4891da539b6274850708ca07642148a8717be344c76f81d909d2141c2328429150e2f7c6898ecb03b213a4283846508522a1c5ef861b0c76165c2b38d131cda1d9c59186d51a6d39b62838ea89a27344c6c5c7eb1d4d344e3f58ebd1c2a34d47648cc70c2a12b4225878b0bca1fa44ae88e3097e026c04f819d17a9331e75e870b1b1532fe3f58e8897bf10a43f0877708fd2c8e75f8ea91d962ce425685e5097a239447f8529020a043495d8bd68a1b23144b141d988ca141c28685f5085e1f8498786790df2196c0ec87831bfa37b42fa86b9091238220ecc5070a1a17d421787e1261e19e437c865b03b21e0c35c8a919d7e24e674584891da90766286842f0a0e17d43f0930f0cf21be432d87830a1a17d435c84650a1a10bc2fa87e1261e19e428386f90caa196c3cc844b0f9a2a1c36181d91b0234a47598dc90e160adc30a841d06721e2c54841d988ca143421785f50fc24c3c33c85070df2195432d879908961f3454386c30ec618443c881d9115224e42448db11a2e359c544841d06720adc548d05d151b4e9c3f449399a4636f420e8339077a0d7c08292bb198e2efc085847707c22c620ecc7910c221194286842f0bea1f8498786790a0e1be432a865b0f32112c54386c50fa225643f48a8903b212246ba41d98f22184422589590fd21f343858d231b7a0adc20e83390aee0a4c0ec903b0c6624e2544ce6d0e16359a543c45508e924e631d852d0bb11436283850d123f3a9c45ec7eb1d51189e2fb88da8a1b189c28386fb08ca247c25689391c2a374c76f8339083a18542868bd50bee10b410292bb01c2041445e88a9083a3b7c23a847708aa115c1db8d8b0e3231a41ad870b0196447416b912c917b112c3e6847508aa115c6c58c69056e0774149450d88ca385422587cd09d207a42f6809f117a3b2428684be94cf053c1cb450d8be2076c20e84651c2a0ce428388e111d64b04463829310ce143415b81fd1b1604140858b370b32150c33f9343090601fc07381d10182036c0a3821918d124e648f8627127229463f58dd49273109436a85eb095a13a449c87690fb6254c47384c3013e1fac5eb497183b607745a6494386720a4a49cc4250daa17ac27485f7085a081404d84c311ce254c3b487da923f189c28384e91b7a3af420e85eb0daa247c757876f0fb6254c47384c1013606740a9491f88ca189c75e85070df617c448f86b98c361ae248fcdfd1d7e1b5475987910f36013a45ec5e5083a22f436a876f0fb6254c47384bc917b17945ea809f113e150425f489f883a179404f8877822607f241cc0db26a920ce2cc85f10c7520b61f084768d73164c31d46b381b60c8a343c89f11e5189e69a87eb1a6d150647388628a0300d404344fb98f632fc54886d523f608a45af44f598f6333c36a876725451196229847508ee10bc1ea8464896344948fc820b235d119667187eb19c1118e25b85d8879b254c47384c2874f02dc102438f90be215a1c1c2ef05821bd219dc543065f010491c42ff85fe2c0c2c18b2285ff163c35c42f98cf21dfc32d86f48483114c11fc3cf21c508f636a8ce083e309dc18e41ed87aa1ada0d6cebd0196362a0cec5f71271054e6918e91013e2efa0a8c2291761033e2fb8204819b114c87e40af8096128434a807326de1252051c04700d9022643d8000809f0cec044804f0d2a496414e927b019a033a027c1f1047a07b419780a3015e022419d80c1009e42e4829905702a246e493d8115019e0a7492c82f9048620a4413932b0e364d8c9af94790926125416982cb071e0e2c0a98839103212c440940cf8146013c85c80af047a0cbc0f881ed237249ec08a90ed0122093c19d80cf25060aa40ce8063063601cc06e882b0412038443b92932416119c317824082a349ec066c0cf01460544413871b035a03348b9806103e208f40f6832f015e022402790b920b2415408a90ed0122037410e80390cea133411f41f1819a45cc0f6866f268e4ada0a8c23d065e0542066c1ed065e02bc044833b009e42e48299057047a0e0c941829d24b21a5417f80cd222e4e12066c1f1019e))))) (q (q (q (ReplayFast.packedGroup 6 0x180c61d8237168516d641c8bef276a309421785b518761d8c45593b5184a11dc1db93f314e608dc5a192bb020a0dbc9f78c0a8b6b217c21785b51686027c2f681fd08ee4fcc539810b021a302c4808c36a7e70f845f145b5885e4f743b188bf11c64c0c95d809b020a4fcc61b85e50b6a14942b3856d0c76186c61c45b58bca16d428784c3187213a49cf53f3a5760414455812d09f629cc60583c927df0d7c19c847508a630629f2c6d50bd61f6a9f1c43b261d4f7e21d8202a7bb1b3498753cd87b20aa29e5c4ad09854efe287856d0aa94ed63fb8c40a74f167c9cfc61b0c794e6628587e1272718f431f861b0a76167a9bcc76906bd3a26285863c90734de441c8e89101a30f29c5c28327753a2641c93791d12200c61f4e89a6f220e421c8e89187608e46be8b428dc31ba43708660a70b01fc07853818c2a30d29bcc83918824de43fa8c3aa6f320e46208c2508564de461f8e8924c54de641c8a88a6e710ac23a536f8fd630fa9b3d26318814d5e1ea8470a4c71fcc61e525987ba11da544c7eb188120e641c8a8926ae388c9319258a6af45cc9ab535d8ada14949a088faa6af24e48dc932524454d462cc8e1f0b2e3884287861303ba4d064639339895a3872992c4391d114c8628385f30c714b2605992c8a61718fc980c50b23714bee34d86aea59302ac01052a38b92136a544c22b151220e449c92a3087245d295cc4db256f19ec24252ad918a2552544d17315114a964118902951308cc1158a88a547200c4068bb31d122ec2949c5f50fc14a0e25684bca4f717c42fa8e1f0ece389a931c4391272180c1d352599002389a926c4490c2605543c68219072e48d645c886ca44b19fc24152239c4e48863f58e28a37709e48dd52178fd6389a8b9c43722e5482e71287ff1c4d13d612784f4a3f7145408151bb81b20c728dcce2523271fcc71451918c3618ea8c4c41f0ace165c2cc81cd1c42387c07881130a1e026c29281fd230f219c48151798a1618fa8bac803176545ce2fb83a6927324e45cd8233175d2a2654493031647200c74248399072445c591512f8c2e032c10c512d8cfa099a88bc47707c232ea885c25706ed20e63f98838a20f10ac5434e838a26157a41cc839164610ac23a847708060f741f090ed0fea3a0c87ec6ed05ea0bc43ef80b322a943b63f587f51d0935f605b9302951302dc5d74839964635f43f988390856033423b83dd1512438e31f81ad8a1606b2544c5970b3207143cd87810fd62a226f4c78b1bd12a266f78db31cfe39dc3c581550eda46fa41cc42b019a11843eb85f5261e1bb45d88ded10721e2c0d684770c7e0f742cb81cb0b3236c43cd8e7515121c640899174a1a7186c2cb863aa17312b4273505da7ea136a82bc13306f12efe3b387691b592c8e5918bbf20ad416602d80dca0af2c0c6fec7f3160d2efe2158b23177e37f45828e898bea398e376930e9bfb1fac5834bbf88562c1c580822d14ae0e9c30187ef16092c8e0c6822f045208c45918bbf1cc637f45d783a7016e17f430181ff08ee3a1c6638deb031a052c23a8a87080635947428e7320a60bd417787490dd20dac01f8e6b1b5e099c0a0870b0ede4e7c07c91ba9bfb06346fe84770a1611d4543840308a6414c05b84770c3211445be8b8f02962d6445d88711d112d661db8b5907b62e143c592d6a0a703b407882ef00b6140615085009cdb1bbc05d82f49cc7398c73687f31afa2ec275ec78b072d3a2610c80cb175139b65d78e83074e180c3f68e84977f2a345df85f71c45398e7438dfd976a35f605b819c9a474b2c2734cc788a611d25dfcb23074e2a32591c42b086e2a369ae8a8d046a08ac5394a8d95d208a461249718c3a4b4249cc22d0456388a479c7cd0f2223c619c8a8c90733a2471285a7885e2a1a2a8c45d1071119634e879685ff032c30b87cd0e16139c47788f3103e230c4398961043215443f441ad8a0e13a4232815308560bfc69183a7035a37f46fa8e151c2e2e54256930f0c2a17b454393ad0d9a353c60f80cb0e160c2627388ef03b3238c25e41ad8a0e054c2158d23074e06b418485a709d22a1c9d68475087a076435c85ed177e24e45a6430986122ee42f48e96861317942f68bc4835b054c215850709d206b454393ad08ea10f41848eaf1d2e3b2c6be8c57095a185406588f08613054c21582ff1a460e9c0d684e9150e4eb423a843d164611dc1db89711202076435c8cc71d7e2efc6268d751b7a3acc3e6878b0c32107c19c8155072e22dc45d88b9106e21c44af821906121fa2663c4ad127230f42448c5c927324e40658cc69273185c49c88f1198f359c2448d8091e31e2c38588f096473af47448ec90d72414a0d6c153085611d428e8d2305fe054c215850709d206b476f8e8b1d7e1f8498787630d9a122476a861b0c76159c2cb8b22835b115c22a843d02a610ac69182ff0a0e13a466381ad18d23114626930f095a18543668e630979331e2158cc7261e1bc428e847e835b054c215851d1a460bfc28381ad1d7a4c3c378847e835b054c23b842b08aa10f420284030a3a348c17f850709d206b405984809cc723844ac8d289c071b3426141ad8c32147417782f50cfa06b470184ab095a3a9c5ef87e10c360db43ae87829c07139c40f89611a531e2c3f441ad818206b407384790fc1348e17f81530856) (ReplayFast.packedGroup 6 0x4ffc101809b015202c4082811f1b3a387c0108e1d09da12b426188e511d6233445688ff112e0d843f0876327dd0d8603c81dd0b6e4d9c1b0824f19422bfc6ec844906720fd41af82b7076e355413c82a895ff0f6413e82a886c30b8c1f7836092ab200471148c5900a3892192c4ed1c390c8619284030641147e096923288d705442da883908d608ac6818423118a176c2f985f51c36389c3e586d50a3e49ec3ed93511299147e1158d03118a176c2f98e1b0bea389c2f88e1f0a3e18fa4a9c2b705c1147e36a87cb013e108c0ee84e91c3a185c25684c311c223ac47388c710ce254c0fe851f27c923161158955261608ac68185ed084607742cc85971c3e38842878613118a389c3e586d50ece1f6c9a0894c918b388468186130a1e027c2f681dd1c5238743e684510f1212b446288c712c6217447087e9113e137c6ce84c3086a4f724aac22b1c36141c4aa8e271c5218fc31e85990b921fcc71286eb282a1f724aac22b244111ae57f81510b6a077441c91890bee50742358d031b3a10749ae8e27222e500470f876f21a63884309850f255a255470d9451257125567138d9d1c3e1dbc20e93e526722552956c7cb0a0e386c70e93e5095a4ab299cce271c3e1f2c0ee86130a1e4ce44625401825a16640eb80851941445e2f385eb1c3e445c70d535da83a367450b85f703ba10ec981940d040602e405480b1020a047c70f8e1b004250046598e211c52184c3e6850f0bca1db49ae540180f2179404d8d031b3a1074274850b1c4a387436984ad098623ac44b8c3b1aaa328413c82b1282e0aa2481c50f118d208e2fb863c88d720e42da8151231217dca008cb30fee50740ee846b1a3636d474084190c2645d421d940d2822080c0828e671cf217943b6850f0ada149447d890310460d7c1f888c7095a39c2a00c7f70a16500295cc5f701724ae499454178cee09a295cc129025a4ae28c4d40f1735325e3c493be95ff05442da9189282e507457f941b192d2bfe2da815123125074a0b8aff0456485aa0ec5f71209505e8c481510b6a17d49ff9417283a1fdc5cd541d87be08ac65054178b6a0544a0b941b845638a2a0bd1890bea2ed49ffc12b281946260a885b523124ffaa0ac4db016a4b32a08cbb5280f02e49815189a80e462411585f50c7e072ca06940f8fee2ed2a03c50b280e4622a06c43b2575501e3fb9401901a3a2a8c4c5f5231210ec95d81cb261546e63f98e24a31336745cd91b90a1618fc2cc8e1f0bd21db48c453ff82a24fd6911917590061fdc7465117825a32de05c820090df239c4374cb38c36165c31c4c97a2ea2e6a0a8c5b502a2445c41693f5196610a465b847707ae0edc2858c970c7d4ff63b4876d1ced32ce0a892590b6a054488b93f5105a32dc28580cd08ee18fc1db8c97839a165c07780c1191a325c6598339249932de4168cb6a7f30f5c23b53f78fea200474653f5905a32d43fa8cbaa7e71dbc1af53b58a32040a9d2c42f01994e66217930e95b31864228879115b1445e0a887f3222d4de6283863ea6cf1d8c3f052bf90161fcc74346878cfa0992188c0cb06221a1c2734e6b88aa4bc26fec423113e1dbc433895727c914863f0930f018b19e406286f882a3148441c85b502a237f411887f31cd546fe13c828307cd39ae743842d0bee4aec0ce8d1b1cd6443e3ff8e8c9cd71c7c3f08a87272639c438c8d6b01c21c1c065832922392ea626184ad1cd52e3e165835a96fb0e84032931c8a4305443f98b7d0b69054e2148a8682a316d40a981510a422df65da8229160d05460a88b028a4316d40a98839221e14842fa8b7c8a4320e42da910f02a611dc285863d0c3614842178b7d95fe08a45acc7eb16092bfe3f58bb28a4316d430c8451150e11d42298b8f15fe08a42908ba916fa1e2c3858b59274a1fa257fc61908a22bec57f8ab30cd6032c3858ad982aa2a2e3f492bf0431054e41c85b5221e10b42fb92bb020a054c54e8b03150e2bec5838ab30c2e032c228870b056e46fc4ae896112c622ac44d88710626086423b847515160edc22983db27322b645638b05071610749bc51bf95f62a1c559870b0fd21e2c6638ad882a720e42da910f085a17dc95d91bf0fc24e4c2858152a37f46fc65f8e8aa37f10b42fb92bb0a162a1c23b84750c7e18f41db84530c36167c0c28521027214ec9b3879b1be23a346da8e810ed21e348df5367a6ce1fac6b48db31cde39fc19c80cb24994d9e3f58deea21f4ed49b38b011a2a3a1c88787eb1d09443e2168e8708a21f340ee86030fc22a1c23b8475257635941db836f08a60adc6d78deb083a1e2c0a58339221d4ed611887f5160d4e0644e8310a6cf4d9c52b822d16014d9e1148231175d2e3e56c8229171d2a2645c884a913b21c444e45b58b6a2a2461f5309a7ca4bdc0fe46b98be21ae25a1c3db08ed16d641c8bef0b6a108c5a1841d1816180c9da8c25085e4aec3f0836f08ed30d6340867d0fc92ffe05c93088b6b16d49da8c25085e1f8c37593668b6b4ed461985b512ba30942178c41198e3064225878b08ea11545ff8c3527021fa261ac70b186916e61af88a911620a4c47485b90a494fbe2bf852498770adc19482e08b6b217c41c8bef276a309421784770b6a1f842fa86030bf630ec5a18c37046e227c53983dd181516d69da8c2508ee4fcc53985b50bea)) (q (ReplayFast.packedGroup 6 0x1a6c34c804d1f924014a3c815b00ee0e047bd8fe5038a4f5a3accf1d1fee3ecc16d8f5f07fa103c17a85d70b8a102c26d8feb268a12ec29b8fff06fa0d6467943998cea3ecc7fb825310f219b412183991fee175c2e685c50ba624747fc86610d7a1a343ac4089806e3bc47f784a10111205643d806c811300dc77880411ebe3fbc0d480431f660224129425183d63e62050cfdd07fa103c17a80a104a1190e0f1812b1f5109460118043006e01047aa8fc31e063da41288023009a01b40d08fa8891b01240c8806c84a33cb4414882726564d8c9af825106ca220c32186630cde0d2481f9011209e20542469034902b0ff429b847f0fc61e02246c04d094206a43588c73092a2a7482a83d90a8a512a245c08b014902861fe840f05ea3f7445380a1006e50447e280411dca3ba416c81e103c604ac0f580e7281a2dbc17d831b091a122c77682711252094a339c2a70d6d028605088a71fba008c2b18f290d2e19cc24e83991e4119ce011804d00e220a499593e31e3219b47aa935f1e3102864538fdd004619cc02680a10ac63d3ca0682fb06363f5c34a8271110a4cac12980431f81158e02687370cca128c34493c08143013416c80230116158c02180411f823d94121825310f221f4440800b107e4f84050810700d9158e39b866509461a242b193d88ce70b644538fdd00460ff420782f50bae07842e2840b102a093c121866d248a21e444093e10ce63ed426d804d022a01b424e902b00820df47b1835916ce33cc04e810700153ed668788a68ce719b4922887d114a22cc7da86730d2e0b64357871f0dba200c19a4fb5808212ec25c866d248a22049f093450a6e343c7b1901d035212840004d0f8d2e0e6240ac8a703ca079c99982d907fa103c17a85c51a1e1f947e388150d2e0e642eb85c509b61f646904d0f85b20ff420782f50bae171433988151f6a136c003849d1a1d3ed634b92e8902b1a5c25d8399000d1d663ac8814914f4d9c17d8fdd114e3ed4a009411806e3b82451d32b1145500639382d90662228c99582531f8b010c01b8eea9f6b00dc78248a7881e10149b3831f05f63f7401193e31eaa229c336935f10fa2294198871f0e6e1c9c821869b2791229e0118f551f8a1c9c19888a727c201047ad8fb5009a01b27dac1e503c606340d381911f6a3dd41d08180a6cf4d9c9eec1e703c6037407353938096205a9b3c0371fb94656182833098df0c0c6374fdd83ca079c9998fdc9eab3d549b38f2c9fbb50048ca83fd081e0bd40f2840503ce0084124831f281a3d049c98f5527ba3cb27aac2d505b23f0a7a0cf41060a0c047ee4f418bae17342e285d31e820c0c7aa540d83ce078c06e5401a32a0ff420782f503ca10140f381e31fee3c747fc8fb305b60084124831f1f924e4c18693ff81ba3d128cac3fd081e0bd40f281e703c646547fb8f1d27c63ecc16d8021049226947e4825310f21a5402c871b04e20bec06e89db01963d129f1c1e503ce4cca9eecf1b1e223c6418082d7272546569ee81e503ce465416b82d926663c629a0c1e703c6037417d91caa32b0ff420782f503ce0794010865326664f748ca85d7080a171424184db281a26ec9ff8f1b27c60ab4071934128023c42a06c1e103ce0794010898f03c6269499985071f2a08b44ef540186024e4a9ffc1e703ca00844dd8653090612e432e865926661014336825310fa22cc9f182ad01c64d0438b871f0a0a1b7440089dea7c7196432992e8a7bb46542eb81e50b8a079c7968fdb0042091c32986591f86120c26d93dd110a4cac1b292e9207d4f760f381e30d2a01643cf827128123d4a8cac1e503ce46529c9c1e503ce2744010536785ae3c629b0c14d042524062fd843512014d7604f81faa6a309dc1ec82b0a683092c124831ca673178c68b530ba60600e459152b982ea05ec01052ad86e6285a93dc2c30645488e2ef93caa4431b9c36f86609cc31dcc3bb86609a2b116c30f817d04452a3632b864d0f05231622d8169043d20e630f816b044116d630f816b044511ae22d8179043d0d86305860d186105462c48577165101d63a48074825720e409585b5045e39842da8839045e04ac0a88a8d08d60d842fb8b23118a34549c951bb85aa0d8a730c8031609359613b83209a2b142c9b087fb160d20e641c81510b6a04ac546846b06c217dc71488c5242d32d636284b6975309dc1f54a2580f603ba49cc50f0ade149241cc151244624e40a885b502562a3423583610bee20e249cc1510b6a04ac23583610a16464c9b043cd8bd60f349f24839a7262c8a235c23104662ba21b0ce23045e2c02095c1510b6a20e4235893906c208cc8dd812b144a4c0c28f8780944b34540958daf0ec6289404d80b9015202c47308a1710063a14301843b1646080c082811f1ce600842f28cb500f2200c74283c708322bfc6f5833906be22bc44988e727ba254c5d48d6501b203ba591c603281904ae219812b2576180c59151bb86c224e41198ca116452ea62748ba892a710641938952a3130fec1fb91ba9943180c462c43b0fc10d8649c83611c3602e446285091942255604280f0918b24e471180b92606231471343619272340c4aa83610d9a1b5471391178c064f8a50bc68104d12556212841d1c4e367444bc60327fd0d8671185df142e340c49c89551c4e180c21d9303281a) (q (ReplayFast.packedGroup 6 0x3bc44ec8ee300c6041c1fe840f06620bd40228f031dc20b6433886971dd6094c43e88a5279212ee7708f0305b2175c1fe85c50e3e1d2c19a8ef909b64c3c25d88031a411a1e0058ef113b23b8c0318107066201147818ee105b219c449a86b68ce33bb47788f0508d31c9c4604331820e002c4ec8ee300c63bb40308ef1081e101433883310e3e211c782831f06064bfc5144331820e002c4ec8ee300c63bb434a8ee11de20114006833105aa1a1c77582a31dea211c7768ef11e0a0c0c23488748663041c00589d91dc6018c7768ef1008a230478286970661211e423810691830c0c460881686631d1c36180d90e2d041e078800b13b23b8c0318eed1de23b8419883031e0a0bec77f80611dce003420783fd080a078c7748b5305ea3c0c16c87370256127c77d81070a1211d4996846d055a31c2083c1e118f62ddc15682b103d6041c7724b5398de1b0c3a489170e2e1a7478643319dc6018c7768ef11dfe1a5403080450032003413888870e36229449783311e0603645148c6f16a61a540c9888d0cce3c1478486c30d3a4fc2637c49b16a731cc77c4a299dce3bb42e684050816174c78683b50aca154c1c88d4a86630b6439b83308d0f0b2434349ed924218c24ecc0c101cd1a1e16a86871dd509460cf854d015d002e044800b11ea0942494c6530041247636b872d26ea465247ac67b006e28a2252c3650cd21292128c00b04a2092414848a786ca0da61b4887c905719c435a473f9e9e0c047eb47098d861c22148c1e503ce00dc010425191ea002c128840f03ca10140f38291063a1cfc78d8f1109c20c0464189ed0102008239fc40f05220ff49f182ef11ea002c1288089080a103c18e873f03ca079c01b802113b2288c16a84e11e7d1cfe0f281e7006e24a4010865d114e50fc7a089d113da0b54889429187fa103c9f182ef11ea002c128808905221cfc41581e503ce00dc01088a703c604ac4ec82d51f29229e1fe840b0936126495b8fc1206214dc29c82d5208e3d941be835913a520ae0448671114e247239fc40f080a40aa148c1e507fa102c0f38f1b1e3200dc010873f1e520a4424c8f25062a4fb44238f131e660df4415835913f91cfe34a805903ce078c24d8b530e7d2d9e33d803709052d4e497871b281209c247ac1e503ce3e7c9998f210016094420781e507fa079c177800705aa23d45a98085004207840f189a5131e08a44b74b5383ca079c4dd802091eb078401980811ec607ac5a94883902a220a423c6710e8e4d6a415c4df1e5d0a460f1812b1e2d002e00580f0813b012c148881680173ed48088eff04a23ca47df90430112103c0f283fd080a079c026809d05f60c7c124867b2666134c01082ef1f82010416a8f6500163f9481884a1108e20ac452872f0661041e0f281e1007e0dac0e5813a813b3ed48088eff1f7e410c637824904a23ca4044840f03ca0ff40f381e30cf64ccc269802105de01040058fe52062128447a80dd1e9d002e7b28fc105aa090c026802507fa0784205904706fa19bc1ac8117248a33cc5b3810710f202740054c6f9f7e3ed4808904304a23ca420781e507fa079c7eb933305de3f0415682d518dd40ae18f940ca0233efc044874d0ce2103c20293dd25f60c7a802d35901493efe0448fbf19113f2601f92ac9f7f103c1fe93e305dd3ed60788fb509463ed4044849f1df619ec269847f0a6e1edc784406d905201b27dac1e503ce4ccc7da4c898cf632227dac2510e8203c47da87c301123f240128689009a3f140388fbf27c224cc35486630cce3f1c7fcc4d31fcb14dc23f4fdd8cb61bf27e4cf191f8b013495a4fb583c604ac77448f58116139447a4fb380a6518a78ec0410f0932262698074894f013424a43998d864e32128c39904a21f0c7f9439984a23fcc2538399006e128c77844a79fde02242538c738cf628a62698482894f09447f98f1d011207940f38feb0042091c1248fb31f9200b4334868b094e126c35489312656095495b85390a6e3d7c1ac8ffe894f09447f986a7073109460f281e7094e09440104629809a06cc03942518c523fbc25380890ce23c741238fb307fa078420583151ebe121429b8fff06fa0d6412889928c53129c494862901111d6641380708c5319c43ac824707fa103c17786711e3a1abc7f5856703c217342e286370c52266c4ef8a43013e1fac51486eb147d2a764d9822b143524a60f281e72815229e207840503ce078c34b869b063e03723afc6550df91d663a686ae894f008c044867107fa102c021803700823bc4253875f0eb23fac4538fc90d5e1ad414e8fe506ea24a429b87810dd64d12494c7bb1ffd24763a386ae914f012c34a849d26e213849a08f448ebf3d7c778840f080a079c0f186850d2e1a6c34c8ff91f920c7c802804b02b63dec3af8545114e07149eb838128f2222c46e849709ca4ffa453d0051f923d7c7d983fd080a102c7f2837505520eb41a9838719111d7e0f284050816078c0c1818b038a0eb2253c0411ebe00dc77880231fde06a4253869b0d323f24802854b015d129e01b8ef1094e1d663a693c8894f3fbc7f584a70733078c0958f98814319d49b640899fba02847fb8f1d0112010c01b802307323fcc7d9825311024f84778804d0ebd0e660218fb31fee3c7412988790e3601047af80371de2004c0f187590732) (ReplayFast.packedGroup 6 0x4bdc5114fa98b7a4a8a7d2c1671f753e7e0b091fa92a7254c7c6c89310c53e26092813500413e161e583c115c13dde21993b09ed319349db4f65829e06d27b1c12100413d5611192e3030d28f651e86609ea70cfc0104f4fa2a611349c04f4d895a38e27a4c64306f93d0618f8f4106453d16221843f18393d06031944e9e7f1944326879c85ef0bdc1be4f3d807a121a79cc01b030d3cce12f82f29e5f04e41034ee38bfa3b8a796c443042d3ca64018e5689f710cc27d4f2582aa3c8630982149e370b0c0f842f788120bda78cc43325753c5e12b82b29e270af41784f118e1e1c443304eed8bfe3bb249ac68b126918a625086289e1b17749f7496b80ca25aa0c9c68903252bfe02593888dff003c37f42558cde09520a8c58f02a101f603e8afe944b03645124f0989da488a782c2372671345e3099360891b009c2464835883e345a3cfc43122150146028879e83bf077c41a481383be204a781c4231dd1288e2138a2282b301640ac4b7d837e2df277dc42527c90e9e21b83a689f717f427d470d88ae4d5235ec4e50e4e1a3418286bd0e19135e216820286cf19f426b42eb86ce0baa2c8c67f0b213be602191c09deb10bc90c4ef180864852776c7d109a6131c9c1930e9dd7115c2da4ee98bda4d72450c5ed11424d72773c61d0b3218ea772d32d1f6e0bba771d2bb040a024409b45e78bce043421381f89dc309dc9dd4e7b8be6141431b4d4984f20aac154874700b60c82690c0b90a3d207640e821499ff100c1fb82f099eb184c0a6821483e311640f845bb895a17942dd4ce782d2116c1d54c85a58e04aa640c40907f2095c1784a238bde07ea4a2c60104091bce37987e292531c043a944d780760bb413444cb8996135c2ec473f8cf20e6237ad21f04450bae07d82ea8d0f012c9f44591808216422ebc05d01f206f40c345cd8b1e16342bd8e7a84ab0d6412a448f8cf63fe2198c4d30de9083e03080dc83cf08ac718408999ce02246a4410787c20aa2044c5d7080a103c044810719fe017c18e807b03ce3fbc7a68fd311ea0c04198901c83cf02240f38cff00be01ec02e88f50b9a174c083855f080a103c18e849912523e142a68c8483cf083c08381e3091e002c072812b1e7a3e7c27081e6891f103c2e684050ba6078c02f805d00f601e418e855f1902123c7bd8f7706023ce2338c0bb0de9041e6738089020e02243388cfe83cf07940f38a23004119c6338894500b6078c3438f4909361cfa343c671128a33d4202805f081e016c18e805d008a078c343808909363f3c7c2867b26d63edc12286d70a723c8444293bd1ec533d6202805f081e016c18e81e31fd63d1424d868780f61a1a4a2c8f501111cfe0958f3c8ce333d46738ff31dfe19c40728fa500163ca402f805b00ba3f5c7a78f890d2a022c10589448ce333d46738eff1fe602242078405204233fc02f805b1a4219c418e873f09c201ec6414d2180be016c7eb81991e9d214602c8850925324a47f54cf59a4233d4770807b0d6d3b866738d498112041e7db81069a4333fc0444cf5811233d467fcfb7001533d60448fb701121d34673937d020d33ce11c8233149533a61168a5499cf339c7db808899cf002c0068069011231cc0784c0d8d2a24624ecc4d3265924a67e783011e91190e01d864290ff1fd475f45d780b6175a321c67d05da09922ebc0df0015135618684e505233524600420f801a00c4005420d83ca079c4944117841a083c67a408985224094044800d0c86045c7a9805b00c23c0c7c684a3094240fc81a8c770cea0c54a018f2d090a3da482785d7004a147407a81911f86102e337835910fd045e08b8fdb0c8602240068291204a103c1fe84050816030426a8f8d00ba3c0c25184a1207e40d463b831528063da482785d71f860bdc1be83591fee0c741808f5519cd175e18a8c77081e0ff42eb82f52381175e20783fd08160a8c17a83792429135626a811701120034148902500f6175c63b90d10d060ab22ebc08909aa01ec4ec44d58182045c7ed840f080a078c7fb831d0602175c5ee41178c8602240228291204a017c0328f031f1a128c250903f206a31dc33a869b062a500c7968f69209e00940c886b50532045c7e1408989aa02222e2c67f1fc913561489025081e07941fe81e103ce4ccc01e84d519fd0a460f18fa9025617147a984e119d233cc7e183fd0816078c24d8499207e40d49f68315209e0df47b48359181a27f4105829100ba3e3267fc2f1017d33ee9bb935e8b8b171479680df19d333a47814cf38c8633cc24e8f0299e71714796803b093640fc152915701764542674c49d0c8532be27480ee8baf082c7d445c58c861714781809b195d171627485d70b8a026c26d81e31f5204ac8a8849b207d32be27485d70b8a136c254903f0cea120c006808898df31bc614822915d931be11a822b14ed2f8e30c821696a7003406e4a29845a309a49ac6650d51245603180dc908f1fdc66f4687995e32040658be28ce3126c7a744bb92f208a44d6433189c2320a083c00b008a103c1fe8ef11dc22764771806300c23bb4773810706620bd478182d90ce21a1c42382a31dea245444388a50976002c4ec8ee300c63bb40308ee7020e1a1c42382a31dea0e147708ef106623c0c16c83fd081e0bd42058405075603646748cff065611c467d48478016)))) (q (q (ReplayFast.packedGroup 6 0x2f6c5f04b1f8b1a2c7aa63c86904292c7e2b9857f163d0bde218803d00820bdaa62c40907f60df2720c5730afe3902a61c33f0242040aa60c06100c6410a7a9d2ef1ea6104a8eac3050602475292bc3050602495aa5fc30d24d552f632b864d0ef952ee2c6857f14f1251605c89449d3317842ef85dd1d312f762df810297b72f741938bda9e73005479c43cd8daa10941e654b9a86e3c92108c44d03ba0842a5bc61302aa0862a5ac08501dd52ce222844318cd30ee04f86d3187550f60ed8113287a50a2896c2f5007e44b2187cc87061e326aa58cbf304522a92a57c5fb098a1f82a56c76d290152ae2bd814d27ba33d244ccb35060f319c1148bd284234b0445a829304220c1c1c9430f8e0a18640ee833908961f341949493056e257443588990fd208541c8830ea9530ce4a495357885a4d5aa4dc4492935522e340877e9d8b522c7628dcea9171da4a54487b80e621ec9af545d8bfa08126e3d45d2916368a1a3c267002e19441a3456f821a370a12ecdc3159e15bc6e3408387be097404182a8a46b112491a428985120ec243bc41f0bd221daa1fc1db03ba2d2a05ec601025202f21a6c163287d0d2e0ed834b069a07f22ddc6110a1e16ec71c4bc382162f0aa54c7671b85529e04d9302a94b4eb4631548b88c2522aa51c41706bd02f605e82009a27344ca4754a1a126127c84a549f84f650d2a4ec10f12715266a4c86dca93721b445c8fd6a93321b445c94978f163f5aa4ac44908a2384aa49c2b7083a20daa48c42d27593f5e19c83bb1fad523e21087daa7f7195c9fd548d91560d7a1a8cb232616050216fc891106e0d4416f548ba8ba0f2c56754898bf6390aa43c4390825521612d82f2a9071ca48ef50218d5a4082a40c41f28e250a2a13c3bb072d3b163b68ec49287111c4a14f658af63d92a06c41f03b622a44588293104216a441a4865867221928bfc41f0216509c41a478597462bcca06810b22fe1e148a04353a9020d4c6d15481878e0ef46ee4785a7ae1e121aec33906b9411e3c59046a8ff1da495a43458fa60d14209547d8cb2197438946f388721bcaa3dcd151c952f0e0878bc2a5cf4b9ca1454778c9e1c72a38c113284951b63818d72a8d70d041d752698ace49a2a34c6eb0fb9519e21f84451c25518e0a681b4a8bf1fdc7095435855650d4158545d878e0f24579545b95e6203459854578f36505c92e54558eb61e621b1c76306c551462fd87e0a897368ca16c7f71ba11dae22993568c971d943b5864a9f1b044c774c76d06bd24463b1942c86a70f046cb417d88b605f21a6c353069a244416e434b883a0d2a61dcc3b1f1a3ba2a24c75b151a1e62a23cdcd288b1fcc6e85443869e0b72a20c7eb1ba14f669ec8860a87f0d04770543d90ba218414988ad171d50ee1ea847686972174431829311260d2aa1cc3fb08e150d601a8a1686970fbc1a582dc90b7216c458543385960fd280ec8c502d2407467354318682104a33bc67704cd50b6127835ca7e7044c9f95429883e17a408981f89e4b1124792542790c222b41ad523582aa184c1cb923504295096982835ea56b17bc21392b51445508e01d9154a83f00ec01c8374a837505c8238e12a82f1e2c3c68ed0a82b1b74a08d4371e0550366168af302963772a05c4351f7d502620c82de84cb04f41324fc184ba3f02a01c61908a208529ffc4350ef217ec3f24be388a22f8a7c2cf8527fd5006132803506e908fe22c823e9fdf3fbc2c785871ce53fbe590858316013e167c28feea7ff3e146ee53c185064e2c0308320a43b496c90e82db21b109961ba93c104c94fc613d8320a7df1f54a1a4fbb906e3eea0bcc17902e600829f4d3bd00ca0c729dec323063a1a7ca274f29a77a1fac7944a678f1a299a9f2c5190bb14f8e1e1878d25013dde3bc8f76a7bb21b49ecc85903694f061ba868106f14ef672a87f71db94ba615b92e8a7771fcc63353b78fe634ca9d8c1051645413e309856f209d4e2643883f4a707258c3f45381a2a63aea9bed2fb16654dde2ff86eb0fc94dd630f8226a6cf115c978536197464d763fb8bd2a3a73f0c8e9535b8fee319a9acc7f71a654d266ad93418fee362299cc5e9021a161c29452fb8fd62cd20bec61f02fa089a97bc447089e384a974c7071e9d2f3e3f98bce8aab1e34287856d02aa155296dd34900e54ad64339034a03b40741d752ad889a113c6335269828e06d2922c6151c713f0e3fb8fc2a4471e3440ec50f0c2620721c7c38f037548562f49214a43f2c8c1b78ca0a43317a420d9215821a07e28e9d1951ca547060b6938aa32b1fcc72b51138e0a49f2885c10d1271442621887770de21f7a880c7f319b54346376874ea07f40fc4365055884e4b6a827c50f1039411e3c48e06a0870cf41d5503f90b206e21c5c38b062540d64ab87daa0631fac6c4502b844601849635025a3a6440418691e2a0431aac330501d8d42018c1475011a30e24e27fcc8b510b93fde3f4870b1c713fce02e81869fdf0f0c5794feb917e215a7f2c323063a1a7c02f944e8e4349ac933872124d13f6e02f91089faf052c1cb4f2f8bfa3cba36ec61926a51b6e0bd82208c8b1b7432286da826704cc1bd4fd38f0e1c043f44fcf84ae0bca7e1c80d1db53f0609783749f7f1bac3f1411d8b7e157a08cc1c50445001608e800502313eee43582109f6b) (q (ReplayFast.packedGroup 6 0x2d044a586638cc608bc1148ba28cc730b411a8b4a892b1f143d5901a88cf0d5c02a82a1052e172c2e884950d065494331855d0d3a127c2338ff08cc71254487855b0a721e3a24ac407081a12541d685d70cc61e3e01a841107fe1034341848327da0de413480bb05ea1b3447a849b205e1ecc8094663893e40b48064495892a5494331849f1fe1198e326869d08cf1044203831f07fe127c24d8fd5201a407c81c830311ea4d0c81b84711f460bd4793846705b233aa24ac7d309361e5c01a81c307fe1034326869d0b42167c24a866328323f44814872d27da14e44608379059209a2331c507265912567f685070905124e9a182f486af0a8414b82a5201e3f647fa80590d2a0d5c1c083872096549434e9045102e222c46e879b0a8a125c26f84e52a5d0d5e7fa900f07fe101c3e8835708e23e9c2338de10fd6378a1abcfd90d2a0164203840d075a549434e90451fea403c7d3846706061cbc43a405586ae0a94331871b0542403c14b8fd91fea01547c5936300b20564a3c9391102e0bec1c084950a8a1e8482240558faa015491f8385102e1a141378d6720890d5e33193630e360a8414b8407081a0d5c24983ab0f1e3d747c18f971f260e1ca3c4f9780b205649c8881705f615143d08f8e9ebb1a2c3ea8055247e4f441388817202a406c17d95268f1f124c14b85cb080e54547cb44938d120a5c150866306ae1c6c7ae849304e612549b1871b04e60e043c744958702198c9b182a107fe101c2e18495203611c47ce9391280a15143c8900d0bae070c95d8e29160e08d45da44958cc61c6c9b182a107fe101c03b84711f62119c9c885450bae3dc40d1953089273d7414b82a10cc60d5c9b1849509261514918952d1fc548c69188fdf1e86137c0718fd09fc70a5c1508fe29ebb016414b82a10cc60d5c01a82471eba014c7a195290256034c0bc4f5d80a63d0ca8883ff080e11c4a9484671eba54c60428ae89ebb01740c681a31eba175c98e80d3257154a602c8f96aa2301647e6541980b23f42804c7b30f6240321abc71b1f963fa41ab8f7f0f6640243e48ff10ab654443cd466385420a943318ff51fd21efc80087c927da3fc2331c92f05420a5c1528407081a198c8078fd900b254a43c39419122e0e1c03b83ad20663e2c44581c311ba4e442a285d71ece403c1ff840708e23e9c23381a315ad54a61528297054224bc3318fd90d2a0164825952904e2222c46e93910a8a54c4a96c69d2a5954c67ec904510a22234a97cf5101c6408aa96c7d30f2d54ae3268796aa530a9482582971fb21f5417d8303208a549e34e871caa4b1f543e982470d0619826b3c2fb0e39198e01a82470cc61f543e982470d06198434e8d669fc73f343d98fe29acf359c3e487b12035359e6b3900d20364fb43d290169acf1efc6b3902d8f6640f26b3d3ed0f664182331c411080e0c7c33187c52029198e344872d0d52198c33286670e5a1f543e98407081a1984351952500b222341818817111623749c885450f360eac80987c9206e4fb40e184831ace40b428285a0a027404c47a900aa06f40dc47a901eaa4b3f347f087c927da3f52918d3630e361b5c9188fdeaa4710bc3f0552185ae4d7a451d35f11460cd2a8fc67f25891bd61d086f4aa3b10b40ff551b8d2e1a7c15653838c32113c8a9870b10e24e0aa8cc10d27b24852a8bc5090dde1d4a974c0cb25d15456111812aaa27187422b8222a8e7052c9a983bb27b921ee16b887aa8470db4a11488780ba00cca39448b80a2122c41f8886aa230e04a3c550f805201c2a86c04b00e14e4634a9390aa17154438b52e7a5ce11baa2ec42d28b93a0e30d8e82aa132c3c553809f14c131f63698c7caa0f07dca82d30d0c61540e21787deaa031774303893911aa18c2962c5f10b264b12a7fd055286e0852a7ec835286e33d282bc33d07a6415aa5fc42f1f7d52de0658d22a4af114410c45558c261552314c0290c511bfe0f086fea4a71124a5b434d87b20d327cfc1231f3d3b9e2f88ee684ab00bc12a518f88564eb2782c41f1e09449e20780890d9a0ff417a411783ba045a290c5f50a4123ce22588f285ff114417f511b828e463a4a3c059128d228621188a09a8b112c6a2434583ca0d1288cd2532232449c181911aa4a7495ca5f9252a9f7108c0fd509d8c1618345f54f639ec64272a7cc015001a02fa19fc121067d53de305860d0c0e3182a7ac03d090553ce2c68589160d3cf626c8f3c85ef0bdc24054f1886a1f92a77c40107ee0ddaa6fc24729bd53b630187e4a9d710a49cb4f2f88663cbaa74c5150315539e37693fea9cb3e2495d54e38b1232ea347c3030d1d538620d81faa9bf092c1784e2d8bbe177471654dd8d9a022219fc519067d410e0b89042a9b74cb423f934b0cfe0dea347c68f10e953660a794d78f1a46caa6ac10d03690bde02182f697231e2c5c854d3886a39843f24fdd8ca23f72a68c5430ef6120aa67c09f079933a61238ce8a99b120c0098660a83f507c05f54cb816a0082315c6530cba1bf219fc33f0c551d7e326875ea50b0614081509d935a08b44cb4f63846608e44c54cf380723d8a674c24905512e7694284a3213928a66748a29173933a6119823916892d066798ce919e629c411b8b4099e708ec6794ce9846233a2a64c67b08fd3cf633d8f3c97c300cc7b1808697b7) (ReplayFast.packedGroup 6 0xd5e2f88638832719a40c943318d2a127457f42918bea548a137cef901764cb2131c68b0e860cc203bc1cd010d014e02591ca800b014c27093ea8003001400087d100ed056e9e3815a844f1ffc3f98ce482b732b465387ef1955029e3f98e8c80ef32ec3f58cb8800b4cb4002800108220ffc77c80719cda1ada01ac69712810016038803500023c0477c891b265a243c250849d05920d2425c851d06ae408c92385391e563d9c3be8fa703d606840538005109e2102038c035121e128c24f8efd0a6e09ba01ac071006a000477c86832a4a4cb4164841100b6017c02e83ff00f239b42038411063a1c6403b815b1ef23dfc7c38f3b1f1e138439883011ae9056e2e5840708220c7438c8227081a17440ad8ff51e8e3f2c7fe8699076a159426a415b8e32056c7e88f431fbe138439883051ae9056e2e58719080e089c0ad8f4b1eae1cc418184df1ae9056e38c85cb080e10342e8830102b64114814869909c20ed42b2829082b70c042e585d109ca300455b8d75029a1cc46b890230ab2159203bc49b1fda3d2c7e8891d205101c60008076806b000401a8087082217541ff840d02b6098c1b580711235098e07280e30131056e0008035010e10441ff840d0ba2091c010815b06d603941318be102060704a0088f505e90dae00084110baa0ffc2e18ef9265a02ec73684db0d6e1b341b58499093e408a1b5d033093640da131c00108220ffc13182670cfa0bd20adc3b30d22040a038d3ed00e101de1b58ef880e31a440e6837880031a0c038800105320a5480787d30fa254943508493209501c600095250d4201c43df87c90f6640f4233906080e30004a9286a1052a1ac480d40258bca143c29284ad0c1e23e2000c077004a000403887b71fc101561b380f080030154000802502b609be3db8f0a82b701c403b4001804a01dc038826f00ee0094000888b27c21c6c49784a300e223749c8854500964f6c0ad8025075a5494012807705460f4412b87a10f36199c3d286a30326013c644902e875b0eb424b81930cce3cd41b39050892f409c1b38f22800300942518000875b3bc41b5c04308220ffc1d6426f8f6e4002038c7d30fa2125a000c02500ee00043e987d10f6e125c8004001809600943458077102e09bc03890290e8600041b6836b20b63dac333802706631aa435d950c8003012c40b86d71eae1a2c13983810662417c34993db00023cc41b3904d126a24bc9b19391029e3e3c03086868d27209c9b186bf27210cc602588170fa61f443d283308d0f012c1b38091209a4ccc49a80f912663dac9f0882e80e309bc01286d72a4a1a1c17d868b009609cc03b87d30fa21a7434993db00e21a940ad87a50f421ea41b3948b1e691ea63e987d1291641423d0c6830faa1f441b6825720a23cd426c86fc8d4b009403b868b009609cc36b826f2a4a1a7434382fb0d2601c449793630f5101c602593db07023d648178f370e8601c40008027031a3dc41b58367009e24d44979363272215140a78f9300c24cd2349c68b0fa61f4441393e126c624cc9c887190e3e1aa43c6866720c2125e1b6948a84df5494012868b0dae012c40b826f125e24cc9f093db092e1a749b182732722491c3c68f36892f3d5c0708f3084df012c40b9525008600940ad826f0d3a31cc8264331a916416a137c15b0096205c34187d50fa209bc3d5804f0e920cc2137c9d92099056e39b8934804b01dc1518055048e3fd47808fd902b6125c3d080432a4a1a1434e904b122e3e2c349888b12323d44012826e8d27012c352426f809609bc825869304e61ea43dac8df106254323d4c78d272109be3ea87d30d3a4bd438e838105f609ba3d0c49702b601dc15180551e023f640258ff5208a205c44586a5a7c24f6c9238f2a892f056c03b82a300aa3c047ec804b1fea408c24b9045102e1cc444588c127c20b2403880271ece0dac778449780ee0a8c811815b1fb2125ca9282a300aa3c0481182470d3a412c48b8f8b0086251c012c061004a009c79593af1ecd125e7ec8ff503323d420adc077054601547808ff508220ffc2e18683121e056c250849d2066408c0e28539268627647b38f2b040e410417a82d91f4e0684920415b80ee0a8c7ec8f8b121e010c15180551e023fd420887d307fe128424e90332046491c639853905ea3d9c3be8ef10322056c1e8809d20964bd482243ada48e31cc17a407780ee0154158407780ee1a94203840d2a4a1aac34c83ad092e0ffc20384730f4237c43f98dec8f431f441e0920a892f243c25084970a6e1ebc3dd9060892f1ebc81e4495a7a64e4203bc4950d4a015478095251dde1a5402c8ef30822101c20686ab0d321a5c1d68f0f063e3c1c03b83870606222c6a7808d1aa623742a28703092d1df601280271e29119e34187d30fa2119a358c7d10f4a402480b853729791a96a9280551dee125480786990d2e3fa480d890f0f42222c46e86b1201a14dc3d19016892b015435282b089271ea43da90492066119e29b877c86af40cc2518efc811b352c3c48d5280ab0a5c150805506ae119c24a808d081a101c1d585cb0ba2157c3cd408d806a0ffc2068683121e4fb429c837904d214e49f68689081a101c1d5841107fe126c3cd8545011a404c80586cd092502363df8fe11ede02347c847a19f9a4054a888816892b0a8424a83568f1f))) (q (ReplayFast.packedGroup 6 0x496c16a90de837310b421486530cbe091c7b181b9131a26fc4e689bb0efe1da434541b9885a11dc8178069085a10a420a84610ca6004c00f865f048e0edc15383e107aa4e6c3bf9023140e274c4ba89f513f2163c1c789ff0d16409c511886110b206e40a788010f6e2804501859323f1409e32e8653048e3fa437b862b0a12409c16a91db0936477a813d2d9000d1a2e8f2868b239d408e329865f0efe091c811902723ca452c8e7810b05aa4ad44c350278492091c800810b227e44f489d914505aa1d0485e922b01be43c2811cffd1f6b452c3db91449ec710b421484610ca60924009801f0cbe091c7b189d31376263c15482ad020e4e6c3bf902712dd3d8e2168429082a194c1248013003e197c123902305520ab4083939b0efe40bc7b18fb4a05f267c816c7eb13413ed6230902f1f6a40b2817c987204e281a7b1c65d0ca6091c04d8fe91ec603c2816c5ef08c21f6c800902720531fac50450278cba194c12482472116042c89f913d228e012c37b87470e3e1a3c8a45023885a10a420a898d137e27342f7902310ce255c3b4948ea04727342f7865d0ca6091c0fd8f0301363fa44e280f10a121bda7b1c74d0ded041e1248247020d2a763b4899e948b28143b48a448ba3280c3b48a3e8363115c0d845818b0217420d8c42f25dd06be7b18a9d1335068e0d1823b046e265a0d1c99b046a286a0c4c189034a06bc0d890668313062484d81a320d106260c481a122cd402e8059023032e068489a5023a01641a40c79074a01706940d7819b20c5201e403900aa04317cc82e501f933e1b444c7501b810a33a280bc7911fa940563b1835e900f1fc44038a469ee3184c0a68f709cf717d473d85050dd64a8a809c3030fd1403e0f087d108764bba806ca070da22812805c80d148940264e9876913c540064ba8769130d3ff64e9896f0216263a7fac9bf0ed227327f8c60d0c32185c75d4fed930a1b444c34fe99fc6473416a91e09fc70b6c16c91c29fc3281c3b68a329fbf0fdc1d54fd98ece27fa7eac339284d3f4627790b891b31de446c4fcd84ee4cea7e5d3d920a93ef622b93069f6705541de878d08924b5a7d3c56d24453e3e00a800d1f1d3e8e30e8f469f3b117406d821e9f2f160c7c9c5e50a51385670a8ddf0fee385a7c7c61d1f4a035c1104e159c2a3e3c7c8d21f08ed3e3e49c8e0f1c2a10b45ff8d7d21c62f842904e159c2a1fac70b48d5885a17dc06788d525753e2e963902b1dc53e1e3b6852492731fd470b48d5aa263d7438644a79272129c67a45698ad2143c31888d50a493e0ea538f0887330af498b831d25da0e641774f7f8b0e0f2ca8c4f1d9e3a150a15cc61d26aa0ae41114f798bea18ea7b8c22f08863dbe9ee8214905f20bc0fc4f6b886a1f8277cd4b722a520c62f4811310611ed60a6904e894f23fc43642b19de23be41b682b087131a543da84a6870b0e241c29254870f46941c391989ecf0b640524f5d812200e415c4f59a58e3d5e1fb82049ea327e408589989e9f17d430e843b2576033c98593550446024415c473f8e7e1b0c3b886fc8ba308dc2e84f4b8c363ef27a3c5f30a0e18f27a1c16302da252279dc60d298e18c279bc03d1e7a121c33f87e49e6b1b1404a84b69e632f848bc4f2b806e1202793cce920413ace025950e949b2934a588b7480ef0a6c03b4d818d12124a24bc49d092d35c66b88eb31b021c0c6c14eb38e161c1c76a4d719d6e35c43828eb2977f4ff45df8db29e4703f497183f7257507de08681f69e2b109c04f93089e1f10241fd8374927b010c77c893d2421229e16a88a6929302b4a65467d816225221ccc67d0731000e7d9800326e13c2e00893d494531fd44078e3483cf28a462181e7176d29365268b3d046e29a2526c22d046229325d6c3d317593c1e06d88c49dfb23fc47246b388ba1aca77bc61f0ba93bce480859c9ddf109c0fe4de181823782731d11f24aa0c3493e4de1a3aa40926c9c0b705dd359e22993729a9f108c90a4c8188a233d2351c42919021a8a6a5c453260d33ee30e845b044533ae1ff8474996f1d9c8754cab81ba03ba640c40125e130ee21493ac8d43160435045d581b617525f0cca10a762c8a57fc423187511c621684709297178c48d4947883e54624a0d50528510e3e90a810d071d24d62768f090c62249647389249267026c784491b846e246a497c6eb222d24760879472923718c49868f0490d321a43184919889a53f248bc10b036923e63c5804e91bf00046c948c1816e03b243dc5e910eb1db496f484f88721bb43ef48418872398a418d429105f461c29247d5856e032c7a747b389de4f2a3d4c5fb0f4b1bb49cc47a18dda3c4a3bec6ed222d081e21d82068d7f0f3c87946bb8c0232da358c339077a1e3491a46a599021e7a109c0c104251a8e1be81cb06ed1a8611b810d2a0d1a4e2019306862f115c18b4691854e1ad2345c2d525691a1e22e85b48c73142c35745d588ba4b1a2e8c10d2285172e1e990428b8719b443d4559a4da154c8d044d58d861b1c19144b18c9a195437c415d80be057224bc04d005233ea249c6690d51119e2168a868823187431d43798ef2415a1b5c37906d647e424d91f2881b15342a59184876748942a143ad8cda54821bcc3790932126c258437986f2082c891849f22410de68d5849f23510dae24c849f23e9) (q (ReplayFast.packedGroup 6 0x1bc229843d0ba20ce41acd49306b117463fa8a108997278ca548a12880b18640378453087a257420289f50f161fa438589fc880b01bc229843d0cba194c32f840509961744509897705223bd41148783132a3cc45ff86f88ba322dc4ae86190f161fa47eb870b12f9132e0378453099622dc3f98fb3105a438c2cb89c88997194c32f8a1305221e0c2cc87f321c5101620287f5099515c626b85598f063282265c82d1395101645b8405292e1fd44c14405942208c44bb43598fea277a0f7c1ef00de1d8c14883f706b21f842fd87f514121db451a43598ec6280c3b69451146107be037845508a6115c21e900903de0d6431584cb1492281c4db8a1313e21f3419c81dd292622dc3fa8fb30ba2101451c44cb8ed240a2202c407080a144c30d84ca86b3197c22986590f320d6452285710da215622b8c7f314910d6622b845308aa10f42b883590bf217443fa8769141117e632e86590a0a174e38e875286b329241ac85050fea17422b8c65d0cb2194c32f94cc8ab3013c1b5c76914121e2c4fa43599492281c4db8a1313e21f3420e81dd0c320ce43c582b7119625940dcc9290fd1057e3c58a1280df33ac009824b0032093400e806f085e403c209808900161b343f180be80df194c32f81b90dee11dc4bf806f085210b40af877f12a2118432c8653048e0d6437e80df01ca1a4436682490eae3fb41b5900d0216407c4ce436b9ea245921acc951200207bc3ec8247140e267c451810b0be21a2c11489b70e1a1874071863c82bf197432c86530cbe533403784290ca6197c23b877f07c21bdc216897f0372091c0af80e506b1057e32981cd002618fc0af85f90909057e1f086530cbe1dfc1eb81cd03822544123815f06b33fd437e415f8cb2513432980130cbe091c06f8849090a150c2e385130f3a057c16b89c90ab21034642836b0ae226ca037c97f08ee1bdc0dc86530026092c00c865f049a007420985d303c2002c05f898112a21dfc1ac81cd00de12121acc247131e194c32f877f03c2254400c81e3003e0d644bd8181130e40024bdc3d512f5263e7ca82d71f31261e4c382d71eb6063c7ba49879ebe063c7bd4981802600641ed83dd010d25fe4f187eb13c92546009801f038e04ea451c247140e267c51f810b046e1a2a37ec6fd05b60b6491346fda1ae0b5c86e46f7837211d423b842d08520d3c3298013003e197c08383d527361dfc23082470dee1bf47fe88a323ca0b5c8e748a3848e2544451909092a30b5c84b88a38342261c3f589888dfb456c8b290710cda1cec16b802911451bde00c801f048e402480087d9140e267c3b6810b14661a2c4c78229147e26dc35c81872a251a2e89f82d722750d6600f81e1002604ec1238fff1eda3f1c16b8ffc83df3f843b48fd88373022497781ef0372041c1a7c9cd0fd6273a0dcc1b908ee10b4214865d0ca6004c00f865f02760d3c3bf83591326259c54e898d07aa1a2c7d186fd22e2068485b468b932a259c00c801f0302262c0a5907b034244e21acc429069e007c2168013027606e423b83b7082a11841248019048e1a2c15683d5137627141ac86f7130e40044bb85ef0fb60ce44a68951116a22b49f9897f0d72061c4c095131f6625a237bc65d0ca609241258019003a266437b862b0e9a1d1c2f9831f28ea32aa4ccc10b0ca6197c3bf8013003a45c48b1899905aa3d8a4e2c6530cbe1dfc00f80130276197400c801d140e274c4ba82291352544c7d181870dfa02fc4fd92c5013e32dc4ff49bb803e004c09d865d0ca6091c00e89c5045226ec4d489d31f461bf405f89fb013e43524e2c249048e0ab4329865f0efe19744c390012436492c848922700961bdc3a387ff0d1e493a4ddc6530cbe1dfc123810b22b645644cc862a8d1710a44df89cd13761a2c4b6434f869e06e24cdc0db06390d3e23b83b7085a10a420a89c507aa0d3c50189830ba2266c51f8a11021617bc19c8d12938b10b44e5898d046e25b24c7d001046e2a720f7c6590ca611dc34881ee869f0d3c11b8801133d0d3e400898683df02249778429085a105423b81ef069e0edc32e86590ca6197c3bf897b038e07040e693f9131a27344e085ef06721da43ed894d12a222d445693f3138e533403785c70a26088c4e48fb3134525ee0098019010d1a2e114810b0bde1da44d18f151f4627121a7c4292052281a0f7c08925de10a421681b908ee0edc230865d0cb2194c009801f010a0f549cd81ef1326274c4ba89f9045208dc4d48a030e1a3e8c4fe80df01c61bf44fd875709d6027c502950b21b507be329865f0efe022497784150cba091c1ac81ef069e400454e899902161bf48ac434f8cba194c124824724964924913915b24361d0437b862b2456142488a800701be0d3c3454359931e278c7fe89d50bde0ce43b48d1283df19743298013003a07bc800835912f60b5454e89990dfa3d8e05f90be933308a411b85d11f461da44db497b8f6e45820f7c6530cbe1dfc04492ef082a19740f7916524f249cc37b862b0a1249947db90dd069f126c0f5899883df194c32f877f0492092c16582d50d16039406f831d1ea20d3c4bd8967130e25dc4b981db03de1f2c22388cb20693d468b6915d21ea1d04915497b82162644194899d1f6e1d5a345c65d0ca643ac86090e70dee18ac28490e509363d444bd438fa45e) (ReplayFast.packedGroup 6 0x144245888509724cac8a8891324112146446885123ee038c88249af9d664e1c9c944a98952465a4d5c7bf23e11f263e491f0935310eca7649a787ae1e6a4d2c221043e16f47ab49a386da45524d0c011001a061a4cfc1e52592449a4cec7fd0fde2bda1ccc459057a0c7414187d108720e6496481e528610e6621c87d108b20af4893933f073123662ca88d8870f11241c341f78bd207da43dc11310f5034619492e88003000406849998b263d2a4cbd00f1e9d265611a921886f310d41bc415d85360572002c49b0009264e30c9256932338545ca44cf899e3cd24c7c42328790b7e20e82de8697108c1a5498da0563d52290c42f0a4123ce30888f285ff077417f498b84d6446a17bd4c905ed261e21994e493071124a4c49818786299a4bfc3c31ec90456016811492fb114c9ab497b88923f5a4bcc3df1f8125de40587f519c525ce2c691e892d325a40d8496d950e27cc3f589f092d310e44b649678b2e438a451c7d1290d10de21b8d928c73196432986388ce31974329824b048e0bbc33894de900f228c40387ff143d228e4038a1c8e2f00b4802935e830319643298249048e08d40c089728d1737848129103060643fa265c6590ca609241238181810a060225dc4bb0d16132a348c9c3131a08ac4d144cb931608bc4b344bb8976265a0d1c4cb034625e20d8c9690d22212c4bb8717114606c43f989b892ef1fcc521471792ee194c00987170c361ae47a3848692ef17d41fe94dd261d1c5e32f86590f2e51f442582090fa2006400e87f3144228bc51d842f0b4e4bbc06e89f308a61c1c0658a150f1a44c2348c84b0cba196432980190cbe007450e8a3d0b4e06c42fa81ad0e2e27bc06e89b5145a18f40658a470c361c2c51b87970d2125d6366911692df0ee419c94a292db1bb4a6f47a188721e824b4c80b0fea291a1b7c36f07c925962fa86530cbe1bac73d942f0fb9255e21a942e92a31fdc4d048cb8e920c820d8c1e30fa206c2451c7f31441212e3fb880d148d1f8e20d85ed03f11f663cb83b48f3b1d2c156477f8b2e45e237ec7f713711bde9608f208d1708d411589688c570f447e645d18a0e40822d9c61d0445163e3fb8803149115c63c589768997068c4b38239130510967f490cb1fc6430c16b90c4872318349a9438d864e11ba1c3c1551f4d0e163fa8a2086b317fca34432d864e2282195c14b040d0b4e2bd8f70840f161ca8c41ef8492092c22e899a83031abc15641078c06081a07bc0f713a227ac19689ee81ef03dc4eb832b13c103de1938329143901be0f780f700de11542298457087a0fdc32c8019003e197c3cc838713ca27cc08382d324b20602169c249070a0f6c4e741079372077415b8249049a091c4e783db19d2041c1ba806906b22624513810502960f0c2c7919b2316469c7c081b7071a0b4c42c884a870f197c03784530cb21e640f780f708aa115c21e82490032007c23b83db07ba06041c389a30c3226f44b6878b02964674180830315150e1e4d1896d0f16052c8d24385884a0e141c3919e870b0e441c29250884b49741c291a486b3006400f81bd030107be07b806f08a62d0c4e040f783de03dc4e741ef80de114c0f780f7142907be0f780f78fd603da0f7c35903ba03dc3e581ef00de115421e8a0913ca27cc2108339056e0ef4465884b12ae22b40838efb06be2624515810b17fe26821acc0f70fae07bc037845508a6115c21e89a5135226e44d589a706b226ac4dc86590ca6197c3cc877f0f1649fa1acc339056e1094083896907760d643c5840486b31094454894d06be3bec08589af17fe262a07bc1ef00de11542298457087a006400f8359134a26dc4d489b91356269c15b8339083a268c083818112d20eec07b878b080a22a41af810502162c8c4c544058f9a256445a8293072a16cc80940f788ae114c4d583bb13721f3419c843d0cb2197c3cc878b2006479c8d28293031e03da1acc3591492101408389ce880b01bc22a89f313ca0adc504841d08a6285419c81dd03de115c21e8019003e06044c4814b080a0ca452385710182132c7b98fba8ae311544f989e50652291c2298a151312052c00f801908ae060412484cb22f60c0487b44cb9312007c1188229148626847988350880b114c50a89890776052c00f801908ae060419c81dd087a3df414988a922fa0d7c1148105164626821acc1ef00de11541ac89d113e2101408389bc880b114c22a89e913ce0ce421e897302960eec20288b71d791016229845513d20eec19c841d11560d7c082810b164626421acc7cd03ba01bc22a845308ae10f420284cb0ae20d642e8801f08a6006422b81810cbe19643cc843d0c5625d43c5814b230918ae3e681dd0672524ca4c896e8ae315c45094359820e132c037845508a6115c21e83590ba327d434585d0820f0214083435980de114c22a8457087a26fc3e681dd06721a2c1ac457193c652a450344cb80de10f430c840510d6085c22a865d0cb2092438e8de0880b10143e681dd00de11542298457087a15c431584cb0d17197c32c87990cba194c00c801d05221e0c35c871d01ba1a2c5068a0f0e16032c348c78922611a2e3e681dd0672524c4ed85f913b918ae329865f140e27d414887830d7227f450085f98e16032c56c45718ca6197c2fc8a07140608c411689750ae2264a2fcc7cd03ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb4299855c805b01049a586ff0279000e01380030536128c8464027804e4234251811523ae09240009347241e0104016802f0a724d2c24292b71962193432785a30be61d9c3b68cb929a63232017c001268e00ac907402d839600ae3de9200804f00040ae8003822a475a000d1e7004e000c88280012412038c8fb8743093600049048027005e4fb490786670d121aa401691d10d06009c017936b0a3a000c882805b00864534498932f008a099c04389090692063406f9185219a03d4015811a808b00049048027005e4fb4907802d23a20a844d5402f800248240139201005a47440228479005d01160229208805f1ef49074027a11a00bc8eb800124124534013802d23a2128c02391f704c6199c332920f009e0ac417680f0808f0004904914d004e00b48e889d9008d00be0009209229a009c01780478ac6013a017c02d23a2000c8828001241200bc906830b052a1f148f8402f8002482401691d1229a00bc4ec91f6805f009c254402d800644140009209229a00bc00491d7005a4234023804f0cf6012c498932b06ca244c12a90cd0592483c26c8f3d01c21cfc8fb84a92419012e84692090946064c02691f7150a03848664047a11a48240178737075a4cac49884a31b0100b6904802d265624c40c98052805b0d9419a40038006474400491d7000248248a6802f005a0bec182920d008e013c39b83ad265624c402c804b211901660009209238e47c43448493093e0292025c0012412000c8e887371f89011e00191d10012475c0009209229a00bc0168305241a1a7c17d86690cf63edc866808b06ca0b5438b888109724f84241800d006e0a3c98f908d056612341d09184805b012c8468047005a013c7db90cd09462a12025c03700b2012c86640598cd2022c45382d50e2e1cdc25c9239009d012e7db804f005b1cdc002c3ad05ae0da2001c0012412453434180030056009c866908d005a475c36b888b11ba00149a191f6805b1a0c02180c11f5a0a5c02f864311be013c34f8737241a139402540038d06010c060800124123eb4001908d005a0a5c02f88df0d3e4834272872d00970c1414b932d04de03b447a8509127a35d2016c003211a1a0c000920923ae1b5c442888b107a237400291f711ea4cb49a1804f097243340458f6680070004904914d005a069c0c891f1230a000c42291d680070e8414a80650516513c17d86850d3e128c00184e5241901163e49200805b028c4139363265a158c002804f09a647da000d1e7000244148a6802d23ee31dc866802b008a475c01a932d0142474201ac04523ae31dc866808b0cea12e4269804f1ece20ec421893b11021af490680350532094c8e8404598ee433434a800923a22764996804f09720b64245402d800213a40168675195e0a7c9b6402da3ce475c00491d101de03b4152826e80034534000806100b6018c8c2908d23ae04548e891e7004e03d40c88045001a243c28e802d23e20a8ca2686770d2e0d24906811b1112205a016c027066200b48fb4001836647440259201121e14dc907800105461eec8f8402d83320274016400183664744021932d23ce3eb400091d700b2455c33b82c926d2483403891f718e611a402740718862479c8eb920d015e0af403840af8606137c641404ba3ce06cc8e88271211a3eb400091d7229a06a4013804b0ace19d47d58fb11f5e094405784a1230a15142a4854700e6209c38d939302b251e490682fb07020ccc10d821d01e647dc01a932d0546134426381d7131903ce0258073104e4d8c8c6871b28f20e040ac82fb0666087410d82fd048a010c06084e909ba09cc15181d7030e03cc07892db01361334409898d0bb62322139d1570cee10c407880d305ca3d4a138cfad0002475c15280e323ce47dc24c885126d248320d9d14d022a475c8f381b323ee31dc86680a185aa00bca29908d009a028414e91f10332220a0d9c11523ae13a48f39453211a03c47db804f0cda0b5c24b41998366069c90083152299045600491e6814b48049f687bf241d014e07191f680a343347db804e805b343c906400980b206640168009211a127425091f7240231dc86682d51a1e483440b8469110a013c995848f2426483a004c02d03321a5402c803722a219d424284b90a3a26cc8fb849924024fb418a920f229a00bc12a887910fa1c6c41f805104e6441406f805b219a0b5405280090816063404382a726c900b6029908d005a1d12029c1990d2a0164014827123ee1294866811500a619b44d782fb009e1c2490642718052066434a8059111a483475986971052209c995871b075a09c402782fb1255129601484a5104e4f3c32244a58d2a1c6c02886448333016490486690e8e1294846802904c604540cc91f6894b48243a38695005a47dc28184a50e6e23d40274747a412128c24d908d0e8b26cc8fb4503a412066425189b321190666866805903324234281871b181a191607091048a0700a43ac41998cd21a543a2871b01be1b5c882402d8d2a0664882802d241226d419a402d83324414016833581be4332016c88d241a1a5402c82d522a212e44db802d10f221f438d88b3114a23dc13883350a060bec384804f10121912016c02d0d2e0eb4909804f241e1d1c96749b78d2a26d490486970cea50aa4dac743094926ce34a80e501c6433488282d5005a) (ReplayFast.packedGroup 6 0x133630187a48997185c38380cb22a64b2c7e842e38d9a0ddc12782e2898f182c27684ad22a6032c3858d22898b526c9a944bd821e3e1a25dc5f30a0a51d2259c79b00ad12a633f847e894b17ec04587dc892f08ac8a9448b82160f24970440b83464c0a101c03d274504a6101851f07f20fdc05880a9091502f635d80b90c0202f408f840a80a3014441c8129023e11e213ac61f0a2617f40f08221258e3d6408a840704e901460b585b51072014420083f701ae4aec5ee81a28923187c23c822109223d62249d3ff1f6e3cba10dc61f062e115c9818b230436088a248c0a90229123e28c8175024a3652246c16302da068a245cf9f08f2056410f448788f22692205c20507ee11e410f8f5902ce102c0ac447981ae034c010446b88d2116c2fe821f258e05cc2e481a304ce1032234c0d708d51036052923288171724133433581ae0cd20d7c42d08ae06ba1ccc43b0c063cdc08380410b22121c33d89a8870b043c1aa437f817206721b5c70b0fd101162f9861b00890da621786e300e50d96259806e86ab1db414b434f8a0e48a219ac0d3014a1aea02cc0bd00b10cc601e92cc862b08ac1c3430b899e094215cc38105710bf623f94c90cfe1f72176c4bd1dfa148a172c76319410b563b6883085731e6c3c88000856317d431e429f89d218fa14cc429271d0a5e29385a50a510a56794880f1e5220043fa8e5c85174ffc3bc8f4884e720d47fc8fd484e30f041e183bd158909be2fa87e484cf068c1bf809884c7047c0d1425b8c3a0574111425589a65322129c169118a073c06980d701ed09460f08f230bb109364d0894e84970b0c04c42499afa501c2589116848f036c1904245848a091c52b811315f9091e085810f175509165c28ac7021a36b2009c01307310876009899e8437004c7ae41ef80263e3a0d9c0131e8506c600982b8835f004c7c541a7802623520d1c0130cf9066600989488327004c4c34181802652ba0bcc01319e5057e0098f8882bb004c0bc415980263e920a2c0131dc504de00986e08237004c788411580264ae207bc013263103ce0099220815f004c73040a5802604da04ec0132591022e00984c480e7004c0a2406f80261982010c0130041016669080b9256e1742028c1ff04020fdc2de822280971c2c3ea40438b32438a017c50b01dd007e0e69178803b187441140198e9a445a009c013003200740d88806803b0074009801f00323cc404e401f803e00bc1a88b2308760934123921f268e0dda00ec013008600661258247086e01ba009c0f30032004c037842b29be1b34057809b12d2196432f876b08ee0f6c0288799000240b41b592b48027006402c809d0026010c32c865f0362031c30d8a2100962862009c013003a163c4b48073017e06c42fa86530cbe45e43758fbf12ae1f72039c58f0ca6004c42580c722f2186c2cf890112ca120a02cc0f3013a01640398249048e0214156863901e101ce2c789690ca6004c00e80bf0a0e18fc2cc848480b3027407980730085011e3c68000803303cc023801912d201bc02c808b00e725a4037901b07b2282c1ef89f70672091c1248085055a0edc2fa863901de32cc0608a19249a26b407a84ca80b325a403781a3097603d40d84019808e03cc1248247014a00644d681af00b212ec07b82a9055a0f7c50583b70c7227dc07783390182493450c859700e5006623b80f300de10ac338896d05f6091c12582f1014a092400c801d022a0ab43a68caa822b01bc215867112da0bec057865d0cb20a9c072871d0ea90296021918f00dd01ce8bc8806808f163c4a88461046a01cc07b80a5008d03de0798249048e0452039c22b01e61bf40f7823508c225a432e86590cbe1e6403980f5099603dc38a8181131226142b89112822b01649e684ba81ff17c42cf40f58c3a031a079c34f01e6270c4b4806e81e71fdc4e740c78bea3a22057c24b048e191c03740a58cb2092432f824d08b616d40b487d8814710d43c140438086163c50f40a18866251204ec07301170e1450d4073901e1fdc5214071813e254c78140598d22021425d40438b1e010a02bc78b0001014e19c883680a3292432c865f0f32057c000404b8f2e01263c48000808f1fdc4c440458a0a18f2021c7eb144100d622e88a2805f194c32f889727be1562016c25b1e2500ae3aa86c30ead009e0c6859e80130d049da40038cb61be2000c02b211a000c904800128a6475a000d1e70002000c9048315240200ac8468027110e10342b0918500124744063898b23e1009e0019209005642341528026805700040019209062a00ac8e880c7240247c49a387c1241d00ae000800324120c5490084a1009a00b4014811523ae00ac8c2840d033e01cc414882726564d8c02b84910d1a4834017910509c247dc01a91e6805f0c6c8f38709075a013a015c11523ae00040019209062a480436091f100564d1c907402d8002000c9048041229d00ae33780290c520d5407f4027822a4742001c001268e483c3df8001268e483c00191d1121e14e40154003a3e200049a3920f0cce01040138003022a475c14d91e7211a00a4016853926964adc25c804f075a1cdc16b887d265622cc49886d90c921aa2016c0270536423401491e700060004900802d230a01240cf8a850b860142016c249008203e45be81bf00ca0e840c380210c3e)) (q (ReplayFast.packedGroup 6 0x25968a98dc08ba718344a584e90ba5105620a88518fea214220ac84b03ee25944d287f5082a26a24d7c4ed2a0926b604082ac882b19b44c484570c3e5244223822308ea11dc4b48147082a10a41db8f0312da2184139833902162164456835f0f4e06d24d4c96503ee1fd44d449ab900230824d4c66d231e26124d2cd150cd9268e306898912d22636a08935292cb212c0fb87f512ca26324cfc801172d26362268989029620042c68f3b131713b47604989900238624b2c45304824c54425896912ca25b24c3c94b09da0d0a4c2c8011a7125b64008dd692d320045ec4965906a2174960915306851f4e27b87d2805700ac3ab4957885a02dc21b912d2a390c9615b83251e05254e22787cd29510a0688b86e7099a041c65086df011610b498a845308ee4c0c9d083e703461aac140807b055922361798fcf04be22320d7c61f043606bc74c49518ec6540a354c70b0d5100ae3af802a929f18243058c509293163454149258b1a2b021a1c8011d8104de1d783b108120d041a1827f04fa04dc49249418d9e1b4c55446018d9e1b4c5fb4261813a180417a82f305824e74130806e927b0f2448b4931963a2b048a98a8290273f4438187071581201e600870318111cf663591531d7d0e162c283848d2b010440946498a261a521b4c5ff06d109360e0824c851710d414545698c0e15a20d5c73d100d06260c481aa8917107c24542b98076192214cc453053101de2a282b880bf017c03b491b8896246a3e4c7c9269d1a4621c86908c57116431545dd87b61e02202c44f080915a62ee8568925715d4a80491b829e405a48cc2291231219611494fc8f8310e437687e48e8f4fec3c141f7901e07da192c42310c907de0fb82751c5613c470d427589ee0c920fbc80f0bfa203c13a81f70fea38d42ef860d0f821d1c31848f79e0634320fbc1f712251d1e49092c122a638fa196c44114ca2c4c1968aaa8d3f177c34f41f7901e07da350c8350e8d07de484825103ee28a234fc09f0d4117f63fa8d60891f202c6ae41f78f8a199c46f82750b1a177c46a86090c62246c491885f1e061fd46d48d0d29ce1bb472481f701363f3c6564487886a1ddc3ef4275901e23da09ac5fd0c3e09d40588f58822b187c2478135016202a423c8115044104d630f848f026a121c08a84790d3d249604e82f492271fd461848f791ee24263118294826b10cc09a81fe91ef237c3fa8231046e30c41288ba691bf1fd457c42518c3e1f4488b860326064c2c26782510921237626786e491b31c1471d48d58fea38fa34fd2c708061a7c7ac410784d200fc01d8106868f0d1c9de48c9a63e022c32e48b3a65a3b9417848878fea221a452c7f51705228e40587f510023b7a444c42b0dda2224868488d88561bb442782f505e6100c4d1847291171fd44008ce491130a8c178488790162ce228bc5170ac122164058c6a91074e74177437d8cf20df2440c343076921f69a98d5290a32004755484b90021fd459d48458fea36322a3c4530a8d210e2f085df0fea3aaa41fcb110fd62c4a41ec7f50d1120ee98787df0bf62a323ccc2850f3120c63b68c589053178c35048278ca24bf23ccc7950761145e28b879890473c3c9724817857e0262409d239268e1f92004c177001106ae9e29065210206ac84245358c9a14d2408d261100e4a243969290900f1c9c39b928a900b0794993438387060bca3ecd3ab0ac100ae3aa802b0e391f564008d5e8afb178c2be89408fa7162c79d47c98f9220443fe88091dbd1f263e487ef0ff239623e4ce5b100a39723e2c7f51016396a3e0c58d15f11efe2bf8e488f7b17ec46c42f788fe19fc17b47bb8b1a2c4a3c8c7f51d611de63fa8eca8eb33a6c0868b128e8f371490a8ad48e8b39246d49429174d1cfe48782f28d2b10e42df85170fc21a54987471b82d6187c2af4035857a00d238bc1e527c91c5601b804103a11c261f2827123d11b9627e89a88d931b24371c097096d09c637282710dc51b9613886e48dfb095c87046e587960f1c56146e395ae0f246c846e19c8e369c3b38da08db31e543c99394888b11142278d448daf4e7404c46a98e0a3a4234fc5c10131118e00d851908c505be0b88bac82cb05bc0b246958de21e0a348c6ed25d91a362c68b1c8d1315fc2c68b268cef177433b46838682228a33ec2570f4119de2ef8e9a8ce31fd45a8416582ca0082337ca830fde2a02336c7f5100231b2334c80115ed199e3fa8ba68ccb1fd453246618fea2f32047c7f51b95000e175808f13521944001465f8fea2cba32ec017001a050232cc03f04d10b1e00d80fb058d194e40587f51da9192650b83671351191e65080c5222d191672687f31ca1190e2ef857d0c62249426046398fea3942314c891082e110415b9443292512f62c384bc8c031bc4372806e8ba307cc18f45c39ca21e2c6ed458f9daa1e2c704457186720ef4a56456399321e2c66c43578b320d5a2aecb91179902366c1878b0119096e12d8c608ab31b3c3688d1c8a931fdc76b44b389663b5a2a3c7d3267d14ce08180208a531e2c6fc45279bd23a02255c4ab09b5148e8a98e368a3b1fac76a4503851a4d2c99444e58fd6394226fc5ef10691376703879b282e0002259c4b31c15134e40084d18fea3b5a12dc78b1835033e19e901c807317dc06792bb0072116c12d809126a9) (q (ReplayFast.packedGroup 6 0x18342498b410b1a206e2ef887d12021fd440d886f1e0634344ca8d2690fb177c3fa881b0fa621be42f89230c6213b44078e3e9037203c5d348058fa2116415e84390d22004c05980ab01b2008440280088e272424249c0c308aa4c5440d4471a6061154238849307ce0ae422a8471108646fc03d80d906420c74a8d82c50e25210e216945d2742068a40dc0c31036169c336481b9002030c40d85a710531fd45ec481b9002030c40d88a30b4e030a0ddc2310bbe090c22481ba90371fd42d382310c1a163440d8985134609044c38dd6903708c430685df1036262c318481b9246217c41a892125824d4c15e881b1c321f3c3d086910dda213c37e942329d5206e2d3823f1bad1f9e11b823116a11f4e41a8f0319f11f3e49089232582217c9a988351b3500c607680ef006202fa3ddc7bb14ea08b452c47bb846e08c45a247658ed20f32346c231046e07de4008b4e81871fd434680c303ee2c4c11b8231177a5244624468d8eca1a34443431186520adc22684ad0e0e0c423b2c1f70eca1a343dd821b11451eee06182310d1a1e463fa888485332c8c3e8842d03c2114c14c880506a11d96061868d110e1d6611b86e78fea0aea346c0c303ee1b9c3468765222e32842668b2326061b343b1810501361e4454b931508ee114c1db921f155e2ab420e833906be22bc47387588f231d94981809b164604146508763222e1b34266821b04622fb498a847708a60edc90f8bfd17f6107419c835f115e239c7848c008ecb1d94527822d1f7a29aa3b2c23704623ef459f47599e122ada39ec7f515811b9e0fb868d1f7a1cf40fb868d0186188c983847708a61d1c88b8ca116464c0c90f86df01520a0454688c90cba1c7406e862d0dcd1d1e3fa869e86db10bc42786ed0f520bd417894230d020db43a388888e7b030c11881f70d1a188c983847708a619c488b8ca116464c0c90f86df01520a0454688c92976197438e80dd0dcf168c88c4671846e08c4338468d909607dc061868d046e115c98a86a98fea25a2346c84b0d1a030a34fca65045a2a0a346c2310cd919de2768a768c97200460346258fce47f220acf0309ee5412061c0c30ba6177c20a45d38fea35ba20ac0c3082a14464058844882b030c0d781f71f7a10540f08603222e328498a86e708a64c0c23b84cf243e0a04a24878300021d7430287f50f5a2b046048d531a8624746bf44158fea2b044928b83181210542768d78882b1834318894b1242350c960824110f906be40087f51b1d030e2e980c30cee24042ed81f7085e4c3c3f086790bbe18942f1864b0d1a221c20a86f9035e236c36181050a7647f43548c490a2236e2346c5d3018619dc48081f705021a3233bc7f50ced1a3606185df0bc61a163fa8bbc8c97177c2f185db0f4a35f420a45d39086030a1b8c6d306e116be4058d36882b202c5dc40c38fea030c589841503ee3ef4624860d089a1eec2d78bbd262a114c59184771bee04141db814b1edd16be3fa841501861eec0fb8fbd189218342268b130b5e1d642e982411bee052c1e18f6e8ba72c4c6dc883510ba4b048a98e928b5f10bc4808db9021651cc6fb876b1985151e2658b1c837718340dd84f91baa385c08594728377183479d894b0296366a061c0c303ee105421787f503764eb4442424989da13e443f41bb8186221c20a87d10fea07dc306844d03760aec0f09117194209245919303020a0ba42a3890105321a241219455029600043d78f6e8a8f2c8c08280eb0b1a14463069473048612be22993148577202c5eb41bb889a183444381bb12020904344824302963cec27c89a51d95090e4058e1683771834104888701d620d442e92c122a606ec346894a837713e439e40eb90163752061c1f7082a3ef43fa80c3150625240a48bf901d62d4488b93030d9a314404d8609126903ae7de8f03013e218c43088e7115a23fc0758c171202316c08681bb0d3e16bc2d684c31e1a1b344a841bb9f7a13b462840eb885e03ac62d85fb0fc21d8c24580c882933ef4541842f099a1ea43768b5118b60524628860909da20a404d888c82932d4462d8c1701d715c4064cc230ed62faa061c1f7082a3ef43fa80c3019203ac5558f0314ca445c98186cd163a24c404d886f1e1103ae3068fbd0f521a2458e893109da21a2064c85d258224c2061c60d03ee10543fa80c301d62404120868901924b04490863109da3e445e040eb889a183407580c910d6238c0a4814b0fa62ed41408b2308ee1a2408283b71edd05265cc911726061b344998dfe81d710bc229876b262a2d8a061c44d0c1a07dc20a87f50f22030c48082410d1203ac9a9814b078621ac7b7885f021a3c0c69340eb8c1a340470289650d3d030e30680c301d633e44c68d9a822f50dc9a940eb8c1a20d442e92c10193454c9a98dfe818710bc3b58c95085e114c23983b7089a18343e88545021620d420f885d10c24b0442c88ad042e085406080c3019205242c6894b037613a403480eb0ba61b3417480890a8e104c07983370d0a52b48bf835f048600a43b2881b0c9614443e784af0576045a2e9d3992a0617ec2e94791889a18340fb84150fea1ea442786ed0d12174c4d4814b1e7613b43c889a5878626924d4c2410dda4c1c20186fd193d26960868f6e92cb13b46ff45d3951a13f43b185d31b8a259443588bf2671) (ReplayFast.packedGroup 6 0x194c88b8ca10cf21be413294f70bbe18c449092c10f2233d468b843d089a030426a85108577014c0ae81bb04e2030c4518653222e328433c86f90d86196c258860304ca177c1b7862f0186188c3cb88db000214f431241bb80a6228c6be815d8186014c451826529ee057432982bb09f218bc3fa8c6b1cb62f5c21781ba8577177c20687e70c62248c42f82bb1e0616ba206c5df06df1e44118814d08a23cea0aec0530f22030c02988a304ca057413880c3114613e43178653087209943fa8bd7037705341b7824303760e1c4808eca86df114c120847301d60edc782827582164f62132c5750ca50576a7b86530f22177c118814d0c623cec490844d08a211249608d170182090c0098510828b20046a8413d88d211ac0698145081a02941fc80b1034605748fd40c98ffa18c2029c13d0186188c02980c9194209947de858d0c722c8c29e88f70f360dbc3fa93e31bc50996061813d00a60324650862304ca08c43168b2310de14f498a8453030a1e6c3fa8c6129b2308a132c0c329ee04f406487f504ca21bc09e80c30c72163402980c909a236a448082751c9232843b193b10ad113462ef83c909a2392408789511fd624b2268cca1222e1b7c2ef808b04ea05343188f3b124211349608d61100a345c1e7c0c10e2109960618053035f3284301859111b50326061813d00a603240d782370fea3ef45d341af8192030c09e8053035e181c2ba881b01863ef402941af9f7a18e2064c671018604f402981af0aea53dc40d80c3027a014c0d787f500a6188c064890104821674132879b079e2d445e3838717310f3e2ba85df079e3c0c42e88612582216447f84d118b6308c086897e89a3053479291b31c0a1e8c88543cf90fa349c1c38d008193014ca7b83cf09da2f041e784ed0bbe1f4c43088591b8210bc08583c912fe24b406443cf885e15d42ef86311246217c49987d3029a13443b58b62835f247431c842f0fea34b45e68c611e06217496083911c1a1dac66c40538c460a54269857500a6181c22b93150c460a5422b884d0fea1602029c4d30aea188c14a871329ee19b4118814d079e014c27d859d04822442029c71309a653dc1e787f512da107433684d3029a08c40ee8623052a4c54233843d08a606bc67a818513120adc4358f7300a50f3e33682310c460a541e784290f9e1afc4d147cf84621fbc640941110510f3e2ba85df079e16064b4898712d90f3e3f78451105221944b2413d827a0f3c37691170b0208dc8c786668b03030c09e8581079e21042fd884f0ec61bb488b918f0fea2e9c724810d04ea24aa2c0d18f0c710f3e311918f0529052620190fc827b0f3c42085fb0dda445c0618623163e16743e78149168221bc0a691811e1604f43fa8ba70b0239220a4c8410bf6030c311859d163e1bb488b87f50fce052437691170fce030c0a68d67122306148c047cf8c721bb488b891d108217ec58f94f70bbe169c3fa8bcd18c2360c22689351e76252c0a58dcb048238321e7c0c3079d13463f386311e761f3c2248b98879f19b440084d1124a20a4488814d0aea08c431182950bbe13b41e78f3a924b19b440084d1029a15d4311829529ee177c49284ed122125963fa896c924b08c479d894b089a114422489251c3124463fa8ec0879f10f498a428b85e224443f24139867a04e47978f7707a20a2a132c429030a3c2c19e83cf0ed609924a8c76d2939252620c841719f119be082866f098524d62768eb692672d4441a8c1682834ecca358140925b15d411894628403036c10047cf9246217c41a87cf182d24966eb823f1b1d247611b8231169123de3e8930326161a7c054815d1f39232e46591168403116c963821f0b7a0802446c0db27d23e72100c46908d605cc0d1892d01ce00cc10047fd89da38da34fd30301522c8c21d860303c2116c23481a3014a064c163c2c70dbe1b9208bc78d184501263cd80488187045c0618a2885072c8c98180a90505030e06187f5022e20042d38eaa8cdf0b5c1ad44a58e1e1292305c6d31cb118261e1841d0672043c77442c58d920b1425b45d58c12182c71f4117822e187c2ea80c28cd302743484117822e19a4337880f14e119be334811701861154983866e8cd31ff41168233022e030c33485a711bd19a634f84670cd11a7e34f87ef14c50a0e1418ca08ffb045c3fe888d101e2be2446c0c3111a18342ef8455262a29948838aab1e06217c49194f30c611ff608b80c30ffa237c2d3884a91932a9c7818a608e2f1c5c1a8488d89da2c72444c78b15c9221615a85b890fb1fd45fc47118e224fc2402c80f19591f163fa880f1a1916be3fa85ae8e271fd44c2449397ea1b546344213828e084a08bc117092621bc40782310c1a177c2c6868984ea18c208bc1170926203c3118295222e1b3449188e31f062352143c28706410b16162831e8d03035406c80208cfb09dc91681f087d302dc3484283814a1dd43b880d90506046c19041178926045c138c80f0f89045e31184931682030c38983e9052a21bc30682710fea203c6f18117100909c631187a10d221bb442788410d0217ec33e827106e61dcc08d875301ca168c0c4467d8c46168c4b943e98e26124c5a080c30c460fa41f2829510de19f4480860d0fea1a2440d471389261c4c437c7f5101e30c2402c8f7174d1c4e0618713100a)))) (q (q (ReplayFast.packedGroup 6 0xc94196850b099a11dc38f90e300560a9c07780f129f2024405f80dd0022544c0c3855b0fd62224000432d81ea0cb406344cd8bee069c31e832d94de186c03b8a7a864b160431b850b0c321144192832d099a1d7c3d980c1042e21ac42f87af9e061eba3d9c0ed006203bca7c800f010d1ebe3f58aa88ebf1fac53144cd88ee0f9c38f90e3018e2404266432d8b0211dc19283e70e3e438c28585f709f64e9a192c5810c6e11440ee87cd08ee0f6c3af832d0fd6298c5698abf15520c94572432d88ee0f6c31b84510f9a031c30d879b00021ebc3dd87cf0f660cb23e7c78915451ece20f8f0310ba208496087b28f771e2455c47b383ba0adc8a983f506722b723d7c78914b91d7e23b83db0b0218dc38f90e30a1617dc31e861b0f3600043ac87eb0f122cb23acc2810b3d18de23b850b152a0f6c31b875915aa2a0c5738a650ae251d42f88b268eb3069c5414637841211dc1ed863714ca2aaca0889308c6f142c2fb8ad515ce18f4358861b165d160623b83d5152a11dc1ea8453260e1fac5494433805610cc3a9869728ee1ad2219c75f105508162f8854280e3086c0498071040a4c949d442058436024c03887f704090a16a1b8496840b200c9928b3a80e3086c0498071040a16045754205840a2a6c57c828506971fac57b42858bea15445388af90a161a1452a8f0310ba2184960895911fe2f8c0608433158a0a14578861b245218dc577856702261db47c942858c3211443c486b110f61fa456b8aef0e0211643a9832106461b7c142834a840b08143d94355a9924d143ab4205840a1fdc1aa46418e22116413b8d6503e21c3c20483fb00e60ed21aac35509c3200c59d435594ca3c0c42e92c10aa22a0c221850b0bea2c7430b8217018210cc1aa8ad4886710d43f0930f0eee1dcc08d80f30eaa1a6c19043559e06217496085511506110c2fa8b1d0c2e085c060886111fe142c54a8433165e186c9148637164e159c089835488671c4443d8f25164e2b9c6b281f10e1e0d2e1fd8180840b13840d1c803069504962198f19024a068c10244e18aa2142c0638f3122f23284591861b0ec604143fb85670c0a2a0c5938b1d165e077422185e5095a143c29288fb2582231c10b84e11f4116063fb8b1289ab0f1c450407180e2200c32040718436024c03880f515ee0d2e3fb8b3a865b2b2c5638489159901c610d809300e22bac54f8ab514ea0c9c589804b161101c619684d50bea1a141a587af0b021eec21a930f0d9a1d6403887b28f5f2b143fb8ad4865b0cb426acaf715522afc5408b3b064e012c58d432d8d0a0cb41a5ca710fee2a0a196c349065a1354226834b078e2a6c52a8af91e06186442e92c112b22f8c3d783050fd10d2e1e38a9b14aa2be404f82b70bda1f341a5432d8b020cb43ddca9b14aa3c0c42e92c122a62bb2196c7f706591ece3fb8aaa8eb31fdc53246858a1618b679880c70c7e133630d859e843715a43ac937d157615a4049862d1f7a29f434287a91642133452f942904362172316c5690c5a1d662d3937c89c7138c25f4713813e51fa316d37d0c5a29f47de85688c5b2a949be8abb0ad218b4342cacf04822b8459a878b27062c5a316cabb089a07743168ae1077a0ce459a878b0c32254c4ae886b116e1fa45f1830d072918b6217876b151d15a657985478fee2cd210dd2c122a62c5a049c5690c5a151c5868b310d0a2c5c0498a5f0dca463c55240938436024c59a8b2900ee2b82378c7f316691b962f686d3013e3c0c2a087b28d0b151c53e85690c5a10bc5868b31162e132c5438aba8c5b516c2a3c5690ad61a148838547157a2ce48c7930714fe2c64229862d2705151e3429107231e151a361c6c30e5e520a361d1e30e8248122a3c5470d851a161488ef50cf21b3421787d10df2196c3638685161e2a9c59c87cd0b4e2af415b844f0dca298446481db084621749608293066e022420984571632454c53f46e58c4e438ca1084768d0b1b0c2d3842f0d0a1fcc5608a6515fe2aaa361c7f316251a160d38a870a8e2ad453a8b0901a22a7a2a3c5470fe62a0a2a3c7f30a8d1a0e2f694e08ce31fdc59c462d8f162b8a2b5c56b16720d163fb8af486330af413c8319068a0272016c4390de200b2312c2bd08b21a0a2d2c7070e0a2c722c0cab10fee2b0226ac4d5156115ae40687f315f115a62b487ff19c1151e2a38ac08ad32cec27cc7f3166d0e0e2b5881c86fb0e0c204837c89ab0f1c55644d19de64602253c80f1c5d0e360a6827486df0eec13ac27510690a661c688348327169441240938c064c0c6be813d08d20804054829905d2024c0c986e4835f014c514836f035e014c42844738fa235f4100869e86df0dbc0298a2900a63ef4428446b858600821b7c36f00a61eec5148851085e1a14239846b12021fd474d83870d7e37da239c7f5189111ae0a685750fea36e4782838d82160f249ec436f8186014c3fa8ea08577116c70b4053901e014a132d2c304931064220838c83770f1448b40538376014c13841bb82ba524402987590186014c13281bb0bbe194c2d786e70c0e3c0c42f8923049218c2075c7f501d506ee8c7815d80a605740dd82bb04e20dbc206c2310f210dbe06188a30ca632843b1860304ca53dc2ef836f09f231ac46d814d0b4e04146c6844d094e3dbc76584fb079203aa1b7c0c31146) (q (ReplayFast.packedGroup 6 0x507c069883928ad055e1fa88cd0223061c743406da6b2135401584ef0fee01b2084c70b11e501b67098339005611041a482b7064e1d641158c671482027c2f681e903b6105c2d28ec70bf61d7c314829307ea249c45b885d0d9a07f4987811102120fdc66f85b5010a3b44a0b879b1d76234c84c84ad028e055c10f806d0182077a3afce1319be021478f875f29f205ac41c859501a603dc0e8475fa82e1e6c80344ef8fee105c5e98e130c064f7c21d92bb26063b1c082809b09de143615b8327115e224c4ba82e089ab00ac3af84d526b21fdc6e8833d07a61434633846902d2231422d901d01a602141d881ce8a1b143475d44d5a6b21fdc26a4629864e106c0ed885f0c5207f226ac441064e13541158c671a2a3b4404f86371d8e337c129c08507b2094a3afc02b0ebe00ac3b2d35d112e50b23afd35d0692180c21d92bb26060ae4131807d108d1d661a988a084cb09948a94713850a50a227ccdb728523a521dcc59503a10dd615e84f882cb02ac04e816500f20752130c5f91c71095e2f6809f29f62184456882107720ce41ad9433114104861ec843904ae0cf43cf83750ee6048413046f1883e3e3232dc41f10ee1db4a38440985ea039c20482bf122a0eaa323ce4b0c6f21dc8c3887a89f33e74783845d01b605840b3888d013a13e22d8c079004116962b4930510ed0a2e21c828a8ad3044c277450d8456504424b44f9810a039a036c81900d90ec6090812f00410abe1d8937b055d13be3b6896e8867180c48293df0c8d0c462d882148613095c1ef882283f7319c70981fb1a65080e07d8e4283f752e478141a79a12027c5d140fb8a1e15b416a4071a20e1bea018c4ad0e1613ba015c07101f6142c01586b906a900ae101802501f601c4285802b034e115c8c780f528ea11d42f8842903f620fa015c203004a03ec0188071062220fc101803100e2009407d831100564dcc88384f8805701c407d850b006200941018311025611dc184802b150e10a42198489009110ce5518b2d162a2974566809f095a13ac3b2402b805610cc153850d01dd0c2607d871f00e2009487183090a72189a286c56901e113e622987eb0cb507ee3f58ad3165a2aa453181fb16490c462d3930708a60c44585863714e90c46188930708a610f437893250b4e13e45258a7714f629ac5348a6f03b617b421184ad0e160adc19688f314f2240453644f986224c1c22986f11dea1b7c14893250b4e11dc38f90e30a1607742cf890101160f9c09586ab0eaa1c0427c84ad09d6122455c8aa3159a2b7c065895311de139a27cca5b162a2a8455b8acb15ba108c15b88f289df1794196c7cd0f12143c28687e8862311dc38f90e3243e1d62101c07101f6142c012820328ea17c4184c71f0b3e438a101c03102562cbc2448b1c83f721ec8c3889e83b32b545a18a9481f7009403881fb0c3603ec0ec81ad056216020ecc7f301f7009403880fb16723ef4188918f1f7a154437d894115562b0438c85a5065249da07dc0fb22e629945898b3915062c742f684ad09de080c59d81d911de441c30b8ac10196204a0ecc6cf0bda0762101cb1d0c2e13bc25685a71dea2b0436685a501960c2207dcb3916260cb42d38a83155603ec56041fb804a07ec27c918f04051bc630886151629196e58d8b2d15022afc2fc8ae48c6f2c2455a85f915b5080e10185a7260e114c3f98b2b14fe2c6455e860f8bf22b8a27cc1fb004a13e42b5cfbd040513e60fd802500e213e42b582028b031fac59b456b8b4e3bd414884b10cf21be432d87970e321fcc5958a7f2a122c6455e87890e16032c87791310ad353e404880dc89f30674101c7eb09f10676216819d04060a420fdc02503f6463c59c832d15062cbc59c85a7260e2b0438c84530b4a0614573879b02aa1e348de41fb804a07ec1a5cfbd16720cb63ff8b3a83f700940fd8b1286231ffc58841fb83f61ffc59c41fb96722a0c5978aab16762c7430985a709de0c44560402583f600c4038856b004a29549d480f5018e31bc30d8af109122ba2192cfb70a6e1f72012caf915d60d2c57c87cd01ea031c798917916463284538861b15de159c57681050ec607740128af083f715ac038803103f603d40d1401d8a1600720fdc3250fee07ea192c7f70d0a13820fdc1fb1505086e307890283f708ac53241878bca12b427584be8283203457c40fb80be2c72038d37d0ad23ef497d856900e22ccc2d3930708ee100c1b68b330ad22a9423b80fb159e0f6c54740fb8ad22cd4983845315c21e2c2d38abb14fa186421e81dd12a625743f4870b162d024e591930b08b20d449d9814101f62ea41da40718de22cc202fc4ef0c2e0c42018c093043601c4018910700be4c9441f405fa2e610ac992850b231e4dcc23b840308a6017c266805f0fd62afc58d832515c9017e5328931167617b4435842710be07ec04d9052806301c410d8031012501263f58b1a806301242d3883f00922a1c21485510b4e119c0c384cd0092119c2d38a870852061c3af803110ba1eba018c04908ce169c5438429030e114430c83fb08ee1c7c871850b08aa4b0410b80c1063a00c4077800f00bd061e59d8aab14ca2b5436a87128093061c41f8b13018e4c1c30d845300922c2a192c78b2705061e23b85810c6e0c941968187211e11d422b84cd8fd62a020c3c5810c6e) (ReplayFast.packedGroup 6 0x263fb800882ef4b044ac8be3280603040a38d651fa613d2004c25d009609dc0018dd117a6002406d82470e2207c40be870f07f63b4407d81811d8d0026001804b04ee09746e385471ba22f4c0858d3308b252cc63394ab1da208542ff86eb0a12289400482db068205dc1da8795094a1d4a004c13f09aa00248a3819905b242f210ac0031fe22f4c6998ea51e06027c42e88632582239c10a83ef8bf60fba12ec0030096180c21d82832606251479b4215842e085406081470c81012e6e3847304ba012c3c78d150fee110216dc19905b50c3e22d8469043e0c3c076469f9746069c2f681fc80971fdc6848da315e6356c5d1841d0216110468a8c2d1c72012c9c191530f4621ac42f88ab237607d226ac13f0e2511ce001810708e610ec98180a9164609743fb869f09aa029234fc43b128a38c471c84ad1ab61c2c61680cb0c324c0c04d8e430bca19f427388ef222e238c701467d89d6388a237c473185a10ec7258789029a15ec237865d09ab09f403d82ad0d56445c36f818088df368c05293b91c8616743b691b109aa46ca220ce4b0cfa38e20c9c10b036a064c13a425d9cae000c59a8d891a6625246e883c50882319c68a8ed1064e1f4434f8bd3046a042c2bd825d227e14e48ee4441864e1104117846f0eb3233c96093808407368c72582031745097609f825d0e272f0c89f40038006336c38980031f862d0c72947138006336c7e180031ca620b40018cdb000637345988d2f083a3b6c3e68fc31ca610bc3b58e0f0f16112c2d38d85056e5294262c33903ba2a244bd4003898a000c41691d28dcb30741148b928007474c21793ad000516e61dd87ae8007000c8e985b917fe1b92337c66f159d1b963f988988b972dfc1148c028b73474c2d385ca897b22c42dc88e90b6e12f2337cc1104522e1a314cbe504522d722e5d1d31f7a4eec9db87f31b123aec02f8ea489bb021496a4471810a0f640ea853b039d000e8e98fbd00050dde26e83770f36011c709419383262152187c1730331000e9db93bb061e000c2388e6b23a511c623884c58fe6337a238c003105a172a1bbc79b208e00021adc5e9067a214c1bb81050ec620ba187d3bb061e169c8e9430f88e20d6ca22830f19bd0d6e23880030b960f841ad87190c520ef48ec91ed06521d7c6c4447180064e942e54003a76e4eec3f987130eb2000c3c38b351c26052c1e1847117fe2f4c211820712023b1a238cea508ce1b92001c7870e261d643f98b351c2637440018bff17a6042c7f89353098a51cc43587a70cdd000e75286d301123a946e8841d166a384c0a5949500062f4c78185ed0f75000e7528dd11c260ce459a83bb08aa10bc3e88b23261611c4082800327663b1c2098f730b0e17943b688848f772184139836f115a1e9c24547b39a9a260c69e47af8792365a372c6e517a51e7e6a78f031d291e1e38987f308ee0f5466f46e58dca3aea3afc70528d909762ce825d23b91d663f98d8901a23aea2e5cfc30b951c4e7e191948b97172c6ad468382960f0c103467d8912388a337c8ab0915172e0688e3889b74ec47b742d1887e106423788d103b6042c19c82d086b7172c60842df90f64a9437842db89b611f425a802085a322ac42f81f903ea0d6c1af85a905b60b4416f465981961c1c929889d278518ae1af876d19990b4e1e582d28c5335340688dfa8b9734f40688dba84af08d40ed84190216095a2b4c3e5020e0aca27ac4590cf90f06a2c83b4820f10ec3018c35020d033ea1680cf26b5055e036828502ae00ac9a0942d0fee08ac75d849710d6217c3f18683020a026c1848cde82433c5c16087731e4d033e234833d07a6116c067812104fe339a1aec22b1b123b1c3898eba850b0d24015806d0872474c376856906a621042fd8157050a1fdc7098ec70782319c2d288b1013623a417a887b080616d47684285909e1d8c42085fb0dda08ac1428d7b0ae23532142c22b082e0a147008ead092e21ac42f88ab0d0613d41ae4285845615c4a1482851bf50a2e4558837056a0a2a2b4d1d300da00ac0ab88410b7a4b449ad88410bf6213c11587f70ec63b1c08994291d0e21842c184ef91fe0a5a147d461051e0ed209bc43925a204dc2de87c0826f116c68a816907b2094c09b84d5951a51820fdc5bd1081055e6be935c80db4d64015806d02ae07ec27787f709a913be01587f70eca37441158f03013e240443188e707df3b1c088c1111d750b8e19b83ef086a0b8c3ef41fba6b21fdc0fd4383916e22e441b895f056a1fa438086b283f7337c1c1834906a61354042809f0bda105c104844304562284781885d10c6218496088e7115a0f047098ec703f60ce476885951d763fc42568217042a03040a394b503a213a433744d598ce1a1c1facebb1da2122474343c18ad2384a1c1c7f717a64f7c1cc42b98c0610ec95d930304c6036451282791195055e015806d0fee055c78394b318ce08ac15c8dd106f23b1c66f83d3067a116413b862b1dc23a1c2e58787028e0e0c76842b98692337c04283d904ee3bc415441578fee055a0efc08507b209dc9a881cf05521ab432c415797a6180c21d92bb2606225c15c826300fa337a036d3410056135403687f71ba2337c44b8bd3088234cc1938e13078222841158c67013e076c21a82b708320f7c7f390d91d7624047638157066e))) (q (ReplayFast.packedGroup 6 0x1f340c085ff0dd614247df87dd07f20fdc27e87f71c8630b45d186190402392c0b88ca7010a0f643ab83af0f263c9a100c5e90c6e21ec287809b11f612ac463418180fa03740bec7f71c8638c45d1876d113e044c43088ff02ef3e5c71141738b361372052c0190fee390c0528e3081bb4ab420e8e5717a6319c763832704560f1c97340a59746069c323407d8012180c21d8b232606041404d807d08ee20b49cc8a87019a0edc3668c91190e107464d83390c5622a4457889302ee337a03ec00903d201f43b28da280fb00240c6940700fa02941a9930301362c8c082843b03c21f4420e833901ba00649a487cd08960adc65091170ec60bac174835f082622a4458850d08be0a4c4748e4300a216ac43a8e4a81bb00240019407031a0ae402540a59bba01b46f9407d820e00240c6940726062c8c131807d0097329c0368cbc8033395c0368ea48013000c00c8fbd00962fcc0048cfd19ee52fc01580a5050229344c18d32814b012c0018019297e00ac0048cfd1f7a2fcc0a58cf7077634942c380a516ea29344a340a580060064a5f802b0096002467e8fbd17e6052c30188db08ce328488b83511a66512432e8ced151a03e43c580f3263e46748d293fb060646f2025c04b00060064a5f802b085e3ef400480a501ba17ec3f0876302e62e1c3378c111b6e50546e84173a87e00ac20e833902e61f34225817d150e1e2c2e582b705261314454848b169505f60be848b115222c496088210dba3c0c6214173805622645e98173260a122a06ec0a5297e00ac2178fbd01ba06045c3866f1822370c0fac4230d05060622587cd287e00ac20e83bb06720604543878b0b960adc14984c511522d2c3788c54830305f43cf885d10c24b0445686dd09161db462a417d93062d2a06ec8991ba20eec0fa40a5a97e00ac7de93150c06236c2338ca1222e0a04a24847726064c2c21e81050ec62a34366865d27660edc04d80a9263e02940be8c111a7a052c3c5919d234a0c0406e90fa82fb107419c835f115222bc45a889302ee300c3c5897a82ef0adc170878b080902966e88d891d8e3a9420e8339056e18242f285870979012e0018019297e00ac7de800900961b94a5f809399421644591404b80060064004804a8117454c6fd404b9b2e1074a5f8df31f7a3074015842f0f5e024c5c9810b1e06217443092c1115a012c2fd93990fc21b7c3b1808b06be0fb464d8dfb1fe2454c10b83cf1a99012e5c98f0310c223fc6cb804b1c01024e7de82810c06236c2338ca1260619746a68a8d09fa02a498f871d01ba1a2a00cc0632896024c57980191746042c0ed80091bba029400183e51cae05f46ad8ef702ed05f63c5844b0f9a2e8c08581db06720eec20e82b712a60a4c45b885d115226041cb869f0916392c0a38e310ec6187c11183f726ed05de6ee8e570f16112c3e6833907761e6c725925d123605f445b40938032024c0bb417b846a4d720bbc0a500320024001854707ca06043fb83c528be080406d935d05a2042c0ed845d087e17ec1019375028e05d40bd824702ee0946375850905b5091e19c83f30b52503413987a30915080e19c879b282e3b4480c897f02fa215a100c3c526ba0b4419393408303151c1e2813f17863d840c0843f0672457c9ae898f0fee3b1a0c0cbc3027e38042c385a322cd05f620e88ab171e20da0bbcbd304ae3a92052c0190f1e00247c283e50f0a002400c878f1f0a0f947cd800323b202940bb86eb23d60b5c77891c482ef3d14a1f841d28be0ce4149885d0fee05ce5e98f031d49029616682cf0596431c8f58367238901be09f8bc32281006600c8063a6b2342200cc019108e329a00cc0030012006498180a916460f947c28ca1222e094436f81730f3614f47f783f5208e4a0200cc43b00de25140128009020e000c00c806308762514012930301522c8c1f28f851942445c6a4931d014a51240bb8ddd185a395c0a5878b234d006621d806f128a009400c806397ca08bc6534019a60602a4591800907ca041c001845f02fa029403d85690552018c00c80ee82fb2c8c21d81e10fa20b1c1a8417381160294355807b0ad101be0048107000601bca25843b1f0a0f940be8be50302211c6ee89831cad01bea258003001210ec0838f8507ca05f40b981810402328488b87750ee21b7c03786ab293d08060fa87f71bba260c61641f59d8e319c709810f0b0e052c304885b036906067df802a82fb180c3e89303261647148ec837705ae187c248830b23d505ce001800907ca05cc65091170eea1dc436f806f0d5615a4a1a8fdb0eaa0394981417380123fbc2d187088013352c004404b8eda4ce2004c0090096329a049c7f7166a08d45e9404b908e0026001804b08b200240b9878f03c2180c21d810705062c8c981894502fa024c1a880a9004a395c1a093ef08de1e54039417384ee036c12384691f3a07c40b982c30042020407380ef00761e720bec43b040225140128177845e4d6a004c003009609dc004825d02ee036c123871103e205f438783fb0302080a0bbc003009600245798da31a1209745d1810b1cae38e430a841d185a05dc42e8f0303ea38c404d86eb1de210920bbc45102ed097672b8e390c2a09dc1418e57040230b4228843b0c062bcc6d18dc708b2390c08785871ede051c650911709fa2a3407980731101) (q (ReplayFast.packedGroup 6 0x240402583df29b504e64838f4d1185009604881091ab604e46ee8c2d1cae1e2c7188009000605bc01286dd10d6217c7818ba302be329a0b7c6190892002444b8ba3034e17b4781885d10c64b044ac88e717c61fa471c84ad09c5042604881391bba30b400484350fa20bec22f818702de198c591930303c23284084911682df395c3c5816e830f024409c8ddd185a395c004802b030e390c3de82611c95061e0488c2d0272377472b878b001200ac44b861908923fdc71881a712ba238c0c38e3882df4e0c71c4139812238c4616800902722e8c0d3816f0cc63c0c43188e71c7224047218187830e388a0bbc85d2582454c71c416f9c6204e45d185ed0006002472b84510c320cf40ee843500560de41e98e4302ee356c22c8e39095a06e4725816f02e21e643c9817f271603cc1d88487023608020dcc45907a61f3419e87890a1e0cb44618701120e4f0410093bf0762051c0bf41779c6204e45d181a7005600241bc8e4307a6108c72b84510f9a0cf40ee8435056e06e4725817102fe041434f885d10c62184149889311fe0b8c3b1817683730adc00483791c860f4c5d18423034e395c22886190f9a0cf40ee84350f1206e4082885302fe093c0a38c97121624344b1889510e61fa416e8305132506e65d185ed0846069c34f885d10c62184149889311fe0b8c3b192de82ff073c0429400827300247188897004a2c8c08286030012049409c8e430bca000c72b81b91c9605fc6509117243e1ddc3b986df0db20a2407941b98c3205343c493bf120e22fc17292de830311443c487b48123094c004802501223e140c0878f0fee10644808c671c262f4c1958ec6830302447c280250fee06020afcca10ee6445c079871101aa03640af8b22830306041178c6683033d14004890118ce384c763814b0b0e3fc426d410985d643e2048c09102121e3c3fb94b318ce362410a8cde821300240018ca1222e1dcc0798109108d0246048802482e73a945e983cb114102463fb809082130f4413f86ab05563f24591409198ce0f2c117817280fb107415b81088033125c74740098012006403e882d18f101f603180198012006403e882d192101f6a25801980fa17ec00493df00061c7c00c84611f7a10bc23b94bf260e2a1c9cc80cd105a0edc21e8b5d19be326c36693df287e321c3c583390f9a107415b89530526257445b8be5197a223c1ca8619013e0b84136868f0fd10066004807d27be02441a9801903022e8c6ee81db1cae0ce420e87cd089649143c581b91ab63e740a38383072d06e63c592450896077a0c0c009003201f40018253108e142404294b512aa034c06b80b501ee09440ac8f9f03a20fe429b937680330244004807d27be000ca1f8181185a377422480190dd6142472b8619037202946ad41b98f16254c4ae81b8803302440c08c2d001201f41a9818d04ae012c9ef8ba31c62027c6ee8339089217ec0c6808504d21b3400c86190f1609742748e39095a11042ca827312ba22dc3f48397072a1c040a3826b261e0744190918901aa03da139cba30bda238c25f4269810a4f7c5d18e31013e17b419c8449083a063400c878b04ba13a471c84ad0986238447588b510ce3ecc1cb869f1c96051c08283b884bb02149ef895501de03541234257801201f49ef8181012230b4a1f8d5b1bba11240c680190c321e2c0efc95312ba3fda0c0c00900fa000c12981df001201f49ef87f717a606046c44253831a0922048c07d00120634001809102d2094c2348203009609462fd825084931fdc00c41df8dd61424052c5fb0fba1d4c3ba87710235024605280911ab601f42fd80090006077c6534247807a02fa100c0d524f5077e22c808507b209dc9a882a90d5a09a401d80f10e961d34975930e814b1fdc048800300fa17ec004818d1b1200643758cdf0a1202141ec8277069a4d4415482db0d5a0034134409180fa02940c081df000600249568c2d04020bec65385090dd617ec1ec94b512aa02440d984710fca24541fc8fde84070d0409191fa8403186415b81db070238c42f68ca71c721c2c10087e90f12392c0b8859509b90806256870b019618643e6895d12c2258c461889b103e21c418984e7132613ac2a7849483bf1fdc0c0ce5718ce0f1c11581738eb20922052c07d00124f7c9b0407d8012000c03e80a51f7a10bc23b94bf260e2a1c066882d076e10f4648943f16ba337c0b98d6d1a9a35ec04f817d8672196a0b9c2b70f9a107464d8339052622a43788ccc814b512c052835300fa002420e817302fa390c5d18ddd0eda044c0ed833906be0b7c4548e4b0b6a3bdc72b843d1ab61f3415b829282fb1fdc004807d014a4d740c680031c263b1c00c85a50a12026c4aa8cde82e71074052835300fa000c0b98e431cae30b45d18ddd0eda044c225861906721e2c1af865b1152069c4ac8e310fd21bac284892882e7029403e935d26b608ac3fb80dd9c2615c476340a5a896002405280dd1e0e4d2206ec0a500fa0024001943f01ba17fc375850902e6390c6ad8e57185a2e8c3e686190402392c0b881df194d05ce3fb8bd318ce3b1c6c4822b078e1db407d94811da2337c19b817107b23b8206ec18d02fa0062052c07d0012063400182fb01ba05a4968845b1a2a11a42de80a50dd63efc3ee83f9151a05cc14740dd80fa0024001943f01ba) (ReplayFast.packedGroup 6 0x120a004c00f16a5000e00186f3001100960598f328027442415e86ed0d22213c42087730b82046c365874f0ea602bc34d80e106410026004890100060bdc004c0090006441c00940098006004c6be8009031a009401687a91f7a00d469e8d971ba22e1c6e18c110cde4bdc1e18587021a052c30c8f6e806b000c42787a900120634a248d7d027e3ef42dc803b006a01bc004818d00061ea47de8d7d00762f0c3d2806d0bb63074372883501162172037c009031a000c6be87a91f7a00ec5e18b9300db1e2c084916880772f4c44c80dc805b511c0128003002635f4004802d231e00ea031c00122861ec48a2403b979e1fcc7078c630452260a01acc030b961eca016c009004a16e400180131afa36245e98ea51c264bdc2f6918f06722f4c20f818d1132319c41a814b10ba4b041888210804b000c0098453087211d200cc00d0275004e0018025001206348e983e90026371c1f280190d221e8401d8013057a10e40f186b301b6117401a870f063a0d1c18c802d27190096031806d1ab6474c6d18ddd004a2e8c20f81db00061bb419c844700120eec72b87cd0f1638e430a870b0fd22574455828b0de2522200cc8410f1e17ec00c406da85a00241e28063031a000c1f28fc31afa21042fd813f1786457c23680190011018e00191d30dda00240c68dc700c601b46ad8da31c6230b46be8ba31cae38e40ed841f021617b422786150e1601bc0fe809b1a2a0bcc725824f0f1200c43f48e4312ba17ec45583630f8101be3858615089e21744ac87e90f1251ea036c009004a05ec3fb8dd1082e474c01280030012063442085db0bf62f4c76386a110c223fc03640638012063410480631ab6368c718802517461e3c20f810b0bda05dc0fc40638fee474c0318dd1000621042fd835d17a501b61c28e8680c71df40014019831a04fc03791410ade2e1a004c0030de6000c04884390056002492c882d029211d2004c003012200ac00c80090dda1bf404283df02421a9200cc0030122018c00180190122004c348809b019d004e00980d90cd2087431240198032002665387f700110066001809100c6006404d806d0006033e6be80090fee033a00cc02b00060244376843905e60bd412c8403057e006409b813902b207ec1114139800635f40f3815f185904de00c800301221bb421c82f5056a002403684451afa1f3410481dd0c32079c0ab8e391ab6368c5d18ddd0f161c2c20f88f08033000c04886ed08720bd4201806d00560ddc00c85b5185a057c621401980060064048406d805602140018d7d0122002409b83d900da18640b7809b02d204e40f381cf02ae041471c8d5b1b462e8c25680cb0e16107c2f681fd10ba23b433e84e68273000c0158091026e01b400cc01910d6217c09c80638bf6210200cc00917c60064031416982da05a200cc0031afa055c5db80191ad905be01583d90006024409b80850dda10e417a8403057e039c10784088273000c6be813902ae13e45db416982c602720afc285182101b60368c2c8273390c6d194291745024600186f323a60024015882d2201012e32692f91e81002604880090006012c72b85a7022311dc084c69306d9033e5d18ddd1c860d4c0be8da2809700ac8e9882d19bd00260488003001211848e9802b0dda3a941ba82851ba2012c05580b3019e2102079c839067e11e2067c1590b7e16f411182210802035c23c81790205012e0018fcf19bd002600186f308c2000c8e98d7d0012319c752804b0bda055c348809b29c2218c47383ef10810246379800280db00ac230800318860a1406740259afa000a004c0031afa2f4a001c003001210d47df802480c738e40658d5a8097395c5e9822b18cd009600480250096063403189011f7a34945f982411f2233f45ba8a4d021a052c224858707863dbc30c8d3280c70094031404b804a347c004802b24b201b46844025804a3ef40048f9124b200ac0258b430c51012e004802524b200ac04889011f7a012c21a879f10ba4b04079878b0dba04249cb83db17c90426025844b12b200947de8c030222312a079c09100120094480925900561e7c42e8fbd048210d460e808b1a9a4e5c1ed8c9a81174b040454091801200947c88b4316b9012e00480251f22496401582411f7a24046338ec71c260c1c0fa8bd2804b002401280f31c62012c72b89011c8602446ee844b0f16042408a8ba30846043434f885d12b23bdc6ad8e39022318541b541099cae37743c58e430b0e17943e6818d0f36392c2ce8611029e143c81d8139277d024600489011c86000c72b88f71746076c211810d0d3e219ca3d87cd0b75012e0798025001210d401589011c86024419f85b51072100423c8979009502460048435005602446ee8e570f1649143e68e31112e2e8c2f681db1c96143c0848d5b1f3a38e40a384ad0ec24efa084ce4b001200ac21a80911bba395c2259245112e2e8c0ed8e31006238e2079c7f7049206340048901083200940848f8501e6519c7638e1317a608d40b983271b12036c22e8207028e053c9ba8ed081e707a407941098012240400188f717a63a94763809f046a3c0c43188e7022103ce0048bd309f60e62048c33d118a05a423483d301a60ec40bf40258012000c04881091ab600940af86630c06328488b81250eee1dcc06c80f302360a1a0afc0090056))))) (q (q (q (ReplayFast.packedGroup 6 0x45c9fc876b0fea2a5208bc2ab05963ef4a5f8093022e08cc3a3857304b2098412e86b103bd045e1558fbd0a8a20b43cd8155000205ec08b87f50d62327a08bc5450f3600043fa811682ab024c0aa82cf045a05e2167c7f5182d05560498155059b1fd45f54155845a22943fa8b7b02aa2e62165c84b055620b444542c79002305212cc1af0c0e09643184261959613b4564425d84c22b6a12cc92112464b0442f825904b90afe49186888573330c63f82b919750aae40782aa811714240fa85fb10821f1415c8a29011613c446a408b8bf61bac3ee87710bc621043e286311246217c3a9875729f61a5c04542b98bc6105215ac7890f1a378a155c1f509122352154c22d0fea059a147c7f51c9104de0a7836e8127024c09b8bff0552052209bc28f280e04dc154c093051e0a2e6be828a85270ca432c42518dbe18841284093851e24bc049428f8c460a545ff81af08ee212c1f0888a8517501c2194251a7be225c33c860303c21e0c3ae84b7002a006c2054137835e094421d880f026d0a2606d830e81d325141fb86bb017203a212ccf2504b109a602e80ee82bb05741348c0482d305cc0b4428782d60742142c3e303ad0a0e28486ef034e545a140cfe501cd00ee805803a837708d40dd427f8bf60c9213cc6171df1099e00a82668493036412442738bd2442a138c83d1fdd09b613891d2846706bc119423184620e420abc18d02ad067e1a4819e81930d2406440538972014a0d7c18d035d07960f2846284cf006c133426b81c63f92134c15d100d080e36a860a82ab07740aa826882c7058c1014269888e0ce430383bd0ae61e3408483970b6e23f211dc5950a261c6a11cc7890f1a2e6210ec339077a0b7a103c16f1c7d07d63fa8e2882cf30c411c8b50817f01b4a7c931b017d035612b81f501b206649c2802081070f7c19e8277069a4704041802101aa3c6a0b0c60d129d05667ce816702c23c1c06d845d00fe021411d415782ae06bc06181591096203c48082070482237a103c65f043a081a130c4ed15b9096656d8a531e062a620abc2592816188c14a834902a6055a12eca7514963c0c53442598692055c0a9827084af0b0c06a84b5015a0262129c789193d09464ce8af910122cea124c07b04f2019a119c5e30bbe29620acc34902ae05640d7884b086a203c2d3813682b308cca058158847711ac9de423384e20d240ab845d1099088639082210e4e1cb494c4221a5421cdc94d421f8a2e157a0cfc0f3033e055a0efc67714e9067e0cf884b033e077c103822d1f2219920f3c15529ad077e103823311bd067e118819f035e079c206419f847608c4311819f00a6309a0abc0c901e6055c0ef884b1202081c120821d8fea2c9c1c38ae6840f1fd454141df82ae10a435f80c901e6055c0ef814d0aea15140c282070f3608442a286230b42535a103c0f3019215140c2815703be05342ba862309a1077e120866d035e24042a286230b3a06142ba94bf2302053c4058c1e82af203c46f827103be06ba064c0c902ae081c92c84d3297e06bc32f42158fea3182103c65302af055c92c80c883eb03bc07680790331055e0fa80c90186055c1188207297e212a103c231110d055e06480c303ea2ffc09e820702ad08463fa8988840f030ca5f884b0d52178c9fb858d03f60806306915309e221a20abc13d01862ffc44381570b1a221a0abc1571202228a0abc42911461b9c2ff81570fc21d8c100820701a21de2103ceaf0ff23ac2100c10d1a9e13bc43041fb8fea0d0a0fac0c924b207d20fcc07f0b6105760ae870b0e0e31aa0aec15d18a107d606480f301861e440f3d4bf0cd905763828c4c8193203c0fc85df03ea079c09e80f3185618340ae88011c9e225c4808ba11c8208b429192c1124203220aec15d15e107e60fa81e7094d07d640781f503ce030c09e862303f21ef414a41f9818607e411686670c46225c14a41f99c5a28a430688d509da131c8a98e49258215fc4f641f5901e03cc48941e784e2077ea058908837317842f18b4e834f1c7434b8756830f03b482c80f0827b04f43fa8d4282fb13dc321413d82fa496409e417d830e05f455688011016350469f94bf035d061e0be880f1a7505f6079817d0e7a144412081a7035e061ca5f864b0372178c400858d1aa235dc0a584491e7613c46b441b990022e020d3c46117fe05742e94187846208dc59f417d82fa061a0cfc0a10f1d05f60be940b101e1f520bec80f02f9061e407848e82fb2ac40298d56827b203c2fe41278a12066407840f381e6049c7de8964824f03cc407815e81d304f419a8127043e3fcc074417b8f121e346cd41798fea2e320bbc8011715057e3fa8da881e7203c0af93670fea03cc71f8e51091238a2079c0f30b6a10041fb8979195905ce38588d882df1e242e1416d8f1a37fa0b4c7071c7d057e4078159086a057c09bc137035e237a0afc435275905663118c3b0529055e21a86f31f7e16ba0a4c1af110d04ee04080f08117026c04541399d821c1c76f412f81e604bc079816b00fe074209bcfbf04e104d64d78f02824303bc0738509017d042619c84472926443206ec44d225d033e03f81c70a6502be0b1946a81230cd409a408ba67a11ec1b2406f80060a52036c011001a062a030c061266e083a01dd1432266067c8324035a13e127c5ce402d8082) (ReplayFast.packedGroup 6 0x31e216cc01317c90b5e0098c9a85ab004c65342d180263372167c01316e90b360098bd28597004c5d742c78026337a160c01319790afe0098eb88573004c6fd42ab80263312154c0131ad90a4e0098d72851f004c751428980263192141c0131d0909e60098c6684ef004c76d427580263a92136c0131db909860098d8884bb004c699425980263a1a128c0131b5d08e60098dcd03ee36940d685f71baa119c11c863c82c7147c09681630b3202a424681f903a1090e69f85f91b3108e66de861b1a7e37242fc84af1b3108de41392fe84672e941178b4c84631ba4a42422d900620345ea416781d605520abc0131caa055c0b38e4f0b26186c0aa8f470437142c1aa41579cba055c00991791ca908561c782d705b2433a108c5f71e3101be009806e840335ac73384cb1ce102be22c80af01a907d600981f50402000c4018ece840307d410087f7101a3b5428580c722f216640c98354840307d40fdc8030a9107d6009806f03bf07d40fd880d12e23b9c10887f703be03d4401820084231fdc5eb880301ea2f620fbc7f71ba907d6406880303f608440fb87f703e907de1e3850b042a1fdc63680c722f216640c981f6842b08ac3fb80fb22f2166473c84891d61084e3fb8bd684231fdc5e08489176907ee3fb81fa840318744b8850b06ae386410e8ecc83f736d42448dc083ef076c62d8c51189221ec2f482df095a23ec1f8821a83eb3a2c2448ebe83bf3b5470b8ecb043a2f5a0dcc70b053e09e20d7cc5704562f120cfc0852175064e375835906623ea20bec17d181e1d9c60a417d8ed220c20bdc6d311f105e60bc8cd10ed2323a0bcc7670eda324a0bbd1b52252082c90241738fd6305a0b3ce3d0912389a0b0c7b7253d057e3ff8e1881d7200c075415582aa055e3f987f71cb1055672e880d1dbd054e3fb8c6a8293004ca20414583ba10843e583392712494a08bc7eb1c7d0446009903081e7004ca0d40eb8ffe1fac72d40e98da21b3c68240c98fe630ba061c0131d7502460b9809081271f4438b40919aba1c0c6ac408f812203a2045c0c11e59014e1f38476808f08e42ae4013808e004c064808f01d6023c0098053105a228c0a48887085e2ffc2ff876b0dce1f84045841f1e0a042c3b1833907765092047c04700260324079882d0126259404794bf0185024e00980f3105a011c08894bf035e024a088c01301e620b402384d31096030c5ff86a90bc608dc782885d2582045c3fa88010b1a0f246c78275028e044409ac4571361045e00980f3105a212c02384d301862ffc354823708aa3bdc0b0866d046208443b583d504ee0fe41fd83ab04260c72088c66d22a607ea079c0530026011c06487f51929023e023808e8193054c064405380a611dc00940938186197a029c05312ed022e12187f91271014e00980530116030ca5f888a8117014c00983491dd6222ca5f85a7022203cc84e808b0126045c3fa94e2822f1fd415c40f38026222c0298eeb06920b34116808b01271fd45b1408ba7f2135c6508b23289206fc0e5856080a7004c02384d3297e06bc32f8013008e134c7de808b297e188c9fc89a70126014c11685630001024e6508251222d022e023821480a7011c3304013901e024c07988df0c4609b414a80130baa014c49786670116162c0fa40938c4609b414a8013125e199ca05815f0baa2354029809281e7188c1368295008e18e400988d500a63efc1fb892f0cce502c2da836101e6055404540f38cce057c049c28f01e607d2029c623052a09b40098fbf07ee24bc33380470c720aa411b85b511bd004e02386390c460a541368a2900a6045c0af80c90026240444b86870f8a0a3c3338361055215fc04988d4822f011c0298a290c72045c3fa8135174e051411d836111aa188c14a826d0bf621043e2809302ab16240fa41458fea2e9c1a485df051e1efc3a282d510be16b415f4135808e014c31c805106c2011c0298a290c460a5488b93df26061b3414781f5013605f208bc04700a628a431c8623052a09b431787f5022e2e9c0a285b5047634541fb8403051e378c19c83bd0cb6026c04f93130f89045e02380531452188c14a8ca1222e4f7c9818b230ec61b3414781f5013604147cb8efd098103ce278857c80a7030c57880531c5d011e3118117008e09b42d388a28127178c09a40479016045c04986e7008e221c0cf80eb11460aac21780f3198e24e209bc449052503ce11b85e3026d011e40581170556011c066842f1145011e08b80930a8a1b9c3cd893902aa03cc3c8822d008d055608b893901261b9c0aa8791045a1ac20aac117108a24e415580930dce076c416918f10fe16bc03e8ce2826f15d409b414582ce08b45d341178556045c2d381170556024c1658575035e142435485e3046e055c4b28835021604dc42e886104224b0442c82890cda345c49680c1076e222c9cb83fb03e104f61e48192822f0aac08b81110556045c09e81af059504f62158e6d05820a0a08bc2ab02aa045c09e81af297e11dc1ea888a827b0aac0498155022e06bca5f81790d1a05140bb813d058e15d42f188011b7e08046d941458d1a05ec358899f028a178c48c417b8d1a15d40dc81f7026e26aa0bcc2ab0126055408b81af297e15d40798477076e05e435482110bc6053c13a4179846e1aa20aad259033d045e15582cb085e)) (q (ReplayFast.packedGroup 6 0x654839423981063b0a11bc67f04dd05a604881691ac1089e6178e3b004e12b45d285ed1c9a357472d829f05fd084e0658d2301b903ee5cd8e1f0256388407d8d9c842307d437041df9e8e4adc7d441538b2e010a092c07900fe039407186d703f1010e5d280a11791009e5ef8ea91b16009c113828e804f3aa46c58125004e0a3c2c985f50421009e0928e33004e00ac1478043028e544c622814d1d3a186c45e8ea70bea0a449cc867902a6164c29087830c921d6c2b24153851e04947198043028e009c0159513188a053474e88bd044e3a9a021c1f71d52009c015828f0086311422888bd1d4e054c5dc810b083e08a4a01886b10be485474b86b91d3a05561e494aa82a70494719828f0c4e0a448718d7d0a761482021c1251c663ef448f402782a6010c01381f680870d240aa828f1c66259c71980431bea4e9448f40439d3a010c6229491177208740ef8e9680870a3c7d988bb121615540218e9683bf3b9c1474155851e05545dc85f70142434c74e415588c207a40fa828f0b2e186c4018f791d4d054e71981258fee3aa2013c28f1d52118409287eb1d4e17d401390e2824b0a3c0d6922917bd020e1438213061e04940418671029f04341694083824a08ac07d81f70ada143c18a8237056a020c21a85f50bd2106c11587f703de4c3c70b8ebf0d9a0f4c1ad8497049e0dcc435885f1122538404d8ce3061234dc19382b72811020e092822b01f607dc18a87f71c2e36340418ce2824b0c3c09287f71d1504962b6850f02a608dc092828708c215140ef88030fee05547d181ef0bea10d47548ebf0ec64c3c3668238824b08dc0a9830f0ce204941b787f7028e053c15d85b281430d54050428783d20d54143427780060d343f58276814308dc14581f70142084a145c54508c20d2414381f514c10a1e1439407051600aa050d41d014200aa1aac12504260ad4591810505a6054a15ac46102cd049611b8287024a116c4cb8212824b0a1c092899104260efc0c6857b056a0c3e3fb8eca856b1e342a2879b08c213ec1f28be125010a1e40187f71dbd08de0018354824b04940018803069904963fb8461024a116c5eb899702cd04962a887f70a8a26444018bd71b1a3b7c3cd85f722e64c0c69b809b08320c9c286860903ee049406b93e700ca36343c687191cc5089e2fa9190840f186c2cb8f7883df17d47b5419f8fe6000c3ff826c822b1c7c08a8003033e3bac3e4419f825e045400187ff057e12241874115901a04520b5d4a10942128c933411582721c7c01f819f12e204e408a85510e3e05a438c822702d616643cd816f268a4ac20cfc971027204542a8812f0e3e17cc2838cb302d21c64113879b03de1adc042819f0f3613cc71f8351093a42ea0f7c79b25164ac42798206833f4a540b7c16f056a394201fc597007d05ae2a8871f0e3204e408a816912e204bc3cd816b1c7e38dc3c48577254d05ae244879b1ca2067c6ed412fa57e04e40af403f9a2a15440f7883902d604bc38d80d30fb2146401081f9050e075401f83e3135a08dc2b0422782721a9c0afc80d232504e63f98457044e4af47de81390ffe375a09cc7f306ce3ef40af836b083a045415b83290aa21c7c38c87f30e1a03047de9491088e0ce43ff8bd90272076c7fd893686d7463c7de836a86cf50ec113cfbd044d0d463c4852880a7213402941e5a9921cfa08ac1151f7a15443ff8366822b20342a8836c812704542fb861d0fa2501c1a88093260623740f2436f846a106c7bf436d8fe635820cfc6a70e3e1e2c38192a7256212840cf86b6859f142c685403186de2dec1678031167a1874063836c806300c45b587f716f500c6018836f96ee1fcc5bd403180622dcc1b78b79085e169c23a8b7b16ca2dbc22985f916d100c616786b906ea00c41b78b7880632d945b894bf16f600c45b643778c36031a018c619059e11340ee8b6f018e00c430d8b7286eb11541b7930716f10dbe3f58b7a86db1fac5bc436b8fe61ffc69c43678fe6363a1b2cb6d0da22eea1b1c60117e21b446234361892631121afd1e3223a082c8d143058f160c42176c3bb06721dbc68942b18fd60d4a14bc7eb04f1090e33a867b0ead06ae0d588110e621d0c95540cf8382033a013c567086a1f843b1930f0d9a08440138e3b1c8a38cc726850f1c4a08e625685e509d60bb2013c02700560f74a6d42118ace10d43f08763261e1b3430d8597005618f427481ad1c76391471985e52506239447f9339052e2e94082821083ef08e46098a511ba607dc7de8da480ef29446e9823918260c1421d80391baa01dc6cc423985620d846e4823917120d7c1158da504522b442d393a51baa090c6de436184722e241af822b1b4a08a4568896706090d7e00981f71b49004e00982b194a2374a009c3051baa06b42d382b11b7a34fc30d93830f123722001c013000500ae009802a86bb004c7624357802652521aac01326990d4e0098d86869b004c76c434780262f421a1c0131a990d060098d96866f004c6f94335802637aa195c0131c210c960098e128633004c739431380263802188c0131d8d0c3e0098ece8617004c72a43078026388a182c0131b990c0e0098dce8603004c6e842f780262cd217ac01316650bae0098b0085cb004c69842e380263422170c01319a50b7e0098c9085bb004c64342db8026) (q (ReplayFast.packedGroup 6 0x98c1e3876d04fa0abc8f742c5a7620b4a15fc12f1c490aee01d802a8563172431d42a1985608a45d0429da81e2e6c14e8bb31a960a8414e8bb30596503c5cd85f5273204ac147939f0d720952150c29d17660b2c09780f517610a763f58bb485370a6c1588dee85370cd414d812b025e03d46f6429b853a376414d8df0853b0cd4150850b056237bc7de85f505390a866f6812f02560cd40238d470576379409782a085770cd42f9850705760a76095829c85770cd409c84bb1bd90ac63f58df0854330642658de685370cd42fa829b066a0a769cf828e85370a6c3fd8dec8537142c19a42998906547c240428f8f36000429387890f1a37c2130c2b104c10a26215882d019a0a0612d82c684f31fac192426f84b609e2135c32504b71fac3f9819684af051c7e5417982f207da08ec11d21a5094e22a888c847f0c141894197800608fc001819705ea20b416841978006065a11fc2bb0615086630f80d70db5065e14a819704ee000c144832b031a30ec1819491068e076c22b918f05ca4eb415f847707f609b410c83531dee3e7406d899b111a268479c829b0241086630a844b0e16254c4ae8d28832f01bc0ee8003065611240a5823f06060ce41dd8197045211dc1a38467262a0d4c201826d0c32094c1c988b71176254c43882e5043202dc21b895701820a8407342538c320d4c195814b08921e2c7ea88bb117221c44af8219061a1fa20cbc0030656065c11fc00316860b420cbc303130609b2061c7eb0185033e2c78789152101c6943849b253d012e03c80ce806b00d424e8252808f029c22a9315220e11dc23a83f907f600bc1f08047009601c409181310d024ef4a7c828080e3115423b847507f200bc023934b009711dc22a847507f200bc02383fb07c2029c03881c522f215440cb86b900da012c241407188ee115423a83f9005e011c1fd83e1014e01c4285826b03a216640cbc04b08fd01c623b845508ea0fe401780470c7e16640e6828d01e1011e2838f4701aa18fc2e381c50396040a017c45508ea029c0299189008e0fe42a88071005e095c2f985071e8e00849cf85c7250900be03880a708aa014c023847507f60fe423b85510906120435c818523f61a0418e8323053600bc97c4071814e1154029804708ea0ffc1fe8477220e4c1c2a8800f01024f5c01e80f101ce141c28581ad00561bec01d86350c66065c29585d90d920b1414e807104b604ac3614197814e11540298081007a03c4023855127ae141c015803b0b8a441c983850b0df606b4073884d1de24c549a289ad028601c412d82fe80e306b4038823f031e065c147425b89460a6211fc1ad00e209bc39791b483e74be4016411ba5f2120a023c0a708aa4c54426813f0d721e6c2a89107260e046c871863f0e3e141c19780410056120c97c86750442011c0f986c3025608a42bc825a83e70004027822906c5011e38f879b008e00c4027837106c9046e22a9315109a0c42053c455047e029c06c930727f24c54883943b08ee11d41d183a507360fec18f831d0d3a046c2e3861b08ca05f40f9871f21c60c3c188c539027d0c3e28581030d02167c35a847d1fba1d5a08dc31f1e8e0c3c37d87491fba090c08d430f863e1a74187850b289a1d5a187c31f1e8e174497c86b908fd0bfe122812b1f690bb60cb906c82fb1944a9541798ed21db47644173a876029c22a817d28723e741d4899a814f029c06cc477061e0f5400182d0814f08fc23b83b707aa0f5c2a88455260e05cc05381ad152633945f48c9308ce11445b08229021652ac66b92290f0204fc0bc914a814f11dc0b98455260e0f5c06c80a708aa1fcc98a8bd881b3115498387f31675029e22a930702e6154405382290fe631b2053c47707aa1154983817305da1c7c35b80a701b201c68ef80710e76480a06cc47707aa1c7c35b83d701b247d424e946f210d0bb63538cb882e708fc23b83d507ae0bfc0b98311064d09a6937872524e101c622a93070a0e142c03840d981b209a417643278fd62a5218ac5f500050c4635c8551076e0c4438f90e30ace1fac64a8beb0bde08a41c68cd886231ffc3f590e314a23b546358567021605341148fca861f11dc1ea82978fd60b1a0bec17d07f62a1a0b9c2ff08ee0c3c0b982970fd60c4214bc23f0fae0d743c081e907ae04fc086914b08b208a423a83fb052e05f622c80db10920e844cd4173861e08fc3eb84770f020bfc0f483d7027e0f542a8817d02e6042c8a582290fd62faa0b9c7d70f0205cc08687eb1b8905ce8a5822902e505f62a8830f05fe08fc3eb817d04521e8c000430f88ee0f5c01583090a0e17cc9d3863e86131fac17b42ff88ce11dc1ea82fe810f3c2c04342ff8fd62d8a176c47707ae08fc8df80d905d90bbe0a48302842b085490e425d8fd6097211ec23d05de31f466042ef8da21b3c63a423d804e08f463d42ed88b20f0215dc7f704d90ad63e88166853f161c73c42998e661ca485a428fa0de1ca4835428b927e18ea143c5ed0531097e08782ec804b10c4012825f06fa0bba137d16103424252129c2530936429a129c499006b00d42508b9c82d32d1c1178b9e812305a40488e5a849f16fc91d42338a9615348db4191a30642240c89146845b158c3c68252835308d41164195846608d41148c2e8077402c01d8195032206a48c04195a10a) (ReplayFast.packedGroup 6 0xa6c36e802b297e2c0a122c073007221749608119158e36d436e8d4b053503d6120829a80e7091403980f5019906d603b829d187e39dc0a594d480e706d4039803900ee0a741228c411d1a36d473c842704821a0c14d4245836a01cc01c885d25821fac6d98c3f048209120dac07310c22164066861d04a218f431f85f10ace0334a898147023201dc14e859f1a2a156c14d800107861e2c0da810d1cf109460f480cc83db18fc0f4c12f035901ce066811900562c1403984bb0ffe2c0a039c11914e621749608250807301cc01c81e902320964039886110b2098c0f6803903d23ef4931885d258232043f98e7c84c701cc0f4886110b2033408c8077053a17bc3ff8b031cfa0f242bd893d071a051ca898c3c83db033408c8077053a2c1473f857b127a051c0a69513187d01ce066861b03d201dc14e8861115a0464039829b0ae2098c0f6848b16062bf43ff92290a263bb458241ed819a01dc14e857103d9098e14d811900ee0a74015848b03db1d8c3b482910d7239da039c0cd0c3607a41a4811900ee0874050813f1e8e00ac1e4914103da45143d587b70002452c3ca84fd0f0210bc2fa8072843b1ae406641e9819a087435c81e884a3033408c804715f6454c55941e983d21fac01c421d819a0d2408c8077027e02840f487d70f021da48a541e983d203341a4811900ee0874050813f1a961e045df914a843b07a42299307019a17c403b829d10c2216442e92c102322c1408583c9043a1874a8992690c7508767468c3f02322c140668c8104c507a60f4829b067201dc14e841f0692218445680cd02320ef42b8821d014209f473b421d83d20a6c066834910c222b442c885d116a046403b829d0be20874015810b091625fc3b182911cfe186c2c985131e3a157a10ed4bf0a0a12ec9148c3f1f6639fa0f4c29b10c222b408c8077053a1fac3b4848b160d046692c81e91dd604ac0668597040e1ae408c8781177e47fc3e387c323de481c1f086b683d34fe40f4829b0232033403b829d051e04ac7de8ee7055e08741288e7483d30b2c09581e9023236c416893a505890b46165812b051d0b2e08c84571f7a4bc46d882c58ffe36ca08cc0cd08ee0f5c162828f023204aa162c77f0199046622b861d023245e2157c12f1cf909663f98b0281eb1ae401c407781ea2ffc03b40f5847638a411d8077280e485a03bc23b00ee04aca4880cd055e0074712407784b208ec70e825900ee08ec1578e25019a38a42858d550bee0b1411d87eb0f12389c9c180f5184901de11d82591c3603341578e251c3a12b47148551184a114430c81dd22e6340c28585f700ee387c2f282cb196638843f58789065a389c000870108764a4c9bd8754859708ec70d8e290aa2309403b8e1f0a1600ac0c082c5a73e388212cc2af019a06b42fb9315273e114c14740cd819a0962157c23b025e04ac12887f31c5231042d3820084a31fcc887423b901a1fdc11d917500720ddc74542458dba0a6a11dc003058904a6230823b025207d20b0c2450f721e8c0b04245848a4acc3d6929c848b1eac3e192a8821f0abc08780a10489043e1288319021e0baa122c2af048a32849fa42c590060a0a157c2af0f461edc8b742afa2da1eac8bb42578d72352c1474013841204ac6789325002506e63f98cbe820b1fdc3f993f51a064c94712407780ee033600190ec80ef01dc43584b908a2082409587eb0fee1fcc12b8047035a48a414780cd020a35a2066c209025610bc06681b919ea00aa12bc2090256389428592291c4233d4015859922f106e6104812b04ae454c7344105a2a639ba03bc4b9041204ac42f8f03053a1fac15780031e6213ec59193df020a00ac3fb8077037212b435c8e6880ef11443f9815500ed06e60018f312372000c104812b04ae1ae45f081b91cd10abe1418451041204ac27d8db30fee389c31384d7020a00ac1e494ab04c71ae473f4257808e1ae46b141bb9ad2011c713414f9b5650a472f40a1820a189c122403984ae38a48ba8e8101422c1c01c829d04ae38a40838263029e310412c81bb0fc63e8c73341bb855e36d41318259029e31042bd886110b206ec4bf814719f60a6a157c26304b217d420d843512021f8473c87630bd2404490a426382160434131414f90060b4c0a78e8d0216098e73c89011b69095e01c829d1d020284583857b020e09641318db50216107c1e4825718820534a55893d1f960fb442b8e8d115609f680a829084af028458382631b6a0f2401c829d02163a042bd810704b23ef4a8982571d19098e08381e984820a3a083c0a1160e09640958039053a08d4714812f035a51d407f863e814302840f4812b020d07a612c94911f7a115c14e8e8d03d24dcc25d8d1b1dce4bc47338e791bfa36d20f4cfbd221e3a2a083d3f9051d02860838e8d1c5209647408039053a028414789711882110c20d81f5067a0f4c21a83791cf215b4287835b03d2057c74541e9886a09642fa80c70a164c940c987e11a36399c7e48f0302fe21740a386f6820f200c71440a19c520964095861d025e3a2c40180c71d1900e612c81e91d0200e409594910c3a38a409780a1018e45d201cc28f007238a4216876b197500e68ba8e8104b210ec01c8c41020e0b14583410784b210ec01c812b197617dc8b9890502c60f6404293031646041c6da8e79091a)))) (q (q (ReplayFast.packedGroup 6 0x8020aec107195104965ad8b5503ca079a08ec1cd03820804081c61b023902861e9807900fe040c10081c1039a049430d833f03f2087428580e501c619cc2b0855f043e173c050869d044608dc0ae8bdb036a49c210ec61b049e157a092c103024a30a40398c2a824b0f4c3cd8103040207040e68125049e142c33980a9029e31743fd8c60824b01fc1098103040207040e681c7298607e4119821d22f218fc07282390446049411b42398b820ac211bc15d0e322f6c93542338be25342111c681049508760f281ed18a5084e10081cd26f102a60838be6809708040e385f725760fe499481cd01ca02a4127804a820708040e081cd038e1874111840127ce01fc0718479049e040a100c28107ae01ba035c2d500064f1a009c06b002507be275801283db160c00941e98af2004a0f2c577002506ee25180128373128400941b5893e004a0d5c49d0025024e24d801280a3014404941898c2e084a0c0c2cf05c50516224814482ff0a340f2413b88c207d2059c0b30275023e690808e82e745e400141398272067a0b5c31529e10596059816480331fdc4018ec0802f005c00c415f80264d140b5415999521b3c65141518b0a004a051d30f01461f720a7c233235e154c94f41478fe62034656413f8a12141c099c19f04ed04be30d828a82571fcc871818d28ca189a089c37f00550126a5f8048821f0d8c1b04101a65a536c099877b090600dc96940db8356204413488110e561cd493b4021810201ec0104087994a2d5c0898c8a80bb017404340c581b6031421c831511ea4c3a07ec1d7031200aa062c315087203143f040f581fa040409040c58006036c28383150872043c30e930f02560af417482e701ce03d4062412b8a0e22ca090c1d10575043e0878f790005046638c809102de4a9a087c00301b6141c2e24097899e12dc04b80e6820f1a9c00941058106335207fc09d1105036e00180db062a10e43f093ed0c7d03ee1ec86b681eb02cc998800881b7036c18a84390fc1036e33f80f1017602cc24140cd985e053472640c784723912062d239046e120a050c5cf0a32205c0104077854a1ada039c489002501c6114810b0892052c7f894fe80c715ec49e4035806a004a02bc243090900e62a880031f3a3bdc01c817301e61e6c038806300ae05642ce824d04e20f6c2ee835d2551015e01c805707f64eb2031c5510072067c13b918f2922036c03180ef01ce142402b82c3048d015e2a8803902e63e740388ef7033e09dc8c7949101b6094c1f080571e720482031c0710aa2067c01c81731dee036c13b879b01e6117496385bd0b8e3e740ac89a10bae004c12685a1054e150c33f84830a12018a038c4770071018e0a8807080af00f407340398aa201ba009c23b002638a401c812b00c6015c14740638476004c183861b02be4fd40638e2480af004c9fa8013047600e4612845102560c1c03b829d0bea015c0318ae9196638843c480730ace166407d8e1f086a0f4c19e850f103a051c08281ef0592108c0bf837306b501ce11d8013060e015c31f4063802608ec01c8c250c3204ac03b829d00c638840a68789030215ec09e8e1f12023672031c23b00260c1c2fa939f00af004c11d9301060d00e611d8013060e187415f80c727ea004e009803900ae000c14187eb020d015e009812b03d204bc30e8039023218f407f90e280730334009812b08ae187ca8a8175062e01dc08c8fbd1a2a00e435c855b08f2008c2a2884d08ee014c3c080a1027e2efc040810f20e21b041c4915c8073004c0f6812a8027033401c85f1002607a4a3a4039819a004c30e8039023201dc14e806300e6179c02b859f2642031202bc063007201dc14e80730bce004c02b80c59cbe3c0c8c78d1080af004c0668d15053601cc7de95130c3a00e4990855b00ae06e2039c0cd0026544c30e811900564c842cf8d150ab60a6c335800080c7004c7de8039023201dc14e8b051cee353c8c78d18802706ec00994bf019a0a4477a86790bea03d408c80770402028409f8a8d06d21abc28393a700c5004e06681bb04ae03340da81bb043a0a4477a80f500e600e403b829d018a053c38f85ed1e0620d4009421d8376033437982c9036a03d4039803900ee0a74100814f0bda20d46da87f3002508060dd8257019905560858154837706d401c8077053a080426f88350bda3994a148e770792042c03980cd047606ec226834f295639fa100c0f51b661fac6da41b5823203d4563811900ee0a7401c942915fa033458381b516061fb412b8b04836b04640158b07297e2d6207ac119036a2c1c0da8073040203d401c81b980ee0a7410e8e8c836b01cc100811916b201cc10080cd01ea090414d86dd10da21640dc871f21c611dc2b383b70fd606d20dcc0730372080606685f50b4e0904147861b273e3d1c0d687f3040108762f38e7881eb090410e828e80e731049b7811914e600e40668077053a31040398c0b120230dc6a78bef264a498a039cc41023229cc01c8077053a20d42f68c33297e498a01cc03900e603d47de8c0b019a01cc07a8fbd023229cc148876310c223fc03b829d120230dc1398c390c363ef462080c724c503d6066807305221d8c43088ff10ba4b0408c8077053a09144808251160e39e414f810d0bd214942d6935301e90946039824510ba4b0408c87f30482) (q (ReplayFast.packedGroup 6 0x24c85582a7253d014e037882d003b02040378457003a16d4029401d8186040c00e804903b6020401c82d705ba0aac16f82e105b601f416340c3820601bc14480c2820730ec03740dda82601ae01b806a8187020422b83e725e502f61e483c3068102de13381f8814f05c405385970205029e00193f9052901ae01e80f0803f142c00182950a16007c040826a803f007c03580b70a16142427480a700560e0406187eb04ea17ac36a84ad017a09bc0a580dd10d6238c94140bd88ae5244024884d013e0702053c82d052d007e03580b70a16000c28484e9003e00ac92c81110186119c02487eb04ea041c25694ce803f01ac05b850b0a1213a405e8127014e0a4c1548343095a007c22993150091029e03580b70a16142427480a708ce0cdc15c8049095a007a093c4e90a12142c05b806b017a04ac0538126825702041a140bd870202f40888127807209ba05ec0bd01b212b406140d98fd609d205ec3810222119c024801f04b609d200fc229003d01ae05b850b00d6097205bc50b0e3e02040cb40a7814e02f2047c6170452052c81f935280d7023c28580b7051201aa05bc5090056142c04782c1055612b405b82dd09d20b1c385806b08564eb423a82d908a606240a582d6816f023c2858003220e056a047c0bd0a12023c21580b703fe08c4016408f8e3e142c2848289005611dc1ea83db231e023c0cb40bd8a1601ba047c04904de0524038827881030364037403380220204093401d8256007428380b9128a023c05e86bb01e20fdc37f80330361007600e813908762c8c2fb8694803b04e4a48801d02cd04e60019491052904aea48806a811b073491b4029805220541d6405f88ea0ad202cc4ff0005013e2fb83a700b2068c095819d009e34b43f68d2a809f017c02c812b03461c7c2fb83a70df605ec38c8d71038e25f43cd81390ab2013c93b8329011905ee023812a82733a7c0bd8e0a80bf04ac02c813903463a8475b8c6100be011c6c141c78fda335a095c12b1ca21fcc02c41a38256501c5ff81570ffe0162095c80d00b1044e63087eb18bd02c670687eb1c150166058850b00b206342fb863f0226519446d41138162044c02c818d1ca21fac3428156822707ec058850b00b2063431640b19daa01643fb812b1c99016608980590162147476940b182260164a0385f7074e10ca02cc50b016204b402c80b9017502c628586bb265202c40d18599049e051a0d1c6bb0435016609680f10392016405d41139656006c015811315e224bc3f88b2c81430a8411782351691018e114814d0c2615ec050810b0792018c09e83ed10ae1e8ca4641a180e638fa0c8d23902d1063e6388ca90da6328a064c0c9186105a60b481b5037642a20b4d0ad03724a6208cc79b012205bc08c81b92175047e08f932882ab3cac07b815c8107020c0a2c0731c7504de0dd908281d3055c07481371a1505060c881410342063c83c414185da44da09bc6d10406009a018c41b083200c207fc1b521090346637816881770a3479580f080930b3400181a2803f17b47818541003d00be05d8049003600ac02d94bf011600bc3f58b2c805f00ac017801b297e034455f85f915ca50ec54940d18fd6006a05dc01b0056016ca5f808b09761332024c01b0056012402dc05b0089022e045830905e9022e01594bf0265016e3f9801a808b006c1a2802b04ee011430d8f46808b09dc58c8b2b0ad629fc0238abd0c1e114c98385808037006c541802b1f460bda00dc01b15f20114555802b0de61382022c01b02aa006c57c82f700560114560805b163a185c283940714ca02ec59c86eb28163efc56a83fb014a2c9ca14857110ba2b9c54a92c1011607c205dc01b0281016e00d8af9005608aca038a64808b006c57c802b280e2994115804528162b541e382651639011600d8af90056501c532822b1672034458e401b80562c7400d8aab038e2a0c0228b3b297e04dc59c4045808a2b9ca1d8a94808b0bdc02d8b3903ca2b0458e81c71506032c00d8aab056e00ac0228b2f028a076202dcb1d038e2a0c00d81371555006e0e38a830056079421582f70412141c05d80f1030e03b402d801b03ce003c07f41e780560bdc28380bb01da03c402d850108ed079602382f6826f0bdc01585f30a0e011c23b939f15822cbc09b8ae707aa2a520e3c2f7005612ec1a541c1879a1da40a441a38fd60d1a0aac1a32751053e12194f4823b4b14a748204820f0c043b4826c812b025426484b6815342c40d5928c814308a40aa40999a161fdc69b404b833e065a00fc09f0daa130a000c1cd0382080408181cd04024de40e682010096007c4d381c12a260f5c000810701323352000c2010096007c35b81c70c4e0704a8983d7039a053c2b18001236e45bc05080e501c643a489581eb04162d22050c24f02b902660f280a9020e079c64e404b839a080431f803701c623d408e80a1009608040e681c7042603947958483265a0bcc21281470cfe173c28a81f90132531409d8c7082e700dc14c401f803e08020aec037028e1202050c213040207340e3807f0142142c1278f2b028f17c41d940a1839a012c050811d0276059c0b9814719510496083804302ba08ac05440a187a6012c10081c1039a028408e879b043a142c0718673043e08ac092421f8f3605bc0ae912b041646da10ec1cd0c7e) (ReplayFast.packedGroup 6 0x2f84079806500350066031807b01a6030404b802b0062016c5f089010c0a03cc00c80650ace06843c487f3019a010c09e81f680c701ec015803101e60064322402b80f62f8406280f30032034c032802b00c638dc0508ba11c5e341c0f7809f04fe4322031c07b01a600ac5f0890101e60064032856700e603446148b9f1c56367c0a68286806703cc00c815701e6006427280f3003201cc08b401580d601ec153808d289a005432a81871f6e012a00dc0a100e6034200cc7f700f6034c032801b10060064117823518da2f845a8401980f6034c00d80650796200c406801900e63b5476b8c61018a34b41328d83014a1bac01940318a6e0d6200cc0d300324444062890117c200c43fb8eb717823704031801a80c3313c3f58c5080bb061423b804707aa018402e80ee80cb02f403d80970182167a020c03f046a010a01ac1bb01fd00ce0359238804b043c11780e880030f840004005800600d400f932d004a0acc15683df07b20f84019804102d200149a5802d037e019c096812302ea04ec07482f3013a09247b48118800b000c01a932d004a0ab415983d907c200cc02083df003e01c403280050072045498f803f0c9a04a423f4005a65a0ab4032802302e2003c01e80e7122a0bec13d8004804701b40c5848101ea051a002c06502d24cb401a801f02e2008c01e80e70206050c048815f0952029c0fb8005015647240dc907e815702ac3b681ed248502ae0d78e44814f05a411087370e4e06e48574091823a51540994041803e000c366923900de0954197805f011200440068715263e00e408e818b01d614c2012c003016e009406280411f7a169c9d2810d02b602fc19780708083009400180c5006a007c048819102d2003c38a803d008201bc12a867b1912039c0eb839d0df21b1c48083e302120e7c18f820e8123000c01280c5016e1b3403381d701224ffc254816a812300d400f83e3014e04ec0c74067a68e0162012c0b700064cb401a801f004a03f49a5832f25a605a411e800303aa03f407c82f319fe0594979813b02b2055a012c0c900ce000c0bf81390b8e030401a801f032205a4098803d0676009417c4067800603240bf81390b8e4cb401a801f0d9a0bcc67f80e1268600f4055867f25f2051c0489317037e019c46b81608193000c01a801f0df605a400f823c817f0ccc05f80e6816f000c0888145025a135c0a582848007000c03d409181ee051a001c079023e17242de85c7027e038c07280030122092c0aa400381ca038c00180b6812302440428001023e11dc00f813f01d602f40a8810103e9024600f80850d6e23d40428001023e11dc072807f01c6007c09f807901d602f42e485c702923cac241810102ba055428f92f9027606f4125809106be03220a4c0850002047c23b80e500fe038c00f813f00f203ac05e85c90b8e3cac9968483020205740aa851f05e64be409d81bd04962f6c1108091036a05da08fc13902923caa001c11f000505ee988800282ab0554001404f809e000a0b9c173000505d67418002828f051c001415d82ba000a08ec11d000504be097800282e30a640014047808e000a0b1d39f0005056e103800282a7077c0014151844e000a0a7c1530005052e0b1800282934c8400141458a06000a09cc833000504d6208800282672664001412b9e8e000a093c29100050446a0e8002821b3bd4001410992e2000a083c1ad0005040e994800281e748a400140ed844a000a075c61b0005037e319800281b3164c00140d38b32000a061c597000503062f88002817b187400140b38a0a000a04bc63d0005022e31d8002810318d4001407d8be6000a03dc63f000501c60e981d1010a0002037c4b1018a14d202fc6c5012d014604981bb214900fe01f8055008900fe01f8045828a393201fc00300a200fc0224051800605147268d151bbe396c71d8615007202447228d5d089e1f340a880eb1cb203140288d0b174a108c15b878b0786076c2f4810d0fd225744af896110be20dc42c889b03fa026c04f80270a0e03c4076806901820e2c0db40558d72000a029c0731c9900ce01980028093101c00f805e8067142c15a401da2e6000e099808100de000c5a182808007020400e826f04d601bc38f81970066000c024807100a60c22001c08100de014c040806f08ee0edc38f819717fe03642f5800308ce09840198421003a09bc0ee826b00fa1f2c00f830907ce052c04587570d9a015407788c100f60974421810904be08fa02acbff0286015406f945d0175015602a82ac811701bc23b8bff003e0a9c0a780f080fb1c7c04081970f96007c00e80030ea61d54366806f04de09ac0ee835700fa0c240a58281168600cc210833900e201245ff931508ce0364201847704c217ac15382a301de10dc060825d056e524c4a1886b129a264c08387da80fb02040378053905a0a02025c1a70ea500ce00182ee8043007c3ab8fb701e10076001829500fa0864029801d033e09dc00f808100961f2c01c8003292204d418b804904c205d406981db084e17bc13c8479004200cc078802b0136022c15b80b30216250c42e8eee81670074040804b08ae4af40a4408b803a067c13b801f00fa0c5c09a817508f202cc040825d009501f600182950102014c00e8457257a022c05e879b01e6067c13b801f0b42173494392810356))) (q (ReplayFast.packedGroup 6 0xf7426c8019003e00540fb401f800a015a005c005039a03c47db8005039a03c405a81cb0d76026c0699413003a002c010801b818604ec069801b018d002e00281cd01e202d406984850016171c095400b8c9e00140e680f1038a530c06a804b0015007639c80108033001400b80db0e3e01ac97c8484802f001406e401596be333c31b8cd48027001400a40118022001400a80dc8023001400890a1012642b2008c1ab03764a22006c09322d5002e32693c9000a005497c8009001a19fc005805902c6059c2cf80050cfe0054487864d0ca2002401586a327f205e406780512565003e1568cd48017030403e828c801301ec002c009000a04fc00f9151006e23d424192f9001900260048005001619d433d800c8017002400980e7000a04fc00f8483001e002c3718cb50caa4f24006c035004e0092005c013027e120c006800b002200b400b8005003e00bc00e80fd02420064018811501f6008a018c13f005a005c0098483001a002c00e8011005e04840608030803304fc090801701820064018c1350305007606080df0a560072004c01301ce005c09f801f0d92002435b801900b64cb4019802d0062120c179800d001600bc38c80391e1600ec0a08537008500ce00f92f88013007c4ad801301ce04fc004831b265a0ab2004c01301ce04fc00f8f69265a120ca8d800d0066002201ac035004e49ba01ac0270e5e4aaa00bc13f002e11fa018c13f003e3ee40628074804b1d043949276802f001400f92f9004a009c00b803500624aac95886790f464aba01ac7410e52095493b40318e5e49d493786790f4649ca013c7230e761ccc93840258c9a009200bc01f25f2193c3288005002604fc12a8481004e004400b80308057030c3cb4027a68a3cac053815e802f155c28d4005804e04fc00f8005006e046a002c13f265a00f401580270026007c07386c9008217140028f6908fe005c01a40058026039c013801f027e4cb401f8041008e00f42e2805926fe040c002805b05e6041c17d8039047a06548f090cb239a229c9014047855a0c6c38c40418026039c01f813f265a009c00f8041055a0acc0a1831b07423da40168120808300fc01e81690026007c09f932d05e60104254804380b208f2020c013007e00f40b4801f000a04fc99682f3020e010407e83eb27fe08f2020c027003e04fc0f9403f9a1e009a01ec027027e007c0379322805704fc015803d00aa4d2a01ec03d003e04fc013802b1a1e4cb4083801302e605c40738121001e25ac1568ca8807b007c013802b007a016c09f932d020e00fc009937f01b2040c0bf8255032a010201ecd0f000900ae00f81070089009e083801f004e38ec015805500a500ae00f802b000a016c0838027007e004c09f803d26fe040c0ca932d02fe0954020c425030100f600f8107004e38ec015805301d601540458315027e007c0bf8f2b04aa03a40b44027807a007c015800500b604fc9968107004e004c02080c100aa022c05e8167018a4c0c4808043032a07dc04c810b084a027c19790bc80834cb42548f2b02be09542368034807b007c015800500b604fc996801301024dfc2e28103007a015412a82fd035200d201ec013027e4dfc08185c501be020400f802b000a016c99681070b3e010c2958235006a1b345b3808900be007201ac2f3084a01644018d34806702f415682b30dea4c7a002c013027e001400c80c308fe1204328864f0022146c0184017803e034c02d80d901be02040838013002e14bc0818041032900be07580c10a260072015c0250d3600ac0718321003e04fc0378107002619cc03b86b7010a016c017868b02ce445c0bd883b01da0652017c2f31aba33bc1e58214805704fc01286550026039c371801f020e00bc04080df00de00ac00e81670102007c09f806f0c9a195c051852d00b100ae00f83fd005500c606f8081001e003425b800b003900be012801f027e1a64326812f08fe00b424180c1024203f4006808b017a008c07d8f0a80574c3c0b34025803e4f2200dc14f1c9a18dc0fb4013827e4d0c146932d007a3edc32780c1012a004c06f852b003600762ec83ff0091006e0f083fd081e00bc1064017803e041c15a85d903c607840ca4013803e31dc09f828d0032016c9a180c11f6e00f433f80e50056064400980350e6e022c083813f003e02f40ca87dd003a0092009c0e5007a04fc63b8191051a4d0c32780950056007c00c805b265a03840099087214e3bfc78081e9034a066c83590770a7e03e405e80eb030a060c027801b0482005a009c1b90026449491e83ad10f224ec35e92f9253500be17894f8805700ac84a81b924cd00ae0dd81b52125006609f80d30009005603d8019002a14dc093401581e600540158eb50fd63ada015c0f300f6034c03280c1012e181400c802f002a044c0278477076e011c2b3802b179a360c76b82290196113410b886b10be288c26f809b1b9603c41208069011e02c2015c0f300f6034c0328019005e0054089804f08ee1fac5e5822909660f5466b401581e601ec069806500e60184079807b01a60064017814d00e611dc00a83d519921fac665401581e61e6c01580f300f6034c032801900ba46b40d58093002900ae1a8816c802b03cc03d80d300ca006402e804708ee46dc83e80150ce50066019801900f6034c015803100b6) (q (ReplayFast.packedGroup 4 0x1e00580d3031a497c001909f01e201344878fb7000e00a400840038002007400181cd00310006010801d000a11dc1f083d700021adc4d3822d002900860618008803b0014010807a801b003400e402181a6001405d8021039a11dc03f80790392070c35d800b000a034c061812b02a6171c0c9819925ba530c3cd878103ea08440b7929680430014078802b016a034c06180dd090a05f4010801480570014013c0d301750086002800b01a600843d190a301ba06ec054402181a602cc19880f0801b06ac006401d826e47d200dc0130b3d0056028928f035642ca006c093210d002e00280d301ba006c00580d30186001400a81c9010a01fc48780bb259a4dac35d837b1e7e04ec35d800508ee021c0b7800d22dd005606180d300160084012800501e2026c48780bb00d64b3495b80b9003a005408281f70d4632a2012c90f0565006e069801b0047001403584848037193c32680170036002c00280d3018602ec33d87510e3a05f4057401781a6005a00dc00b08ee002c0698005121e02ec03592cd256e006407880ef003a026c05c80ad0366006c0e794ef29820ec200cc0d3000a01ac95b92cd0176243c06181c90d760dec09d80190089002e0698005001602ea00fc0190035002e00281cd01e2026c0e580d301861aec05a800b07c2) (ReplayFast.packedGroup 2 0x1000a004c05d4001800203ac09540018012006c00b80050006034c0618001003a001c005890f004e03c405c802301de026c7db800d024a00941ef801e801b193400180d30186000400e81090072035c08a931f0106003a005c0030019)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38477 : (runProg 6 (evenMask 217) (s38477,get4 s38477 0) p38477).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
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
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 58] [60] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h20 h35 h60 h64 h72 h80 h88 h98 h100 h103 h124 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u99 := (R u35 Z1765 35)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s38477 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u64 (R u60 Z3276 60) 64),(R Z6484 u88 88),(R u1 Z3 1)⟩,⟨(R Z719 u80 80),Z4446,(R Z7472 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1489 93),(R Z5227 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2364 109),Z5688,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u72 Z179 72),Z3495,(R Z6782 u80 80),(R u72 Z179 72)⟩,⟨Z972,Z4935,Z7716,Z972⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u100 100),(R (R Z5330 u20 20) u100 100),(R (R u98 (R Z1760 u97 97) 98) u100 100),(R (R u98 (R Z1760 u97 97) 98) u100 100)⟩,⟨(R u113 Z2557 113),(R (R Z5778 u100 100) u127 127),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3713,(R (R Z7070 u80 80) u88 88),(R u65 Z447 65)⟩,⟨Z1154,(R Z5016 u100 100),Z1154,Z1154⟩,⟨(R Z2055 u8 8),(R Z5453 u127 127),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2787,Z6008,Z2787,Z2787⟩⟩,⟨⟨Z559,Z4098,(R Z7300 u80 80),Z559⟩,⟨Z1360,Z5113,Z1360,Z1360⟩,⟨Z2255,Z5573,Z2255,Z2255⟩,⟨(R Z2995 u124 124),Z6251,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3337,Z6606,(R (R u65 Z34 65) u97 97)⟩,⟨(R Z772 u80 80),(R Z4550 u127 127),(R Z7505 u88 88),(R Z772 u80 80)⟩,⟨(R u29 Z1507 29),Z5256,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2433 u103 103) u127 127),(R Z5711 u100 100),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩⟩,⟨⟨(R Z268 u8 8),Z3545,Z6858,(R Z268 u8 8)⟩,⟨Z1029,(R Z4958 u103 103),Z7823,Z1029⟩,⟨(R u35 Z1827 35),(R (R Z5363 u20 20) u100 100),(R u35 Z1827 35),(R u35 Z1827 35)⟩,⟨(R u113 Z2616 113),(R Z5806 u127 127),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z488,Z3758,Z7145,Z488⟩,⟨(R Z1197 u88 88),Z5037,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2152,Z5479,Z2152,Z2152⟩,⟨Z2841,Z6070,Z2841,Z2841⟩⟩,⟨⟨Z576,(R Z4186 u127 127),(R Z7336 u88 88),Z576⟩,⟨Z1394,Z5142,Z1394,Z1394⟩,⟨(R (R Z2293 u100 100) u124 124),Z5601,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨(R Z3051 u127 127),(R Z6319 u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3376,Z6656,(R u98 (R u65 Z70 65) 98)⟩,⟨(R Z802 u8 8),(R Z4705 u127 127),Z7548,(R Z802 u8 8)⟩,⟨(R u29 Z1555 29),(R (R Z5276 u100 100) u127 127),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2487 u80 80) u128 128),Z5732,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨Z300,Z3589,Z6914,Z300⟩,⟨(R u93 Z1077 93),(R Z4978 u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1947 u34 34),(R Z5388 u20 20),(R Z1947 u34 34),(R Z1947 u34 34)⟩,⟨(R u49 Z2688 49),(R (R Z5837 u103 103) u127 127),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z509,Z3825,(R Z7191 u80 80),Z509⟩,⟨(R u93 Z1292 93),Z5062,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u98 Z2182 98),Z5519,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨(R u64 Z2858 64),Z6118,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z599,(R Z4266 u20 20),(R Z7398 u80 80),Z599⟩,⟨(R u60 Z1420 60),(R (R Z5171 u103 103) u127 127),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2315 109),(R (R Z5631 u103 103) u127 127),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u60 Z3068 60),Z6378,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3454,Z6704,(R u65 Z125 65)⟩,⟨Z928,Z4917,(R Z7662 u88 88),Z928⟩,⟨Z1606,(R Z5302 u127 127),Z1606,Z1606⟩,⟨(R u113 (R Z2521 u97 97) 113),(R Z5756 u100 100),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩⟩,⟨⟨(R u72 Z383 72),Z3671,Z7011,(R u72 Z383 72)⟩,⟨Z1119,Z4997,Z1119,Z1119⟩,⟨(R u35 Z1984 35),(R Z5413 u20 20),(R u35 Z1984 35),(R u35 Z1984 35)⟩,⟨Z2764,Z5954,Z2764,Z2764⟩⟩,⟨⟨Z539,Z3884,(R Z7232 u88 88),Z539⟩,⟨Z1332,(R Z5086 u20 20),Z1332,Z1332⟩,⟨(R Z2239 u99 99),(R Z5541 u127 127),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u113 Z2934 113),Z6191,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4354,(R (R Z7429 u80 80) u88 88),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1456,(R Z5197 u20 20),Z1456,Z1456⟩,⟨(R u45 Z2332 45),Z5661,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3207 u128 128),Z6440,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u64 Z3280 64),(R Z6488 u88 88),(R u1 Z12 1)⟩,⟨Z724,(R Z4466 u127 127),(R Z7477 u80 80),Z724⟩,⟨(R u93 Z1493 93),(R Z5234 u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2384 45),Z5694,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z194,Z3503,(R Z6788 u80 80),Z194⟩,⟨Z982,(R Z4941 u20 20),Z7803,Z982⟩,⟨(R u35 Z1770 35),(R Z5340 u20 20),(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨(R u49 (R u35 Z2578 35) 49),(R Z5784 u100 100),(R u49 (R u35 Z2578 35) 49),(R u49 (R u35 Z2578 35) 49)⟩⟩,⟨⟨Z465,Z3719,(R Z7083 u88 88),Z465⟩,⟨Z1164,(R Z5021 u103 103),Z1164,Z1164⟩,⟨(R u72 Z2072 72),Z5459,(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨Z2803,Z6018,Z2803,Z2803⟩⟩,⟨⟨Z563,(R Z4118 u127 127),(R Z7308 u88 88),Z563⟩,⟨Z1370,Z5123,Z1370,Z1370⟩,⟨(R u60 Z2259 60),(R Z5580 u127 127),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u60 Z3005 60),Z6270,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3352,Z6616,(R u1 Z38 1)⟩,⟨Z778,Z4602,Z7514,Z778⟩,⟨(R u93 Z1527 93),(R Z5260 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u64 Z2452 64),(R (R Z5716 u100 100) u127 127),(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨(R u72 Z275 72),Z3563,Z6864,(R u72 Z275 72)⟩,⟨(R Z1036 u88 88),Z4964,Z7830,(R Z1036 u88 88)⟩,⟨Z1837,(R Z5369 u20 20),Z1837,Z1837⟩,⟨(R Z2651 u20 20),(R Z5813 u127 127),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z496,Z3765,Z7159,Z496⟩,⟨Z1205,Z5042,Z1205,Z1205⟩,⟨(R Z2162 u34 34),Z5495,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R u64 Z2845 64),Z6078,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z580,Z4202,Z7370,Z580⟩,⟨Z1406,(R (R Z5149 u100 100) u103 103),Z1406,Z1406⟩,⟨(R u45 Z2300 45),(R Z5607 u127 127),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u60 Z3056 60),(R Z6330 u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3390,Z6664,(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4730 u127 127),Z7554,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1565 29),(R Z5284 u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2495 49),(R Z5737 u127 127),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z317,Z3595,(R Z6938 u80 80),Z317⟩,⟨Z1095,Z4982,Z1095,Z1095⟩,⟨Z1954,(R (R Z5395 u20 20) u103 103),Z1954,Z1954⟩,⟨(R u113 Z2719 113),Z5848,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z513,Z3866,(R Z7198 u80 80),Z513⟩,⟨Z1307,Z5067,Z1307,Z1307⟩,⟨(R u35 Z2194 35),(R Z5524 u103 103),(R u35 Z2194 35),(R u35 Z2194 35)⟩,⟨Z2869,Z6138,Z2869,Z2869⟩⟩,⟨⟨Z606,(R Z4290 u20 20),(R Z7404 u80 80),Z606⟩,⟨(R u60 Z1429 60),Z5179,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2319 109),Z5639,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u60 Z3072 60),(R Z6402 u88 88),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨Z141,Z3460,Z6757,Z141⟩,⟨Z934,Z4922,(R Z7668 u88 88),Z934⟩,⟨(R u64 Z1624 64),Z5308,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2526 49),(R (R Z5762 u100 100) u103 103),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z3677,Z7025,(R (R u72 Z401 72) u80 80)⟩,⟨Z1131,(R Z5002 u100 100),Z1131,Z1131⟩,⟨Z2030,Z5419,Z2030,Z2030⟩,⟨Z2773,(R Z5970 u80 80),Z2773,Z2773⟩⟩,⟨⟨Z544,Z4054,Z7246,Z544⟩,⟨Z1344,Z5090,Z1344,Z1344⟩,⟨Z2243,(R Z5549 u100 100),Z2243,Z2243⟩,⟨(R u60 Z2959 60),Z6214,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z671,Z4374,(R Z7437 u80 80),Z671⟩,⟨(R Z1464 u124 124),(R Z5206 u20 20),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2336 45),(R Z5666 u100 100),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3237,(R Z6452 u88 88),Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 Z3284 64),Z6514,(R u65 Z21 65)⟩,⟨Z745,Z4494,(R Z7489 u88 88),Z745⟩,⟨(R u93 Z1497 93),Z5242,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2394 45),Z5700,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3528,Z6803,(R u65 Z221 65)⟩,⟨Z986,(R Z4948 u20 20),Z7808,Z986⟩,⟨(R u35 (R Z1787 u33 33) 35),(R Z5347 u20 20),(R u35 (R Z1787 u33 33) 35),(R u35 (R Z1787 u33 33) 35)⟩,⟨(R u49 (R u35 Z2589 35) 49),(R Z5792 u103 103),(R u49 (R u35 Z2589 35) 49),(R u49 (R u35 Z2589 35) 49)⟩⟩,⟨⟨Z476,Z3729,Z7089,Z476⟩,⟨Z1172,Z5027,Z1172,Z1172⟩,⟨(R Z2107 u33 33),(R Z5466 u100 100),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨Z2820,Z6030,Z2820,Z2820⟩⟩,⟨⟨Z567,Z4134,Z7314,Z567⟩,⟨Z1380,Z5132,Z1380,Z1380⟩,⟨Z2264,Z5587,Z2264,Z2264⟩,⟨Z3018,Z6284,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3359,Z6630,(R u65 Z62 65)⟩,⟨Z784,Z4654,Z7539,Z784⟩,⟨(R u93 Z1531 93),(R Z5267 u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2457,Z5720,Z2457,Z2457⟩⟩,⟨⟨(R u72 Z284 72),Z3569,Z6871,(R u72 Z284 72)⟩,⟨(R Z1040 u88 88),Z4968,Z7838,(R Z1040 u88 88)⟩,⟨(R u45 Z1886 45),(R (R Z5375 u20 20) u100 100),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R Z2676 u124 124),(R (R Z5822 u103 103) u127 127),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z500,Z3794,Z7168,Z500⟩,⟨(R (R Z1224 u8 8) u20 20),Z5047,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R u98 Z2170 98),Z5501,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z2850,Z6088,Z2850,Z2850⟩⟩,⟨⟨Z584,(R Z4222 u103 103),Z7380,Z584⟩,⟨Z1410,(R Z5153 u100 100),Z1410,Z1410⟩,⟨(R u45 Z2304 45),(R Z5613 u100 100),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u60 Z3060 60),(R Z6344 u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3422,Z6680,(R u1 Z100 1)⟩,⟨(R Z904 u20 20),Z4908,(R Z7567 u88 88),(R Z904 u20 20)⟩,⟨(R u29 Z1569 29),(R (R Z5291 u103 103) u127 127),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2508 113),(R Z5742 u127 127),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z325 u8 8),Z3615,Z6951,(R Z325 u8 8)⟩,⟨Z1101,Z4987,Z1101,Z1101⟩,⟨(R u98 Z1961 98),(R Z5401 u20 20),(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨Z2749,(R Z5856 u127 127),Z2749,Z2749⟩⟩,⟨⟨Z525,Z3876,(R Z7203 u88 88),Z525⟩,⟨Z1316,(R Z5072 u127 127),Z1316,Z1316⟩,⟨Z2205,Z5530,Z2205,Z2205⟩,⟨(R Z2889 u88 88),Z6148,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R Z613 u80 80),Z4314,(R Z7409 u80 80),(R Z613 u80 80)⟩,⟨Z1441,Z5185,Z1441,Z1441⟩,⟨(R u109 Z2323 109),(R Z5646 u127 127),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6420,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3465,Z6761,(R (R Z164 u8 8) u20 20)⟩,⟨(R Z959 u20 20),Z4926,(R Z7674 u88 88),(R Z959 u20 20)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5316 u20 20),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2549 113),(R (R (R Z5767 u100 100) u103 103) u127 127),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z3684,(R Z7038 u80 80),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨(R Z1143 u88 88),Z5006,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2035,(R Z5433 u100 100),Z2035,Z2035⟩,⟨Z2778,(R Z5982 u88 88),Z2778,Z2778⟩⟩,⟨⟨Z548,Z4065,Z7284,Z548⟩,⟨Z1350,Z5095,Z1350,Z1350⟩,⟨Z2247,(R Z5560 u103 103),Z2247,Z2247⟩,⟨Z2978,Z6228,Z2978,Z2978⟩⟩,⟨⟨Z685,Z4414,(R Z7442 u80 80),Z685⟩,⟨(R u29 Z1479 29),Z5213,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u109 Z2356 109),(R (R Z5671 u100 100) u127 127),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u64 Z3268 64),(R Z6468 u88 88),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3320,Z6527,(R u65 Z26 65)⟩,⟨Z750,Z4530,Z7495,Z750⟩,⟨(R u29 Z1502 29),(R Z5248 u100 100),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2398 45),(R Z5707 u127 127),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z244,Z3538,(R Z6827 u88 88),Z244⟩,⟨Z1019,Z4954,Z7818,Z1019⟩,⟨(R u35 Z1823 35),(R Z5357 u20 20),(R u35 Z1823 35),(R u35 Z1823 35)⟩,⟨(R u113 Z2603 113),Z5800,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z482,Z3738,Z7100,Z482⟩,⟨Z1192,(R Z5032 u103 103),Z1192,Z1192⟩,⟨(R u109 Z2122 109),(R Z5471 u100 100),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2837 u103 103) u127 127),Z6046,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z571,(R Z4150 u100 100),(R Z7320 u88 88),Z571⟩,⟨Z1388,(R Z5137 u127 127),Z1388,Z1388⟩,⟨Z2281,Z5594,Z2281,Z2281⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z6302 u80 80) u88 88),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3370,Z6640,(R u65 Z66 65)⟩,⟨Z793,Z4686,Z7543,Z793⟩,⟨(R u93 Z1535 93),(R Z5271 u100 100),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2483 u80 80),(R Z5727 u103 103),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u72 Z288 72),Z3575,Z6876,(R u72 Z288 72)⟩,⟨(R u29 Z1056 29),Z4973,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1924,(R (R Z5380 u20 20) u100 100),Z1924,Z1924⟩,⟨(R (R Z2680 u100 100) u124 124),(R Z5830 u103 103),(R (R Z2680 u100 100) u124 124),(R (R Z2680 u100 100) u124 124)⟩⟩,⟨⟨Z504,Z3813,Z7185,Z504⟩,⟨(R u29 Z1255 29),(R Z5053 u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u98 Z2177 98),(R Z5508 u127 127),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R u64 Z2854 64),Z6106,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z590,(R Z4250 u127 127),Z7390,Z590⟩,⟨Z1414,Z5161,Z1414,Z1414⟩,⟨(R u45 Z2308 45),(R Z5624 u127 127),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u64 (R u60 Z3064 60) 64),Z6370,(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),Z3434,Z6684,(R u35 (R u1 Z104 1) 35)⟩,⟨Z921,Z4912,Z7625,Z921⟩,⟨(R u93 Z1590 93),Z5296,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2514 113),Z5748,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u72 Z332 72),Z3645,(R Z6971 u88 88),(R u72 Z332 72)⟩,⟨Z1111,(R Z4992 u100 100),Z1111,Z1111⟩,⟨(R u98 Z1969 98),(R (R Z5407 u20 20) u127 127),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2757,Z5864,Z2757,Z2757⟩⟩,⟨⟨Z533,Z3880,Z7210,Z533⟩,⟨Z1327,(R (R Z5078 u20 20) u100 100),Z1327,Z1327⟩,⟨Z2221,(R Z5534 u103 103),Z2221,Z2221⟩,⟨Z2893,Z6164,Z2893,Z2893⟩⟩,⟨⟨Z618,(R Z4330 u100 100),(R (R Z7423 u80 80) u88 88),Z618⟩,⟨Z1447,(R Z5192 u127 127),Z1447,Z1447⟩,⟨(R u109 Z2328 109),(R Z5653 u100 100),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 Z3169 64),Z6428,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3488,Z6774,(R u72 Z172 72)⟩,⟨Z968,Z4930,(R Z7679 u88 88),Z968⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R Z5322 u20 20),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2553 113),(R (R Z5773 u100 100) u127 127),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3706,Z7054,(R u65 Z434 65)⟩,⟨(R Z1147 u88 88),(R Z5011 u127 127),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2044,(R Z5442 u127 127),Z2044,Z2044⟩,⟨Z2783,Z5998,Z2783,Z2783⟩⟩,⟨⟨Z555,Z4078,(R Z7293 u80 80),Z555⟩,⟨Z1356,Z5100,Z1356,Z1356⟩,⟨Z2251,(R (R Z5565 u103 103) u127 127),Z2251,Z2251⟩,⟨Z2991,Z6244,Z2991,Z2991⟩⟩,⟨⟨Z694,(R Z4430 u100 100),(R Z7468 u80 80),Z694⟩,⟨(R u93 Z1485 93),(R Z5221 u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2360 109),(R Z5681 u103 103),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u64 Z3272 64),(R Z6478 u88 88),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u64 (R u60 Z3277 60) 64),(R Z6485 u88 88),(R u1 Z4 1)⟩,⟨(R Z720 u80 80),Z4450,(R Z7474 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1490 93),Z5230,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2365 109),Z5689,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z181,Z3498,(R Z6785 u80 80),Z181⟩,⟨Z979,(R Z4936 u127 127),Z7725,Z979⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u100 100),(R (R Z5332 u20 20) u103 103),(R (R u98 (R Z1761 u97 97) 98) u100 100),(R (R u98 (R Z1761 u97 97) 98) u100 100)⟩,⟨(R u113 (R u98 Z2558 98) 113),(R Z5779 u100 100),(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩⟩,⟨⟨Z455,Z3715,(R Z7078 u80 80),Z455⟩,⟨Z1155,(R Z5017 u100 100),Z1155,Z1155⟩,⟨(R Z2056 u8 8),(R Z5454 u100 100),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2795,Z6010,Z2795,Z2795⟩⟩,⟨⟨Z560,Z4102,(R Z7302 u80 80),Z560⟩,⟨Z1362,(R Z5114 u127 127),Z1362,Z1362⟩,⟨(R u60 Z2256 60),(R Z5576 u127 127),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R Z2996 u124 124),Z6252,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨Z35,Z3339,Z6608,Z35⟩,⟨(R Z773 u80 80),(R (R Z4558 u100 100) u103 103),(R Z7506 u88 88),(R Z773 u80 80)⟩,⟨(R u29 Z1508 29),(R Z5257 u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2435,(R Z5712 u100 100),Z2435,Z2435⟩⟩,⟨⟨(R Z269 u8 8),Z3546,Z6860,(R Z269 u8 8)⟩,⟨Z1030,Z4960,Z7824,Z1030⟩,⟨(R u35 Z1828 35),(R Z5364 u20 20),(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨(R Z2626 u99 99),Z5807,(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨Z489,Z3759,Z7146,Z489⟩,⟨(R Z1198 u88 88),Z5038,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2157 u34 34),(R Z5484 u103 103),(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R u64 Z2842 64),Z6072,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z577,(R Z4190 u20 20),(R Z7339 u88 88),Z577⟩,⟨Z1395,Z5143,Z1395,Z1395⟩,⟨(R (R Z2294 u100 100) u124 124),Z5603,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨(R u64 (R u60 Z3053 60) 64),(R Z6324 u80 80),(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3378,Z6658,(R u98 (R u65 Z71 65) 98)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4706 u127 127),Z7549,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1556 29),Z5280,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2490 49),Z5733,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z314,Z3591,(R Z6932 u80 80),Z314⟩,⟨(R u93 Z1082 93),Z4979,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1948,(R (R Z5389 u20 20) u127 127),Z1948,Z1948⟩,⟨(R u113 Z2708 113),Z5839,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z510,Z3830,(R Z7195 u80 80),Z510⟩,⟨(R u93 Z1293 93),(R Z5063 u100 100),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2185,(R Z5520 u127 127),Z2185,Z2185⟩,⟨Z2859,Z6120,Z2859,Z2859⟩⟩,⟨⟨Z600,(R Z4270 u20 20),(R (R Z7399 u80 80) u88 88),Z600⟩,⟨(R u60 Z1423 60),Z5173,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2316 109),Z5633,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u64 (R u60 Z3069 60) 64),Z6382,(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3455,Z6748,(R u65 Z126 65)⟩,⟨Z930,Z4919,(R Z7663 u88 88),Z930⟩,⟨Z1620,Z5303,Z1620,Z1620⟩,⟨Z2522,(R Z5757 u100 100),Z2522,Z2522⟩⟩,⟨⟨(R u72 Z386 72),Z3672,Z7012,(R u72 Z386 72)⟩,⟨Z1120,Z4998,Z1120,Z1120⟩,⟨Z1987,(R (R Z5414 u20 20) u127 127),Z1987,Z1987⟩,⟨Z2768,Z5958,Z2768,Z2768⟩⟩,⟨⟨Z541,Z3885,(R Z7233 u88 88),Z541⟩,⟨Z1333,(R (R Z5087 u20 20) u127 127),Z1333,Z1333⟩,⟨(R Z2240 u99 99),(R Z5545 u100 100),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z2946,Z6202,Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4362,(R (R Z7430 u80 80) u88 88),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1461 u124 124),(R (R Z5198 u20 20) u100 100),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2333 45),(R Z5662 u127 127),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3208 u128 128),Z6444,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),(R u64 (R u60 Z3281 60) 64),Z6504,(R (R u1 Z18 1) u33 33)⟩,⟨Z729,Z4470,(R Z7481 u80 80),Z729⟩,⟨(R u93 Z1494 93),(R Z5237 u100 100),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2385 45),Z5696,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3505,(R Z6790 u80 80),(R u1 Z195 1)⟩,⟨Z983,(R (R Z4942 u20 20) u100 100),Z7804,Z983⟩,⟨(R u35 Z1771 35),(R Z5341 u20 20),(R u35 Z1771 35),(R u35 Z1771 35)⟩,⟨(R u49 Z2579 49),(R (R Z5785 u100 100) u127 127),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z471,Z3722,Z7084,Z471⟩,⟨Z1165,Z5023,Z1165,Z1165⟩,⟨(R u72 Z2076 72),Z5460,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨Z2807,Z6020,Z2807,Z2807⟩⟩,⟨⟨Z564,Z4122,Z7309,Z564⟩,⟨Z1374,Z5125,Z1374,Z1374⟩,⟨Z2260,Z5582,Z2260,Z2260⟩,⟨(R u60 Z3006 60),Z6272,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3353,Z6618,(R u1 Z40 1)⟩,⟨Z780,(R Z4618 u127 127),Z7515,Z780⟩,⟨(R u93 Z1528 93),Z5262,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2453,(R Z5717 u103 103),Z2453,Z2453⟩⟩,⟨⟨(R u72 Z276 72),Z3564,Z6867,(R u72 Z276 72)⟩,⟨(R Z1037 u88 88),(R Z4965 u127 127),Z7833,(R Z1037 u88 88)⟩,⟨Z1871,(R Z5371 u20 20),Z1871,Z1871⟩,⟨Z2661,(R Z5816 u127 127),Z2661,Z2661⟩⟩,⟨⟨Z497,Z3767,Z7161,Z497⟩,⟨Z1210,Z5043,Z1210,Z1210⟩,⟨(R u98 Z2164 98),Z5497,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z2846,Z6080,Z2846,Z2846⟩⟩,⟨⟨Z581,Z4206,Z7371,Z581⟩,⟨Z1407,(R Z5150 u100 100),Z1407,Z1407⟩,⟨(R u45 Z2301 45),(R Z5608 u100 100),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u64 (R u60 Z3057 60) 64),(R Z6341 u80 80),(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3405,Z6668,(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4904,Z7558,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1566 29),(R Z5287 u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 (R Z2505 u33 33) 49),Z5738,(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩⟩,⟨⟨Z320,Z3596,(R Z6941 u80 80),Z320⟩,⟨Z1096,(R Z4983 u103 103),Z1096,Z1096⟩,⟨(R u98 Z1956 98),(R (R (R Z5396 u20 20) u103 103) u127 127),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2731,(R Z5849 u127 127),Z2731,Z2731⟩⟩,⟨⟨Z518,Z3868,(R Z7199 u80 80),Z518⟩,⟨Z1309,Z5068,Z1309,Z1309⟩,⟨(R u35 Z2197 35),Z5526,(R u35 Z2197 35),(R u35 Z2197 35)⟩,⟨Z2872,Z6140,Z2872,Z2872⟩⟩,⟨⟨Z607,(R Z4294 u20 20),(R Z7405 u80 80),Z607⟩,⟨(R u60 Z1432 60),Z5181,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2320 109),(R Z5642 u127 127),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6404 u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨Z156,Z3462,Z6758,Z156⟩,⟨Z936,Z4923,(R Z7669 u88 88),Z936⟩,⟨(R u64 Z1625 64),(R Z5309 u127 127),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u49 Z2527 49),(R (R Z5763 u100 100) u103 103),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z3679,Z7028,(R (R u72 Z402 72) u88 88)⟩,⟨Z1138,Z5003,Z1138,Z1138⟩,⟨Z2031,Z5420,Z2031,Z2031⟩,⟨Z2774,Z5974,Z2774,Z2774⟩⟩,⟨⟨Z545,(R Z4057 u20 20),Z7270,Z545⟩,⟨Z1347,Z5091,Z1347,Z1347⟩,⟨Z2244,(R (R Z5550 u100 100) u127 127),Z2244,Z2244⟩,⟨(R u60 Z2961 60),Z6220,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z682,Z4378,(R Z7439 u80 80),Z682⟩,⟨(R Z1465 u124 124),(R (R Z5207 u20 20) u127 127),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2337 45),(R Z5667 u100 100),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u64 (R u60 Z3265 60) 64),(R Z6462 u88 88),(R u64 (R u60 Z3265 60) 64),(R u64 (R u60 Z3265 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3317,Z6516,(R u65 Z22 65)⟩,⟨Z746,Z4506,Z7490,Z746⟩,⟨(R u93 Z1499 93),Z5243,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2395 45),(R Z5701 u127 127),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3531,(R Z6822 u88 88),(R u65 Z226 65)⟩,⟨Z988,(R Z4950 u20 20),Z7810,Z988⟩,⟨(R u35 (R Z1788 u33 33) 35),(R Z5350 u20 20),(R u35 (R Z1788 u33 33) 35),(R u35 (R Z1788 u33 33) 35)⟩,⟨(R u49 Z2590 49),(R (R Z5795 u103 103) u127 127),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z478,Z3733,Z7091,Z478⟩,⟨Z1174,(R Z5028 u127 127),Z1174,Z1174⟩,⟨(R u109 Z2110 109),(R Z5467 u100 100),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z2834 u103 103) u127 127),Z6034,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z568,Z4138,Z7315,Z568⟩,⟨Z1381,Z5133,Z1381,Z1381⟩,⟨Z2269,(R Z5588 u100 100),Z2269,Z2269⟩,⟨Z3041,Z6288,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3363,Z6632,(R u65 Z63 65)⟩,⟨Z787,Z4666,Z7540,Z787⟩,⟨(R u93 Z1532 93),(R Z5268 u100 100),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2466,Z5721,Z2466,Z2466⟩⟩,⟨⟨(R u72 Z285 72),Z3570,Z6872,(R u72 Z285 72)⟩,⟨(R Z1041 u88 88),(R Z4969 u100 100),Z7840,(R Z1041 u88 88)⟩,⟨(R u109 Z1905 109),(R (R Z5376 u20 20) u100 100),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2677 u100 100),(R Z5824 u103 103),(R Z2677 u100 100),(R Z2677 u100 100)⟩⟩,⟨⟨Z501,Z3799,(R Z7173 u80 80),Z501⟩,⟨(R (R Z1226 u8 8) u20 20),Z5049,(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R u98 Z2171 98),(R Z5502 u127 127),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u64 Z2851 64),Z6090,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z585,Z4234,Z7381,Z585⟩,⟨Z1411,(R Z5155 u100 100),Z1411,Z1411⟩,⟨(R u45 Z2305 45),(R Z5615 u100 100),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u60 Z3061 60),(R Z6354 u88 88),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3427,Z6681,(R u35 (R u1 Z101 1) 35)⟩,⟨(R Z906 u20 20),Z4909,(R Z7571 u88 88),(R Z906 u20 20)⟩,⟨(R u93 Z1580 93),Z5292,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2510 113),Z5743,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u72 Z328 72),Z3620,Z6952,(R u72 Z328 72)⟩,⟨Z1106,Z4989,Z1106,Z1106⟩,⟨(R u98 Z1962 98),(R Z5403 u20 20),(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨Z2750,Z5858,Z2750,Z2750⟩⟩,⟨⟨Z528,Z3877,Z7207,Z528⟩,⟨Z1321,(R Z5073 u20 20),Z1321,Z1321⟩,⟨(R u35 Z2209 35),(R Z5531 u127 127),(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨(R (R Z2890 u88 88) u128 128),Z6150,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R Z614 u80 80),Z4318,(R (R Z7411 u80 80) u88 88),(R Z614 u80 80)⟩,⟨Z1442,(R Z5186 u127 127),Z1442,Z1442⟩,⟨(R u109 Z2324 109),Z5648,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6422,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3467,(R Z6764 u80 80),(R Z165 u20 20)⟩,⟨(R Z960 u20 20),(R Z4927 u100 100),(R Z7675 u88 88),(R Z960 u20 20)⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R Z5317 u20 20) u100 100),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2550 113),(R Z5769 u100 100),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z406,Z3688,Z7039,Z406⟩,⟨(R Z1144 u88 88),Z5007,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2036,Z5434,Z2036,Z2036⟩,⟨Z2780,(R Z5984 u88 88),Z2780,Z2780⟩⟩,⟨⟨Z550,Z4066,Z7285,Z550⟩,⟨Z1353,Z5096,Z1353,Z1353⟩,⟨(R u60 Z2248 60),(R Z5561 u103 103),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z2979,(R Z6235 u80 80),Z2979,Z2979⟩⟩,⟨⟨Z686,(R Z4418 u127 127),(R Z7461 u80 80),Z686⟩,⟨(R u29 Z1481 29),Z5217,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u109 Z2357 109),Z5675,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u64 (R u60 Z3269 60) 64),(R Z6470 u88 88),(R u64 (R u60 Z3269 60) 64),(R u64 (R u60 Z3269 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3327,Z6528,(R u65 Z28 65)⟩,⟨Z767,Z4534,Z7498,Z767⟩,⟨(R u29 Z1503 29),Z5252,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2409 109),(R Z5708 u100 100),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z247,Z3540,Z6832,Z247⟩,⟨Z1023,Z4955,Z7819,Z1023⟩,⟨(R u35 Z1824 35),(R Z5358 u20 20),(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨(R u113 Z2605 113),(R Z5801 u127 127),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z483,Z3739,(R Z7111 u88 88),Z483⟩,⟨Z1193,(R Z5034 u103 103),Z1193,Z1193⟩,⟨(R Z2133 u97 97),(R (R Z5472 u100 100) u127 127),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R (R Z2838 u103 103) u127 127),Z6050,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z572,Z4170,Z7321,Z572⟩,⟨Z1390,(R Z5138 u100 100),Z1390,Z1390⟩,⟨(R (R Z2289 u100 100) u124 124),(R Z5597 u127 127),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z6307 u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3372,Z6645,(R u65 Z67 65)⟩,⟨Z796,(R Z4690 u127 127),Z7544,Z796⟩,⟨(R u93 Z1536 93),(R Z5272 u100 100),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R (R Z2484 u80 80) u128 128),(R Z5728 u103 103),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨(R u72 Z289 72),Z3578,Z6879,(R u72 Z289 72)⟩,⟨(R u29 Z1057 29),Z4974,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1940,(R (R (R Z5381 u20 20) u100 100) u127 127),Z1940,Z1940⟩,⟨Z2681,(R (R Z5831 u103 103) u127 127),Z2681,Z2681⟩⟩,⟨⟨Z506,Z3818,(R Z7188 u80 80),Z506⟩,⟨(R u29 Z1266 29),(R Z5056 u127 127),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2178,Z5510,Z2178,Z2178⟩,⟨(R u64 Z2855 64),Z6108,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z591,(R Z4254 u20 20),Z7392,Z591⟩,⟨Z1416,Z5163,Z1416,Z1416⟩,⟨(R u45 Z2312 45),(R Z5627 u103 103),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 (R u60 Z3065 60) 64),Z6371,(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3437,Z6692,(R u65 Z115 65)⟩,⟨Z922,(R Z4913 u103 103),(R Z7638 u88 88),Z922⟩,⟨(R u93 Z1591 93),(R Z5297 u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2515 113),(R Z5749 u127 127),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u72 Z334 72),Z3647,(R Z6974 u88 88),(R u72 Z334 72)⟩,⟨Z1114,Z4993,Z1114,Z1114⟩,⟨Z1974,(R Z5408 u20 20),Z1974,Z1974⟩,⟨Z2758,(R Z5865 u127 127),Z2758,Z2758⟩⟩,⟨⟨Z534,Z3881,Z7212,Z534⟩,⟨Z1328,(R Z5082 u20 20),Z1328,Z1328⟩,⟨Z2225,Z5537,Z2225,Z2225⟩,⟨(R u113 Z2921 113),Z6178,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4338 u103 103),(R (R Z7426 u80 80) u88 88),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1450,(R Z5193 u20 20),Z1450,Z1450⟩,⟨Z2329,Z5657,Z2329,Z2329⟩,⟨Z3183,Z6430,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3489,Z6776,(R u72 Z173 72)⟩,⟨Z969,Z4931,(R Z7680 u88 88),Z969⟩,⟨(R u98 Z1755 98),(R Z5323 u20 20),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u113 (R u98 Z2554 98) 113),(R Z5774 u100 100),(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3707,Z7066,(R u65 Z440 65)⟩,⟨Z1148,(R (R Z5013 u100 100) u103 103),Z1148,Z1148⟩,⟨(R Z2052 u8 8),Z5443,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2784,Z6002,Z2784,Z2784⟩⟩,⟨⟨Z556,(R Z4082 u100 100),(R Z7294 u80 80),Z556⟩,⟨Z1357,(R Z5101 u127 127),Z1357,Z1357⟩,⟨(R u60 Z2252 60),Z5567,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z2992,(R Z6246 u88 88),Z2992,Z2992⟩⟩,⟨⟨Z695,Z4434,(R Z7469 u80 80),Z695⟩,⟨(R u93 Z1486 93),Z5222,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2361 109),(R Z5682 u103 103),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u64 Z3273 64),(R Z6479 u88 88),(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u64 Z3278 64),(R Z6486 u88 88),(R u1 Z5 1)⟩,⟨(R Z721 u80 80),Z4454,(R Z7475 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1491 93),Z5231,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2382,(R Z5692 u127 127),Z2382,Z2382⟩⟩,⟨⟨(R u72 Z184 72),Z3500,(R Z6786 u80 80),(R u72 Z184 72)⟩,⟨Z980,(R Z4938 u20 20),Z7797,Z980⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u100 100),(R Z5334 u20 20),(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R u98 (R Z1762 u97 97) 98) u100 100)⟩,⟨Z2575,(R Z5781 u100 100),Z2575,Z2575⟩⟩,⟨⟨Z459,Z3716,(R Z7080 u80 80),Z459⟩,⟨Z1158,(R Z5019 u100 100),Z1158,Z1158⟩,⟨Z2070,Z5455,Z2070,Z2070⟩,⟨Z2796,Z6014,Z2796,Z2796⟩⟩,⟨⟨Z561,Z4106,(R Z7305 u80 80),Z561⟩,⟨Z1368,(R Z5117 u100 100),Z1368,Z1368⟩,⟨Z2257,Z5577,Z2257,Z2257⟩,⟨(R Z2998 u124 124),Z6262,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3341,Z6610,(R u1 Z36 1)⟩,⟨(R Z774 u80 80),(R Z4570 u100 100),(R Z7507 u88 88),(R Z774 u80 80)⟩,⟨(R u29 Z1509 29),(R Z5258 u100 100),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u64 Z2447 64),(R Z5713 u100 100),(R u64 Z2447 64),(R u64 Z2447 64)⟩⟩,⟨⟨(R Z270 u8 8),Z3547,Z6861,(R Z270 u8 8)⟩,⟨Z1031,Z4961,Z7825,Z1031⟩,⟨Z1835,(R Z5366 u20 20),Z1835,Z1835⟩,⟨Z2628,(R Z5810 u127 127),Z2628,Z2628⟩⟩,⟨⟨Z491,Z3761,Z7152,Z491⟩,⟨(R Z1199 u88 88),Z5040,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2159,Z5489,Z2159,Z2159⟩,⟨Z2843,Z6074,Z2843,Z2843⟩⟩,⟨⟨Z578,Z4194,(R Z7341 u88 88),Z578⟩,⟨Z1396,Z5144,Z1396,Z1396⟩,⟨(R u45 Z2298 45),Z5604,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u60 Z3054 60),(R Z6326 u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨Z88,Z3382,Z6660,Z88⟩,⟨(R u49 (R u1 Z846 1) 49),Z4714,Z7550,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1557 29),Z5281,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2491 49),Z5734,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z315,Z3593,(R (R Z6934 u80 80) u88 88),Z315⟩,⟨(R u93 Z1083 93),Z4980,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1950 u34 34),(R (R Z5392 u20 20) u103 103),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u113 Z2713 113),Z5845,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z511,Z3854,(R Z7196 u80 80),Z511⟩,⟨(R u93 Z1299 93),Z5064,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2189,Z5521,Z2189,Z2189⟩,⟨(R u64 Z2860 64),(R Z6122 u88 88),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z601,(R Z4278 u20 20),(R Z7400 u80 80),Z601⟩,⟨Z1425,Z5174,Z1425,Z1425⟩,⟨(R u109 Z2317 109),(R Z5637 u127 127),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u64 (R u60 Z3070 60) 64),Z6386,(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3456,(R Z6749 u80 80),(R u65 Z128 65)⟩,⟨Z932,(R Z4920 u127 127),(R Z7664 u88 88),Z932⟩,⟨(R u64 Z1621 64),Z5305,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u49 Z2523 49),(R Z5759 u100 100),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u72 Z392 72),Z3674,Z7013,(R u72 Z392 72)⟩,⟨Z1127,Z5000,Z1127,Z1127⟩,⟨(R u35 Z1996 35),(R (R Z5417 u20 20) u127 127),(R u35 Z1996 35),(R u35 Z1996 35)⟩,⟨Z2769,Z5962,Z2769,Z2769⟩⟩,⟨⟨Z542,Z3886,(R Z7235 u88 88),Z542⟩,⟨Z1335,Z5088,Z1335,Z1335⟩,⟨(R Z2241 u99 99),(R Z5546 u100 100),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u60 Z2950 60),Z6210,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4366 u127 127),(R (R Z7431 u80 80) u88 88),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1462 u124 124),(R Z5203 u20 20),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2334 45),(R Z5663 u100 100),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3209,(R Z6450 u88 88),Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u64 (R u60 Z3282 60) 64),Z6508,(R u65 Z19 65)⟩,⟨Z741,(R Z4482 u103 103),(R Z7484 u80 80),Z741⟩,⟨(R u93 Z1495 93),(R Z5239 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2386 45),(R Z5697 u127 127),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u1 Z201 1),Z3506,(R Z6791 u80 80),(R u1 Z201 1)⟩,⟨Z984,(R (R Z4944 u20 20) u103 103),Z7805,Z984⟩,⟨(R u35 Z1772 35),(R (R Z5342 u20 20) u100 100),(R u35 Z1772 35),(R u35 Z1772 35)⟩,⟨(R u49 (R u35 Z2587 35) 49),(R (R Z5788 u100 100) u127 127),(R u49 (R u35 Z2587 35) 49),(R u49 (R u35 Z2587 35) 49)⟩⟩,⟨⟨Z472,Z3724,Z7087,Z472⟩,⟨Z1167,Z5024,Z1167,Z1167⟩,⟨Z2083,(R Z5463 u127 127),Z2083,Z2083⟩,⟨Z2810,Z6022,Z2810,Z2810⟩⟩,⟨⟨Z565,(R Z4126 u20 20),Z7312,Z565⟩,⟨Z1375,(R Z5126 u127 127),Z1375,Z1375⟩,⟨(R u60 Z2261 60),(R Z5583 u127 127),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u60 Z3009 60),Z6274,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3355,Z6620,(R u1 Z41 1)⟩,⟨Z781,(R Z4634 u103 103),Z7516,Z781⟩,⟨(R u93 Z1529 93),Z5263,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u64 Z2454 64),Z5718,(R u64 Z2454 64),(R u64 Z2454 64)⟩⟩,⟨⟨(R u72 Z277 72),Z3566,Z6869,(R u72 Z277 72)⟩,⟨(R Z1038 u88 88),Z4966,Z7835,(R Z1038 u88 88)⟩,⟨(R u45 Z1873 45),(R (R Z5372 u20 20) u127 127),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2667,(R Z5818 u103 103),Z2667,Z2667⟩⟩,⟨⟨Z498,Z3774,Z7163,Z498⟩,⟨Z1216,Z5045,Z1216,Z1216⟩,⟨Z2165,(R Z5498 u127 127),Z2165,Z2165⟩,⟨Z2847,Z6082,Z2847,Z2847⟩⟩,⟨⟨Z582,Z4210,Z7375,Z582⟩,⟨Z1408,(R Z5151 u100 100),Z1408,Z1408⟩,⟨(R u45 Z2302 45),(R Z5610 u100 100),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u64 (R u60 Z3058 60) 64),(R Z6342 u80 80),(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z3413,Z6676,(R u35 (R u1 Z92 1) 35)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4906,Z7559,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1567 29),(R Z5288 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2506 113),Z5739,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3613,(R Z6944 u80 80),(R Z321 u8 8)⟩,⟨Z1098,Z4985,Z1098,Z1098⟩,⟨(R u98 Z1957 98),(R Z5398 u20 20),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2734,(R Z5852 u127 127),Z2734,Z2734⟩⟩,⟨⟨Z519,Z3873,(R Z7200 u80 80),Z519⟩,⟨Z1310,Z5069,Z1310,Z1310⟩,⟨(R u35 Z2198 35),Z5527,(R u35 Z2198 35),(R u35 Z2198 35)⟩,⟨Z2878,Z6142,Z2878,Z2878⟩⟩,⟨⟨Z611,(R Z4306 u20 20),(R Z7406 u80 80),Z611⟩,⟨(R Z1434 u20 20),(R Z5182 u127 127),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u109 Z2321 109),Z5643,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6408,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3463,Z6759,(R (R Z162 u8 8) u20 20)⟩,⟨Z953,Z4924,(R Z7671 u88 88),Z953⟩,⟨(R u64 Z1626 64),(R Z5312 u127 127),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u49 Z2529 49),(R (R Z5764 u100 100) u103 103),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z3680,Z7029,(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1140,(R Z5004 u103 103),Z1140,Z1140⟩,⟨Z2032,Z5426,Z2032,Z2032⟩,⟨Z2775,Z5978,Z2775,Z2775⟩⟩,⟨⟨Z546,(R Z4058 u20 20),Z7280,Z546⟩,⟨Z1348,Z5093,Z1348,Z1348⟩,⟨(R u60 Z2245 60),Z5554,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z2962 60),Z6222,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z683,(R Z4390 u103 103),(R Z7440 u80 80),Z683⟩,⟨(R u29 Z1473 29),Z5208,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2338 45),(R Z5668 u100 100),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u64 Z3266 64),(R Z6464 u88 88),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3318,Z6520,(R u65 Z24 65)⟩,⟨Z747,(R Z4510 u127 127),Z7493,Z747⟩,⟨Z1500,Z5245,Z1500,Z1500⟩,⟨(R u45 Z2396 45),Z5703,(R u45 Z2396 45),(R u45 Z2396 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3533,(R Z6823 u88 88),(R u65 Z227 65)⟩,⟨Z1017,(R (R Z4951 u20 20) u127 127),Z7813,Z1017⟩,⟨(R u35 (R Z1789 u33 33) 35),(R (R Z5351 u20 20) u127 127),(R u35 (R Z1789 u33 33) 35),(R u35 (R Z1789 u33 33) 35)⟩,⟨(R u49 (R u35 Z2591 35) 49),Z5797,(R u49 (R u35 Z2591 35) 49),(R u49 (R u35 Z2591 35) 49)⟩⟩,⟨⟨Z480,Z3735,Z7092,Z480⟩,⟨Z1186,(R Z5030 u103 103),Z1186,Z1186⟩,⟨(R u109 Z2116 109),(R Z5468 u100 100),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2835 u127 127),Z6036,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z569,Z4142,Z7317,Z569⟩,⟨Z1382,Z5134,Z1382,Z1382⟩,⟨Z2272,(R Z5590 u103 103),Z2272,Z2272⟩,⟨Z3045,(R Z6294 u80 80),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3366,Z6634,(R u65 Z64 65)⟩,⟨Z789,(R Z4670 u127 127),Z7541,Z789⟩,⟨(R u93 Z1533 93),(R (R Z5269 u100 100) u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2472,(R Z5724 u127 127),Z2472,Z2472⟩⟩,⟨⟨(R u72 Z286 72),Z3572,Z6874,(R u72 Z286 72)⟩,⟨Z1042,Z4970,Z7844,Z1042⟩,⟨(R u109 Z1906 109),(R (R Z5377 u20 20) u100 100),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2678 u100 100) u124 124),(R Z5826 u103 103),(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨Z502,Z3800,Z7181,Z502⟩,⟨(R (R Z1227 u8 8) u20 20),(R Z5050 u127 127),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R u98 Z2173 98),Z5504,(R u98 Z2173 98),(R u98 Z2173 98)⟩,⟨Z2852,Z6092,Z2852,Z2852⟩⟩,⟨⟨Z588,Z4238,Z7384,Z588⟩,⟨Z1412,(R (R Z5156 u100 100) u127 127),Z1412,Z1412⟩,⟨(R u45 Z2306 45),(R (R Z5616 u100 100) u127 127),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u60 Z3062 60),Z6358,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3432,Z6682,(R u1 Z102 1)⟩,⟨(R Z907 u20 20),Z4910,(R Z7576 u88 88),(R Z907 u20 20)⟩,⟨(R u93 Z1581 93),Z5293,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2511 113),Z5745,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u72 Z329 72),Z3642,Z6954,(R u72 Z329 72)⟩,⟨Z1107,(R Z4990 u127 127),Z1107,Z1107⟩,⟨(R u98 Z1963 98),(R Z5404 u20 20),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2754,(R Z5859 u127 127),Z2754,Z2754⟩⟩,⟨⟨Z531,Z3878,Z7208,Z531⟩,⟨Z1322,(R Z5076 u20 20),Z1322,Z1322⟩,⟨Z2212,(R Z5532 u100 100),Z2212,Z2212⟩,⟨(R (R Z2891 u88 88) u128 128),Z6154,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R Z616 u80 80),Z4322,(R Z7419 u80 80),(R Z616 u80 80)⟩,⟨Z1444,Z5188,Z1444,Z1444⟩,⟨(R u109 Z2325 109),(R Z5649 u127 127),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6424,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z3469,Z6772,(R (R Z166 u8 8) u20 20)⟩,⟨Z962,Z4928,(R Z7676 u88 88),Z962⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R Z5318 u20 20),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u113 (R u98 Z2551 98) 113),(R Z5770 u100 100),(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3689,Z7050,(R u1 Z408 1)⟩,⟨(R Z1145 u88 88),Z5008,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2038,(R Z5435 u103 103),Z2038,Z2038⟩,⟨Z2781,Z5986,Z2781,Z2781⟩⟩,⟨⟨Z551,Z4070,Z7288,Z551⟩,⟨Z1354,Z5097,Z1354,Z1354⟩,⟨Z2249,(R Z5562 u103 103),Z2249,Z2249⟩,⟨Z2989,Z6238,Z2989,Z2989⟩⟩,⟨⟨Z692,Z4422,(R Z7462 u80 80),Z692⟩,⟨(R u29 Z1483 29),Z5218,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2358 109),Z5676,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u64 (R u60 Z3270 60) 64),(R Z6472 u88 88),(R u64 (R u60 Z3270 60) 64),(R u64 (R u60 Z3270 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3333,Z6602,(R u65 Z29 65)⟩,⟨Z768,Z4538,(R Z7501 u88 88),Z768⟩,⟨(R u29 Z1505 29),Z5253,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2412 109),(R (R Z5709 u100 100) u103 103),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z256,Z3542,Z6856,Z256⟩,⟨Z1024,(R Z4956 u100 100),Z7820,Z1024⟩,⟨(R u35 Z1825 35),(R Z5359 u20 20),(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨(R u113 Z2612 113),Z5803,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z485,Z3741,(R Z7114 u88 88),Z485⟩,⟨(R Z1195 u88 88),(R (R Z5035 u103 103) u127 127),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2136,Z5475,Z2136,Z2136⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6054 u88 88),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z573,Z4174,Z7330,Z573⟩,⟨Z1391,Z5139,Z1391,Z1391⟩,⟨(R Z2291 u124 124),(R Z5598 u100 100),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R Z3049 u124 124),(R Z6308 u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3373,Z6648,(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z798 u8 8),Z4694,Z7546,(R Z798 u8 8)⟩,⟨Z1553,(R Z5273 u100 100),Z1553,Z1553⟩,⟨(R (R Z2485 u80 80) u128 128),(R Z5730 u103 103),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z291,Z3585,(R Z6902 u80 80),Z291⟩,⟨(R u93 Z1070 93),Z4975,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1945 u34 34),(R Z5385 u20 20),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R u49 Z2682 49),(R Z5833 u103 103),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z507,Z3821,(R Z7189 u80 80),Z507⟩,⟨(R u93 Z1281 93),Z5058,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u98 Z2179 98),Z5516,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z2856,(R Z6110 u80 80),Z2856,Z2856⟩⟩,⟨⟨Z593,(R Z4258 u20 20),Z7393,Z593⟩,⟨(R u60 Z1417 60),(R Z5164 u127 127),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2313 109),(R Z5628 u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u60 Z3066 60),Z6372,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3451,Z6693,(R u65 Z116 65)⟩,⟨Z923,Z4915,(R Z7641 u88 88),Z923⟩,⟨(R u93 Z1593 93),Z5299,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2517 113),(R Z5752 u127 127),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3649,(R Z6979 u88 88),(R Z352 u103 103)⟩,⟨Z1116,(R Z4994 u103 103),Z1116,Z1116⟩,⟨(R u35 Z1978 35),(R Z5410 u20 20),(R u35 Z1978 35),(R u35 Z1978 35)⟩,⟨Z2760,(R Z5868 u127 127),Z2760,Z2760⟩⟩,⟨⟨Z536,Z3882,Z7224,Z536⟩,⟨Z1329,(R Z5083 u20 20),Z1329,Z1329⟩,⟨(R Z2236 u99 99),Z5538,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u113 Z2927 113),Z6184,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4346,(R (R Z7427 u80 80) u88 88),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1451,(R Z5194 u20 20),Z1451,Z1451⟩,⟨(R u45 Z2330 45),Z5658,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3205 u128 128),Z6434,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨Z175,Z3491,Z6777,Z175⟩,⟨Z970,Z4932,(R Z7683 u88 88),Z970⟩,⟨(R u98 Z1756 98),(R Z5325 u20 20),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u113 Z2555 113),(R Z5775 u100 100),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3708,(R Z7068 u80 80),(R u65 Z441 65)⟩,⟨Z1149,(R Z5014 u100 100),Z1149,Z1149⟩,⟨(R Z2053 u8 8),Z5449,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2785,Z6004,Z2785,Z2785⟩⟩,⟨⟨Z557,(R Z4090 u103 103),(R (R Z7295 u80 80) u88 88),Z557⟩,⟨Z1358,(R Z5105 u100 100),Z1358,Z1358⟩,⟨Z2253,Z5568,Z2253,Z2253⟩,⟨(R Z2993 u124 124),(R Z6247 u88 88),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z696,(R Z4438 u103 103),(R Z7470 u80 80),Z696⟩,⟨(R u93 Z1487 93),Z5223,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2362 109),(R Z5683 u103 103),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u64 Z3274 64),(R Z6480 u88 88),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u64 Z3279 64),(R Z6487 u88 88),(R u1 Z6 1)⟩,⟨Z722,Z4462,(R Z7476 u80 80),Z722⟩,⟨(R u93 Z1492 93),Z5233,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2383 45),Z5693,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z191 u100 100),Z3501,(R Z6787 u80 80),(R Z191 u100 100)⟩,⟨Z981,(R Z4940 u20 20),Z7801,Z981⟩,⟨(R u98 (R Z1763 u97 97) 98),(R Z5335 u20 20),(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u49 Z2576 49),(R (R Z5782 u100 100) u127 127),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z460,Z3718,Z7082,Z460⟩,⟨Z1160,(R (R Z5020 u100 100) u127 127),Z1160,Z1160⟩,⟨(R u72 Z2071 72),Z5458,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2797,Z6016,Z2797,Z2797⟩⟩,⟨⟨Z562,Z4114,Z7307,Z562⟩,⟨Z1369,Z5122,Z1369,Z1369⟩,⟨(R u60 Z2258 60),Z5579,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z2999,Z6264,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3351,Z6612,(R u1 Z37 1)⟩,⟨Z776,(R (R Z4586 u100 100) u127 127),(R Z7509 u88 88),Z776⟩,⟨(R u29 Z1510 29),Z5259,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2450,(R Z5715 u100 100),Z2450,Z2450⟩⟩,⟨⟨(R Z273 u8 8),Z3550,Z6863,(R Z273 u8 8)⟩,⟨Z1035,Z4962,Z7828,Z1035⟩,⟨Z1836,(R Z5368 u20 20),Z1836,Z1836⟩,⟨(R u60 Z2645 60),Z5812,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z492,Z3763,Z7154,Z492⟩,⟨Z1203,(R Z5041 u127 127),Z1203,Z1203⟩,⟨(R Z2160 u34 34),(R Z5493 u127 127),(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨Z2844,Z6076,Z2844,Z2844⟩⟩,⟨⟨Z579,Z4198,Z7351,Z579⟩,⟨Z1400,(R Z5147 u127 127),Z1400,Z1400⟩,⟨(R u45 Z2299 45),Z5606,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u60 Z3055 60),(R Z6328 u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3385,Z6662,(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4718 u127 127),Z7552,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1564 29),Z5283,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2494 49),Z5736,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z316,Z3594,(R Z6935 u80 80),Z316⟩,⟨Z1091,(R Z4981 u100 100),Z1091,Z1091⟩,⟨(R u98 Z1951 98),(R (R Z5393 u20 20) u103 103),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u113 Z2714 113),(R Z5846 u127 127),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z512,Z3861,(R Z7197 u80 80),Z512⟩,⟨Z1304,(R Z5065 u103 103),Z1304,Z1304⟩,⟨(R u35 Z2191 35),(R Z5522 u100 100),(R u35 Z2191 35),(R u35 Z2191 35)⟩,⟨Z2867,(R Z6124 u88 88),Z2867,Z2867⟩⟩,⟨⟨Z605,(R Z4286 u20 20),(R Z7403 u80 80),Z605⟩,⟨(R u60 Z1426 60),(R Z5177 u127 127),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2318 109),Z5638,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u64 (R u60 Z3071 60) 64),Z6390,(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3458,Z6753,(R Z139 u99 99)⟩,⟨Z933,(R Z4921 u20 20),(R Z7667 u88 88),Z933⟩,⟨Z1623,(R Z5306 u127 127),Z1623,Z1623⟩,⟨(R u49 Z2524 49),(R (R Z5760 u100 100) u127 127),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z3675,Z7024,(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1128,(R Z5001 u127 127),Z1128,Z1128⟩,⟨Z2001,Z5418,Z2001,Z2001⟩,⟨Z2771,Z5966,Z2771,Z2771⟩⟩,⟨⟨Z543,Z4050,Z7241,Z543⟩,⟨Z1343,Z5089,Z1343,Z1343⟩,⟨Z2242,(R Z5547 u100 100),Z2242,Z2242⟩,⟨(R u60 Z2958 60),Z6212,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4370,(R (R Z7432 u80 80) u88 88),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1463 u124 124),(R Z5204 u20 20),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u45 Z2335 45),(R (R Z5664 u100 100) u103 103),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u64 Z3216 64),(R Z6451 u88 88),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u64 (R u60 Z3283 60) 64),Z6512,(R u65 Z20 65)⟩,⟨Z742,Z4490,(R Z7486 u80 80),Z742⟩,⟨(R u93 Z1496 93),Z5240,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2393 45),Z5698,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z218,Z3527,Z6798,Z218⟩,⟨Z985,(R Z4947 u20 20),Z7806,Z985⟩,⟨(R u35 Z1773 35),(R Z5345 u20 20),(R u35 Z1773 35),(R u35 Z1773 35)⟩,⟨(R u49 Z2588 49),(R Z5791 u103 103),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z475,Z3725,Z7088,Z475⟩,⟨Z1170,Z5025,Z1170,Z1170⟩,⟨(R u45 Z2084 45),(R Z5464 u100 100),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2817,Z6024,Z2817,Z2817⟩⟩,⟨⟨Z566,Z4130,Z7313,Z566⟩,⟨Z1377,(R Z5128 u100 100),Z1377,Z1377⟩,⟨(R u60 Z2262 60),(R Z5586 u127 127),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3015,Z6280,Z3015,Z3015⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3357,Z6624,(R u1 Z43 1)⟩,⟨Z783,(R (R Z4646 u103 103) u127 127),Z7517,Z783⟩,⟨(R u93 Z1530 93),Z5264,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u64 Z2455 64),Z5719,(R u64 Z2455 64),(R u64 Z2455 64)⟩⟩,⟨⟨Z282,Z3568,Z6870,Z282⟩,⟨Z1039,Z4967,Z7837,Z1039⟩,⟨(R u45 Z1879 45),(R (R (R Z5374 u20 20) u100 100) u103 103),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R (R Z2675 u100 100) u124 124),(R Z5819 u103 103),(R (R Z2675 u100 100) u124 124),(R (R Z2675 u100 100) u124 124)⟩⟩,⟨⟨Z499,Z3793,Z7165,Z499⟩,⟨(R (R Z1222 u8 8) u20 20),(R Z5046 u127 127),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z2166,Z5499,Z2166,Z2166⟩,⟨(R u64 Z2849 64),Z6086,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z583,Z4218,Z7377,Z583⟩,⟨Z1409,(R Z5152 u100 100),Z1409,Z1409⟩,⟨(R u45 Z2303 45),(R Z5612 u100 100),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u64 (R u60 Z3059 60) 64),(R Z6343 u80 80),(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3417,Z6678,(R u1 Z99 1)⟩,⟨Z883,Z4907,Z7561,Z883⟩,⟨(R u29 Z1568 29),(R Z5290 u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2507 113),Z5741,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z323 u8 8),Z3614,Z6948,(R Z323 u8 8)⟩,⟨Z1099,Z4986,Z1099,Z1099⟩,⟨Z1960,(R Z5399 u20 20),Z1960,Z1960⟩,⟨Z2748,Z5855,Z2748,Z2748⟩⟩,⟨⟨Z522,Z3875,Z7202,Z522⟩,⟨Z1315,Z5071,Z1315,Z1315⟩,⟨(R u35 Z2204 35),Z5528,(R u35 Z2204 35),(R u35 Z2204 35)⟩,⟨(R (R Z2888 u88 88) u128 128),Z6146,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4310 u20 20) u127 127),(R Z7408 u80 80),(R Z612 u80 80)⟩,⟨Z1440,Z5183,Z1440,Z1440⟩,⟨(R u109 Z2322 109),Z5645,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6418,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3464,Z6760,(R Z163 u8 8)⟩,⟨(R Z957 u20 20),Z4925,(R Z7673 u88 88),(R Z957 u20 20)⟩,⟨Z1627,(R Z5313 u20 20),Z1627,Z1627⟩,⟨(R u49 Z2531 49),(R (R Z5766 u100 100) u103 103),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z3682,Z7032,(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨(R Z1142 u88 88),Z5005,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2033,Z5427,Z2033,Z2033⟩,⟨Z2776,Z5980,Z2776,Z2776⟩⟩,⟨⟨Z547,Z4062,Z7281,Z547⟩,⟨Z1349,(R Z5094 u103 103),Z1349,Z1349⟩,⟨Z2246,(R Z5558 u127 127),Z2246,Z2246⟩,⟨Z2965,Z6224,Z2965,Z2965⟩⟩,⟨⟨Z684,Z4406,(R Z7441 u80 80),Z684⟩,⟨(R u29 Z1477 29),(R Z5212 u100 100),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2339 45),(R Z5670 u100 100),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u64 Z3267 64),(R Z6466 u88 88),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3319,Z6524,(R u65 Z25 65)⟩,⟨Z748,(R Z4514 u100 100),Z7494,Z748⟩,⟨(R u29 Z1501 29),(R Z5246 u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2397 45),(R Z5704 u127 127),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3534,(R Z6826 u88 88),(R u65 Z233 65)⟩,⟨Z1018,Z4952,Z7815,Z1018⟩,⟨(R u35 (R Z1791 u33 33) 35),(R (R Z5353 u20 20) u100 100),(R u35 (R Z1791 u33 33) 35),(R u35 (R Z1791 u33 33) 35)⟩,⟨(R u113 Z2602 113),Z5798,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z481,Z3737,Z7093,Z481⟩,⟨Z1187,(R Z5031 u103 103),Z1187,Z1187⟩,⟨(R u109 Z2121 109),(R Z5469 u100 100),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2836 u103 103),(R Z6042 u80 80),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z570,Z4146,Z7318,Z570⟩,⟨Z1383,Z5136,Z1383,Z1383⟩,⟨Z2275,Z5593,Z2275,Z2275⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z6300 u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3368,Z6636,(R u98 (R u65 Z65 65) 98)⟩,⟨Z790,Z4678,Z7542,Z790⟩,⟨(R u93 Z1534 93),(R Z5270 u100 100),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2482 u128 128),(R Z5726 u103 103),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R u72 Z287 72),Z3574,Z6875,(R u72 Z287 72)⟩,⟨(R u29 Z1044 29),(R Z4971 u103 103),Z7846,(R u29 Z1044 29)⟩,⟨(R (R Z1920 u97 97) u103 103),(R (R Z5378 u20 20) u100 100),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R (R Z2679 u100 100) u124 124),(R (R Z5827 u103 103) u127 127),(R (R Z2679 u100 100) u124 124),(R (R Z2679 u100 100) u124 124)⟩⟩,⟨⟨Z503,Z3811,Z7183,Z503⟩,⟨Z1254,Z5052,Z1254,Z1254⟩,⟨(R u98 Z2176 98),(R Z5505 u127 127),(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z2853,Z6096,Z2853,Z2853⟩⟩,⟨⟨Z589,Z4246,Z7386,Z589⟩,⟨Z1413,Z5160,Z1413,Z1413⟩,⟨(R u45 Z2307 45),Z5620,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u64 (R u60 Z3063 60) 64),Z6369,(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z3433,Z6683,(R u35 (R u1 Z103 1) 35)⟩,⟨Z920,(R Z4911 u100 100),Z7614,Z920⟩,⟨(R u93 Z1582 93),Z5294,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2512 113),(R Z5746 u127 127),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u72 Z331 72),Z3644,Z6956,(R u72 Z331 72)⟩,⟨Z1108,Z4991,Z1108,Z1108⟩,⟨(R u98 Z1967 98),(R Z5406 u20 20),(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨Z2755,(R Z5862 u127 127),Z2755,Z2755⟩⟩,⟨⟨Z532,Z3879,Z7209,Z532⟩,⟨Z1323,(R Z5077 u20 20),Z1323,Z1323⟩,⟨Z2218,Z5533,Z2218,Z2218⟩,⟨(R (R Z2892 u88 88) u128 128),Z6156,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨(R Z617 u80 80),Z4326,(R Z7421 u80 80),(R Z617 u80 80)⟩,⟨Z1445,(R Z5189 u127 127),Z1445,Z1445⟩,⟨(R u109 Z2326 109),(R Z5652 u127 127),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3158,Z6426,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),Z3471,Z6773,(R (R Z167 u8 8) u20 20)⟩,⟨Z967,(R Z4929 u103 103),(R Z7678 u88 88),Z967⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R Z5319 u20 20) u103 103),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2552 113),(R Z5772 u100 100),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z429,Z3691,(R Z7053 u80 80),Z429⟩,⟨Z1146,Z5010,Z1146,Z1146⟩,⟨Z2041,Z5438,Z2041,Z2041⟩,⟨Z2782,Z5988,Z2782,Z2782⟩⟩,⟨⟨Z554,Z4074,Z7290,Z554⟩,⟨Z1355,Z5098,Z1355,Z1355⟩,⟨(R u60 Z2250 60),(R Z5564 u103 103),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z2990,Z6242,Z2990,Z2990⟩⟩,⟨⟨Z693,Z4426,(R Z7466 u80 80),Z693⟩,⟨(R u93 Z1484 93),Z5220,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2359 109),(R Z5679 u127 127),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u64 (R u60 Z3271 60) 64),(R Z6474 u88 88),(R u64 (R u60 Z3271 60) 64),(R u64 (R u60 Z3271 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3335,Z6604,(R u65 Z31 65)⟩,⟨(R Z771 u80 80),Z4546,(R Z7504 u88 88),(R Z771 u80 80)⟩,⟨(R u29 Z1506 29),Z5254,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2421 109),(R Z5710 u100 100),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z267,Z3543,Z6857,Z267⟩,⟨Z1025,Z4957,Z7821,Z1025⟩,⟨(R u35 Z1826 35),(R (R Z5362 u20 20) u127 127),(R u35 Z1826 35),(R u35 Z1826 35)⟩,⟨(R u113 Z2614 113),Z5805,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z486,Z3756,(R Z7116 u88 88),Z486⟩,⟨(R Z1196 u88 88),Z5036,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2146,Z5476,Z2146,Z2146⟩,⟨Z2840,(R Z6055 u88 88),Z2840,Z2840⟩⟩,⟨⟨Z574,Z4182,(R Z7332 u88 88),Z574⟩,⟨Z1392,(R Z5140 u103 103),Z1392,Z1392⟩,⟨(R (R Z2292 u100 100) u124 124),(R Z5600 u103 103),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z6318 u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3375,Z6654,(R u65 Z69 65)⟩,⟨(R Z799 u8 8),Z4702,Z7547,(R Z799 u8 8)⟩,⟨(R u29 Z1554 29),(R Z5275 u100 100),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2486 u80 80) u128 128),(R (R Z5731 u103 103) u127 127),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨Z298,Z3586,Z6912,Z298⟩,⟨(R u93 Z1076 93),Z4977,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1946 u34 34),(R Z5386 u20 20),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u49 Z2687 49),(R (R Z5834 u103 103) u127 127),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z508,Z3823,(R (R Z7190 u80 80) u88 88),Z508⟩,⟨(R u93 Z1286 93),Z5059,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u98 Z2180 98),Z5517,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R u64 Z2857 64),Z6114,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z594,(R Z4262 u20 20),Z7395,Z594⟩,⟨Z1419,(R Z5168 u103 103),Z1419,Z1419⟩,⟨(R u109 Z2314 109),(R Z5630 u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u60 Z3067 60),Z6374,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3452,Z6696,(R u65 Z117 65)⟩,⟨Z926,Z4916,(R Z7661 u88 88),Z926⟩,⟨(R Z1604 u127 127),Z5301,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2519 113),(R Z5754 u100 100),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u72 Z380 72),Z3651,Z6987,(R u72 Z380 72)⟩,⟨Z1117,Z4996,Z1117,Z1117⟩,⟨(R u35 Z1983 35),(R (R Z5411 u20 20) u127 127),(R u35 Z1983 35),(R u35 Z1983 35)⟩,⟨Z2762,(R Z5871 u127 127),Z2762,Z2762⟩⟩,⟨⟨Z538,Z3883,(R Z7227 u88 88),Z538⟩,⟨Z1330,(R Z5084 u20 20),Z1330,Z1330⟩,⟨(R Z2237 u99 99),Z5540,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u113 Z2928 113),(R Z6186 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4350,(R (R Z7428 u80 80) u88 88),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1453,(R Z5195 u20 20),Z1453,Z1453⟩,⟨(R u45 Z2331 45),Z5659,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3206 u128 128),Z6436,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u72 Z178 72),Z3493,(R Z6779 u80 80),(R u72 Z178 72)⟩,⟨Z971,Z4933,(R Z7685 u88 88),Z971⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u100 100),(R (R Z5326 u20 20) u127 127),(R (R u98 (R Z1759 u97 97) 98) u100 100),(R (R u98 (R Z1759 u97 97) 98) u100 100)⟩,⟨(R u113 (R u98 Z2556 98) 113),(R Z5777 u100 100),(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3710,(R Z7069 u80 80),(R u65 Z446 65)⟩,⟨Z1153,(R Z5015 u100 100),Z1153,Z1153⟩,⟨(R Z2054 u8 8),Z5450,(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨Z2786,Z6006,Z2786,Z2786⟩⟩,⟨⟨Z558,Z4094,(R Z7296 u80 80),Z558⟩,⟨Z1359,Z5110,Z1359,Z1359⟩,⟨(R u60 Z2254 60),(R Z5571 u127 127),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R Z2994 u124 124),(R Z6248 u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z718 u80 80),Z4442,(R Z7471 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1488 93),(R Z5225 u100 100),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2363 109),(R (R Z5686 u103 103) u127 127),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u64 (R u60 Z3275 60) 64),(R Z6482 u88 88),(R u64 (R u60 Z3275 60) 64),(R u64 (R u60 Z3275 60) 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38477 ok38477)
