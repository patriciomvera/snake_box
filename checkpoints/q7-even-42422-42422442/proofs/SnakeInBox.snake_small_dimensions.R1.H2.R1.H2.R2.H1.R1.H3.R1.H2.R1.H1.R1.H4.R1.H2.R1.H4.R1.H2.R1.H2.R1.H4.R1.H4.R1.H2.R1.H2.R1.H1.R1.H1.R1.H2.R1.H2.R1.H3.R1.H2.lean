import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s29372 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457357) (lf 8560181054193896308774) (lf 57349)) (node (lf 57727112241189) (lf 774704903049543708) (lf 57727112241189) (lf 57727112241189)) (node (lf 1646665) (lf 1135002772065714222) (lf 1646665) (lf 1646665)) (node (lf 7047274535) (lf 78074452492296) (lf 7047274535) (lf 7047274535))) (node (node (lf 9740205152082650513412) (lf 3473789) (lf 127556503011396) (lf 9740205152082650513412)) (node (lf 91276186993368266130636814) (lf 7527046288075924013086) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 16309215443) (lf 8855392030659290234956) (lf 16309215443) (lf 16309215443)) (node (lf 130307497500845) (lf 738667307924226060) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14161207443) (lf 783720904101576748) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855654) (lf 6715398561528040243240) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287332425) (lf 16845438984) (lf 53332287332425) (lf 53332287332425)) (node (lf 1103514964915290292) (lf 8781478919489890746382) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 4093878293) (lf 131952334995534) (lf 4093878293) (lf 4093878293)) (node (lf 2072765) (lf 900814488709169196) (lf 2072765) (lf 2072765)) (node (lf 6376054863) (lf 127553751547952) (lf 6376054863) (lf 6376054863)) (node (lf 3457297) (lf 107762206408726) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1335435) (lf 3178841) (lf 1107986671322202160) (lf 1335435)) (node (lf 57728185999369) (lf 7527082315773431414812) (lf 57728185999369) (lf 57728185999369)) (node (lf 119310502125705) (lf 116560312827956) (lf 119310502125705) (lf 119310502125705)) (node (lf 15503777959) (lf 6789149491433807593480) (lf 15503777959) (lf 15503777959))) (node (node (lf 7453250302387237781643) (lf 918820090991370268) (lf 9002983994349209714758) (lf 7453250302387237781643)) (node (lf 3288719401) (lf 7822230222052832739358) (lf 3288719401) (lf 3288719401)) (node (lf 117112149942421) (lf 117656200593486) (lf 117112149942421) (lf 117112149942421)) (node (lf 131957436268774) (lf 8707691942095406694412) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 14295408773) (lf 819750800632234030) (lf 14295408773) (lf 14295408773)) (node (lf 31339772813353) (lf 7822239234749645635624) (lf 31339772813353) (lf 31339772813353)) (node (lf 778333) (lf 972862741193359374) (lf 778333) (lf 778333)) (node (lf 1024123) (lf 134149948997646) (lf 1024123) (lf 1024123))) (node (node (lf 999903581552459918) (lf 1135023662652096579) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1564831) (lf 8265105209906579554348) (lf 1564831) (lf 1564831)) (node (lf 123709958095064) (lf 1130522266879852612) (lf 123709958095064) (lf 123709958095064)) (node (lf 3227941) (lf 6789149506826970382372) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11074084997) (lf 3514795) (lf 15838576688) (lf 11074084997)) (node (lf 1044936279962452104) (lf 7896125283639350624284) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1679437) (lf 112162400469046) (lf 1679437) (lf 1679437)) (node (lf 1080992019110461608) (lf 7305793433487435923464) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 918828892453707914) (lf 819741998096760862) (lf 134156257230956) (lf 918828892453707914)) (node (lf 64325255864357) (lf 9298077834343338311710) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426915254343) (lf 138552693194836) (lf 65426915254343) (lf 65426915254343)) (node (lf 132507192107241) (lf 135249326424076) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12282224791) (lf 954870335466537012) (lf 12282224791) (lf 12282224791)) (node (lf 516139) (lf 11274928168) (lf 516139) (lf 516139)) (node (lf 1728715) (lf 1071941933532561430) (lf 1728715) (lf 1728715)) (node (lf 9445872513899808129212) (lf 972858889278455828) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 88255274414894044227608610) (lf 16107462768) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1614019) (lf 100067235512366) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 16846225512) (lf 1892547) (lf 1892547)) (node (lf 3506479) (lf 8560172045895129923620) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4764917767) (lf 3457393) (lf 108863999754296) (lf 4764917767)) (node (lf 90673421184014633310388236) (lf 1080949680932519964) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1062970472097464516) (lf 1135007170112225334) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 68726792233005) (lf 9003056017858387312648) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1006739465) (lf 89620801896478) (lf 1006739465) (lf 1006739465)) (node (lf 134702322458773) (lf 1008893186406088734) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441649815) (lf 1135039055949430896) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007157) (lf 738668407435853838) (lf 2007157) (lf 2007157))) (node (node (lf 14563844233) (lf 13423370312) (lf 14563844233) (lf 14563844233)) (node (lf 1466539) (lf 6715398563727063498796) (lf 1466539) (lf 1466539)) (node (lf 8389369885) (lf 1130538757407031332) (lf 8389369885) (lf 8389369885)) (node (lf 17249050849) (lf 747680004737122326) (lf 17249050849) (lf 17249050849))) (node (node (lf 88859811084653856798556166) (lf 8855148809891132719132) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412634141899923931268) (lf 8855392014166615818286) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564517) (lf 1153055655428358260) (lf 7852564517) (lf 7852564517)) (node (lf 3350935) (lf 9076897052742051069988) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548871) (lf 3457359) (lf 130853024677926) (lf 548871)) (node (lf 31338833174537) (lf 94568469331996) (lf 31338833174537) (lf 31338833174537)) (node (lf 57730333745223) (lf 7896107282434980642868) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986798663) (lf 81372987424776) (lf 7986798663) (lf 7986798663))) (node (node (lf 13490004101) (lf 3408255) (lf 135253084520516) (lf 13490004101)) (node (lf 96218744414351) (lf 8855211861385427648542) (lf 96218744414351) (lf 96218744414351)) (node (lf 1744981) (lf 8855401037858544992332) (lf 1744981) (lf 1744981)) (node (lf 8855504637150434525356) (lf 9002749775282748817420) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10182981046450943836164) (lf 918841537910636588) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 101717107859607) (lf 8264925063722461151272) (lf 101717107859607) (lf 101717107859607)) (node (lf 1549291054346977352) (lf 1130533257969762312) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 69826975031351) (lf 7969876223440722624526) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 121506572181645) (lf 639043) (lf 121506572181645) (lf 121506572181645)) (node (lf 12684992669) (lf 7822338316140471222316) (lf 12684992669) (lf 12684992669)) (node (lf 6375989279) (lf 1130512370469748792) (lf 6375989279) (lf 6375989279)) (node (lf 3162391) (lf 9002902903167637831702) (lf 3162391) (lf 3162391)))) (node (node (node (lf 7158066364012550996100) (lf 3342681) (lf 972885277557686320) (lf 7158066364012550996100)) (node (lf 101716168335497) (lf 98966515908636) (lf 101716168335497) (lf 101716168335497)) (node (lf 128106595131529) (lf 131953475846196) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129453998121) (lf 9002758780282980319240) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 5167751181) (lf 1080953531236483100) (lf 127557845188696) (lf 5167751181)) (node (lf 62125695672361) (lf 7527091324072197799966) (lf 62125695672361) (lf 62125695672361)) (node (lf 134705007206597) (lf 123153758814286) (lf 134705007206597) (lf 134705007206597)) (node (lf 131957436235950) (lf 7969876222341210996748) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 7822230220957683957892) (lf 954858784151855150) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12416639157) (lf 100066832859176) (lf 12416639157) (lf 12416639157)) (node (lf 778315) (lf 1071934784895041550) (lf 778315) (lf 778315)) (node (lf 2056427) (lf 8707908115977032499214) (lf 2056427) (lf 2056427))) (node (node (lf 794655) (lf 14362001475) (lf 794655) (lf 794655)) (node (lf 17248542905) (lf 123156845821996) (lf 17248542905) (lf 17248542905)) (node (lf 140752589652184) (lf 1153059506470518852) (lf 140752589652184) (lf 140752589652184)) (node (lf 3211559) (lf 9002758795676143108132) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221601413) (lf 3178857) (lf 17180917808) (lf 13221601413)) (node (lf 11745468587) (lf 9298077833243826683932) (lf 11745468587) (lf 11745468587)) (node (lf 59928551661581) (lf 1135007169977630774) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976939) (lf 108860778528776) (lf 7449976939) (lf 7449976939))) (node (node (lf 3154370575) (lf 86866653634590) (lf 140753998184566) (lf 3154370575)) (node (lf 93091568025198314593337380) (lf 1080950779504345118) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 65426781003799) (lf 131955757547606) (lf 65426781003799) (lf 65426781003799)) (node (lf 1153054011731837160) (lf 9076770938758344933388) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14429905047) (lf 13087703092) (lf 14429905047) (lf 14429905047)) (node (lf 352283) (lf 8855401018067335692328) (lf 352283) (lf 352283)) (node (lf 1663131) (lf 90170355744804) (lf 1663131) (lf 1663131)) (node (lf 69826975227967) (lf 101165002326036) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 125905692598437) (lf 131952335110256) (lf 125905692598437) (lf 125905692598437)) (node (lf 1613893) (lf 900815591442022446) (lf 1613893) (lf 1613893)) (node (lf 1925283) (lf 16846274670) (lf 1925283) (lf 1925283)) (node (lf 3424565) (lf 9076689887159191650340) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11208302727) (lf 3309941) (lf 118759604551736) (lf 11208302727)) (node (lf 130303739076749) (lf 6346436652957855711262) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062970472097415308) (lf 1135017065582280776) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507057873101) (lf 639588116121894924) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 3288457225) (lf 783718705078321192) (lf 3288457225) (lf 3288457225)) (node (lf 9002839869819446395028) (lf 138549069316126) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122609976533143) (lf 1130485978969063432) (lf 122609976533143) (lf 122609976533143)) (node (lf 13724936101522781667380) (lf 747675606690611214) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 118757323341960) (lf 112155421147203) (lf 118757323341960) (lf 118757323341960)) (node (lf 2056363) (lf 7895990184446622285868) (lf 2056363) (lf 2056363)) (node (lf 15101304989) (lf 1130511269750145062) (lf 15101304989) (lf 15101304989)) (node (lf 3187075) (lf 828744798566744086) (lf 3187075) (lf 3187075))) (node (node (lf 127005338443943) (lf 6346436651858344083484) (lf 127005338443943) (lf 127005338443943)) (node (lf 47834058006599) (lf 8265105211006091182126) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638241477) (lf 6051162634893771505672) (lf 15638241477) (lf 15638241477)) (node (lf 3260741) (lf 11140464678) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1204357) (lf 3391829) (lf 8781695105466144456742) (lf 1204357)) (node (lf 26940786647049) (lf 7895990175650529263644) (lf 26940786647049) (lf 26940786647049)) (node (lf 48933166948361) (lf 8855355988668131672116) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577798375) (lf 6125057697579801018376) (lf 16577798375) (lf 16577798375))) (node (node (lf 2885804043) (lf 3539327) (lf 118760544075846) (lf 2885804043)) (node (lf 1071961176664260774) (lf 6715398556030482104350) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327135043605) (lf 131955086458956) (lf 64327135043605) (lf 64327135043605)) (node (lf 1957999) (lf 828739301008605196) (lf 1957999) (lf 1957999))) (node (node (lf 10537312403) (lf 1080958479508570156) (lf 10537312403) (lf 10537312403)) (node (lf 135801968320663) (lf 7822230227550390878248) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622509769) (lf 1153006725885853704) (lf 123709622509769) (lf 123709622509769)) (node (lf 135805189939383) (lf 7969885230639977381902) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 990895282651873420) (lf 8456355907) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4228309039) (lf 954857684640317484) (lf 4228309039) (lf 4228309039)) (node (lf 14967038111) (lf 1153059505665212472) (lf 14967038111) (lf 14967038111)) (node (lf 3440925) (lf 135249997512726) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630585349) (lf 3473755) (lf 972886377069330480) (lf 4630585349)) (node (lf 128105521160357) (lf 100066027552796) (lf 128105521160357) (lf 128105521160357)) (node (lf 1044945627757707400) (lf 1135006070600597556) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13282128667113555558440) (lf 1044909887320358920) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 112711552835723) (lf 13087506460) (lf 135254426697816) (lf 112711552835723)) (node (lf 3691421747) (lf 9297978755151535980574) (lf 3691421747) (lf 3691421747)) (node (lf 8117540287063797563540) (lf 1032270) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129856946225) (lf 7969885229540465754124) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10256632915856606773254) (lf 1080959579020197934) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12416639145) (lf 7822320299542938452008) (lf 12416639145) (lf 12416639145)) (node (lf 1810643) (lf 16845537300) (lf 1810643) (lf 1810643)) (node (lf 114852675792889672658288700) (lf 9076897040647423164430) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 352291) (lf 1080987066810892384) (lf 352291) (lf 352291)) (node (lf 140750240579768) (lf 11543756844) (lf 140750240579768) (lf 140750240579768)) (node (lf 106994141370981130044981282) (lf 1130522267014070342) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375405) (lf 1044925280483147812) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1105927) (lf 3342697) (lf 1108004263508508720) (lf 1105927)) (node (lf 15772016811) (lf 85770363322396) (lf 15772016811) (lf 15772016811)) (node (lf 12249124504285601153036) (lf 117659958689846) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16040943819) (lf 127552476479496) (lf 16040943819) (lf 16040943819))) (node (node (lf 96217938911371) (lf 1008895937332641822) (lf 9076897090125446414440) (lf 96217938911371)) (node (lf 101716973740197) (lf 7896161313535881281566) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511432038939215151126) (lf 131956428636256) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140753663525096) (lf 8781316789903305113614) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 7896026205551422750854) (lf 12214362166) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1548467) (lf 9298167911833444024360) (lf 1548467) (lf 1548467)) (node (lf 6510321741) (lf 11007123492) (lf 6510321741) (lf 6510321741)) (node (lf 115457101795695841518534718) (lf 127553281785876) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 8412526040113757855906) (lf 16913031292) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 97926681115941660810297348) (lf 954858784151945262) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876069) (lf 17181925504) (lf 1876069) (lf 1876069)) (node (lf 3211577) (lf 130852890460196) (lf 3211577) (lf 3211577)))) (node (node (node (lf 13355835527) (lf 3342711) (lf 134152767569976) (lf 13355835527)) (node (lf 1062944631225090188) (lf 7895963155152276619294) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12322848423038629232654) (lf 123158724870216) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 130307900154029) (lf 9076437672385918910476) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 401421) (lf 918841537642201128) (lf 401421) (lf 401421)) (node (lf 31339772698647) (lf 7379472340983537303592) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061571222) (lf 85221278351368) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104664576181) (lf 9076545759876487626766) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 237595) (lf 13690830915) (lf 237595) (lf 237595)) (node (lf 4094074909) (lf 7527082324569524437036) (lf 4094074909) (lf 4094074909)) (node (lf 16980353229) (lf 1044926383417786406) (lf 16980353229) (lf 16980353229)) (node (lf 3416479) (lf 1098960780235505686) (lf 3416479) (lf 3416479))) (node (node (lf 8486322024707362447522) (lf 7895963154052764991516) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 127008023060679) (lf 8855446057362144362542) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906676901) (lf 76974940848136) (lf 15906676901) (lf 15906676901)) (node (lf 3211591) (lf 1107976775717486630) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204359) (lf 3359063) (lf 882806686598234160) (lf 1204359)) (node (lf 57727112224777) (lf 9297942725255005323292) (lf 57727112224777) (lf 57727112224777)) (node (lf 119310502125765) (lf 1008905279020580916) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040911047) (lf 8560027915313891016712) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624254603) (lf 774708756574732316) (lf 134153707094086) (lf 13624254603)) (node (lf 8781505959233624260750) (lf 8855220868584682405918) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102762974708232082422267924) (lf 14227767374) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 69826438324303) (lf 1062926485121531916) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10537312389) (lf 13087637548) (lf 10537312389) (lf 10537312389)) (node (lf 9076626847213796245654) (lf 9297969753449839362088) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101272277) (lf 698140415144149006) (lf 15101272277) (lf 15101272277)) (node (lf 1112522164304265398) (lf 118756785979406) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 86441664369572064459407374) (lf 1080980471888609364) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8523341871) (lf 8855392013067104190508) (lf 8523341871) (lf 8523341871)) (node (lf 12987084341976450695256) (lf 13154607172) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3490079) (lf 8781695096670051434518) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630683653) (lf 3375457) (lf 1107994367903711280) (lf 4630683653)) (node (lf 1044936279962468516) (lf 8855337961075482624028) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 5302231115) (lf 9298059833138968330294) (lf 5302231115) (lf 5302231115)) (node (lf 132506789388457) (lf 1107960283043069960) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 112711552966797) (lf 756694358199435294) (lf 134155988795496) (lf 112711552966797)) (node (lf 16308953267) (lf 7896125284738862252062) (lf 16308953267) (lf 16308953267)) (node (lf 9003002018649834291348) (lf 123159530176596) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 70926084153393) (lf 127552744914956) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 10671546515) (lf 1135002771931029550) (lf 10671546515) (lf 10671546515)) (node (lf 1515689) (lf 8265060171711282511912) (lf 1515689) (lf 1515689)) (node (lf 1827027) (lf 891797948437413910) (lf 1827027) (lf 1827027)) (node (lf 141304224653501) (lf 9002758786880050085908) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1400995) (lf 15033983072) (lf 1400995) (lf 1400995)) (node (lf 565315) (lf 7379517380278345973806) (lf 565315) (lf 565315)) (node (lf 1876163) (lf 1107994370387132486) (lf 1876163) (lf 1876163)) (node (lf 3506477) (lf 101166076067876) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1543626759) (lf 3309933) (lf 1108016358136594480) (lf 1543626759)) (node (lf 59926672416805) (lf 963856090620674076) (lf 59926672416805) (lf 59926672416805)) (node (lf 130305886871693) (lf 131953610063926) (lf 130305886871693) (lf 130305886871693)) (node (lf 68726792478765) (lf 135249057988616) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 95667109314694) (lf 10603749406) (lf 95667109314694) (lf 95667109314694)) (node (lf 101716973625493) (lf 117658348077086) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441748119) (lf 15033417824) (lf 119311441748119) (lf 119311441748119)) (node (lf 16443662515) (lf 82472901722126) (lf 16443662515) (lf 16443662515))) (node (node (lf 12416376969) (lf 918844288233209928) (lf 12416376969) (lf 12416376969)) (node (lf 1564851) (lf 1080956278002286632) (lf 1564851) (lf 1564851)) (node (lf 8389369941) (lf 1044925283906158628) (lf 8389369941) (lf 8389369941)) (node (lf 70927023743073) (lf 7305649325995941199894) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 1368103) (lf 138546921832515) (lf 1368103) (lf 1368103)) (node (lf 117111478853765) (lf 11677581358) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258149) (lf 1153059507812696152) (lf 7047258149) (lf 7047258149)) (node (lf 3440955) (lf 8560262117887677497380) (lf 3440955) (lf 3440955)))) (node (node (node (lf 7305658333200028598407) (lf 3375485) (lf 7969885260326791331908) (lf 7305658333200028598407)) (node (lf 26941189316623) (lf 9297915704756752678942) (lf 26941189316623) (lf 26941189316623)) (node (lf 5839167571) (lf 138551887888456) (lf 5839167571) (lf 5839167571)) (node (lf 139104396091597) (lf 82472767504396) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1543675923) (lf 1080956280485314600) (lf 1543675923) (lf 1543675923)) (node (lf 65424633258007) (lf 7895981175048344272936) (lf 65424633258007) (lf 65424633258007)) (node (lf 1777753) (lf 1130511267736879112) (lf 1777753) (lf 1777753)) (node (lf 134705544077493) (lf 1098956382188994574) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1269907) (lf 112158642372675) (lf 1269907) (lf 1269907)) (node (lf 8389107741) (lf 9297969755648862617644) (lf 8389107741) (lf 8389107741)) (node (lf 6510338135) (lf 1107976778201088038) (lf 6510338135) (lf 6510338135)) (node (lf 3383707) (lf 101165136543766) (lf 3383707) (lf 3383707))) (node (node (lf 1384489) (lf 756690507761254428) (lf 1384489) (lf 1384489)) (node (lf 963880284776317062) (lf 131953073193006) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1892455) (lf 6051171642093026263048) (lf 1892455) (lf 1892455)) (node (lf 3375433) (lf 7305793449980110340134) (lf 3375433) (lf 3375433)))))) (node (node (node (node (node (lf 155653) (lf 3490125) (lf 118758396592166) (lf 155653)) (node (lf 31339370061863) (lf 7895981168451274506268) (lf 31339370061863) (lf 31339370061863)) (node (lf 48933166964805) (lf 7379517383576880857140) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986864231) (lf 9002650693891923230728) (lf 7986864231) (lf 7986864231))) (node (node (lf 11342520455) (lf 3506557) (lf 129755526299716) (lf 11342520455)) (node (lf 91277957880799342247591950) (lf 774706002561171486) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 14430134419) (lf 116561923440716) (lf 14430134419) (lf 14430134419)) (node (lf 139104127393965) (lf 90169349013516) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7748434236364146507923) (lf 819749701120606252) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 7379481348182792060968) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12691792317210438565960) (lf 1130522262853320712) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1135041811574325428) (lf 9076626824669780443150) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 6241361941) (lf 131948912164931) (lf 6241361941) (lf 6241361941)) (node (lf 12685058221) (lf 7822320301741961707564) (lf 12685058221) (lf 12685058221)) (node (lf 8523604055) (lf 138004279394352) (lf 8523604055) (lf 8523604055)) (node (lf 3195157) (lf 108861718052886) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597579) (lf 3211609) (lf 1153022668266995760) (lf 1597579)) (node (lf 101716168335525) (lf 810733700068573212) (lf 101716168335525) (lf 101716168335525)) (node (lf 128106595147913) (lf 117659824472116) (lf 128106595147913) (lf 128106595147913)) (node (lf 9076870068535266164902) (lf 7305658325498614562824) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1155085) (lf 85767142006812) (lf 9003056051943247773766) (lf 1155085)) (node (lf 62125695688745) (lf 7896017198347805163550) (lf 62125695688745) (lf 62125695688745)) (node (lf 134704470319253) (lf 1080987063388209230) (lf 134704470319253) (lf 134704470319253)) (node (lf 1080995317913796782) (lf 9002839847275296391180) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 14295670933) (lf 900827139535339566) (lf 14295670933) (lf 14295670933)) (node (lf 1405154423445291048) (lf 7896026211044618059816) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 761939) (lf 1130531059349127182) (lf 761939) (lf 761939)) (node (lf 1040507) (lf 135249460641806) (lf 1040507) (lf 1040507))) (node (node (lf 8191210140077751713934) (lf 1135023667417153620) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819292335) (lf 8855401020266358947884) (lf 12819292335) (lf 12819292335)) (node (lf 1153045214564942040) (lf 1044942876092203076) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3260709) (lf 7305658340891777351716) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13221568645) (lf 3162467) (lf 15972810800) (lf 13221568645)) (node (lf 1400875) (lf 8265060165114212745244) (lf 1400875) (lf 1400875)) (node (lf 59928551710789) (lf 9298077847537477845046) (lf 59928551710789) (lf 59928551710789)) (node (lf 1049465172316979368) (lf 107761266884616) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7527046286980775231620) (lf 900806791725080606) (lf 135255768875116) (lf 7527046286980775231620)) (node (lf 64325255864341) (lf 918821193858514974) (lf 64325255864341) (lf 64325255864341)) (node (lf 48934106488855) (lf 14228111444) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303419363565) (lf 140746884644876) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 14429708439) (lf 1008905279020490804) (lf 14429708439) (lf 14429708439)) (node (lf 516123) (lf 8855392010868080934952) (lf 516123) (lf 516123)) (node (lf 2056403) (lf 1107970730551590934) (lf 2056403) (lf 2056403)) (node (lf 9335178535360133824700) (lf 1098959680723877908) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 88255274378863047984037892) (lf 16107044931) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630403) (lf 7822320302841473335342) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 15838961772) (lf 1892515) (lf 1892515)) (node (lf 3522863) (lf 108862657576996) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4765048839) (lf 3482023) (lf 7969885253729721565240) (lf 4765048839)) (node (lf 90673421238059478307651596) (lf 138548935098396) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 990904631520952460) (lf 8265060189303468556360) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 110016824881924623630630956) (lf 9076897037348888281096) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 122893) (lf 86869874860062) (lf 122893) (lf 122893)) (node (lf 6936804533563976614036) (lf 131951999451166) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804250415255) (lf 16912466044) (lf 135804250415255) (lf 135804250415255)) (node (lf 68727329415253) (lf 90169483231246) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14564139157) (lf 1135017070347386952) (lf 14564139157) (lf 14564139157)) (node (lf 1466523) (lf 7379481350381815316524) (lf 1466523) (lf 1466523)) (node (lf 15101305045) (lf 1153059504323035172) (lf 15101305045) (lf 15101305045)) (node (lf 17248952545) (lf 7305658333195195957270) (lf 17248952545) (lf 17248952545))) (node (node (lf 88859811120682653817520134) (lf 86871887822876) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412670170696942895236) (lf 116559910174766) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6778560549) (lf 1153059509691744372) (lf 6778560549) (lf 6778560549)) (node (lf 3547567) (lf 9445831934216913190948) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490127) (lf 134151559610406) (lf 77978150488493595035746308)) (node (lf 57728185999399) (lf 774704906270769180) (lf 57728185999399) (lf 57728185999399)) (node (lf 48933166964745) (lf 8265042163909842763828) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986798631) (lf 6124994647185017716744) (lf 7986798631) (lf 7986798631))) (node (node (lf 13490266249) (lf 3441023) (lf 140750642741316) (lf 13490266249)) (node (lf 131403384971407) (lf 94568603549726) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327403610181) (lf 117661435084876) (lf 64327403610181) (lf 64327403610181)) (node (lf 9298240007368015970476) (lf 9076536751577721241612) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10182981059645553156114) (lf 107213927071788) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 135802102669479) (lf 95668786282536) (lf 135802102669479) (lf 135802102669479)) (node (lf 1549291054346960968) (lf 1130534357481406472) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 13798732086116386390070) (lf 8560172033800502018062) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 846763051944411276) (lf 1597518) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 16980091053) (lf 7896125292435443646508) (lf 16980091053) (lf 16980091053)) (node (lf 8523603999) (lf 16845832248) (lf 8523603999) (lf 8523603999)) (node (lf 3277079) (lf 118757322850326) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1089541) (lf 3359067) (lf 1044942872669356080) (lf 1089541)) (node (lf 128105521160359) (lf 810733703289798684) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107668906121) (lf 9298239976024551850036) (lf 128107668906121) (lf 128107668906121)) (node (lf 13282160193960349040712) (lf 828737101985349640) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 42334217805837) (lf 1080949679992627228) (lf 129756868477016) (lf 42334217805837)) (node (lf 7583703085) (lf 7896026205547059920926) (lf 7583703085) (lf 7583703085)) (node (lf 121510330671253) (lf 16107044942) (lf 121510330671253) (lf 121510330671253)) (node (lf 131407344877742) (lf 8560172032700990390284) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1237015) (lf 954870335063883822) (lf 1237015) (lf 1237015)) (node (lf 12416639157) (lf 9297978760649094119464) (lf 12416639157) (lf 12416639157)) (node (lf 680011) (lf 1130534357884059662) (lf 680011) (lf 680011)) (node (lf 2072701) (lf 8781695092272004923406) (lf 2072701) (lf 2072701))) (node (node (lf 794653) (lf 14362894422) (lf 794653) (lf 794653)) (node (lf 17248526521) (lf 9298167914032467279916) (lf 17248526521) (lf 17248526521)) (node (lf 843877) (lf 13288824902) (lf 843877) (lf 843877)) (node (lf 3260711) (lf 9445480653445977653284) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074183301) (lf 3211625) (lf 1044953867785797680) (lf 11074183301)) (node (lf 11611234443) (lf 1080949679992717340) (lf 11611234443) (lf 11611234443)) (node (lf 12249124504285601153092) (lf 116560447045686) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16040960235) (lf 7969885227341442498568) (lf 16040960235) (lf 16040960235))) (node (node (lf 5301854223) (lf 954849988058832926) (lf 9003056061838852423768) (lf 5301854223)) (node (lf 93091568025198314593337364) (lf 10603839518) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426780905495) (lf 1080981566769725526) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507124990184) (lf 9003056020057410568204) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 118208171532435) (lf 900819985864613942) (lf 118208171532435) (lf 118208171532435)) (node (lf 1007659) (lf 117659019165736) (lf 1007659) (lf 1007659)) (node (lf 9224371956932425629850) (lf 137999715532836) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 115457138711704186634747998) (lf 108861583835156) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 125906229502117) (lf 131949851967555) (lf 125906229502117) (lf 125906229502117)) (node (lf 46734412161093) (lf 7822338317239982850094) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990851) (lf 16375513115) (lf 1990851) (lf 1990851)) (node (lf 3522869) (lf 118758262374436) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13355786375) (lf 3162487) (lf 127555697705016) (lf 13355786375)) (node (lf 130304812884109) (lf 6420223629252828135454) (lf 130304812884109) (lf 130304812884109)) (node (lf 61028197556295) (lf 116561655005256) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507057873069) (lf 6789041407241773760524) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 401423) (lf 819747502097350696) (lf 401423) (lf 401423)) (node (lf 9002857884217955877012) (lf 10604232734) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116066455) (lf 738675560167014408) (lf 135804116066455) (lf 135804116066455)) (node (lf 13724904574675183108148) (lf 6789149494732342476814) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 118759605059732) (lf 954875276826345539) (lf 118759605059732) (lf 118759605059732)) (node (lf 2056347) (lf 8264925065921484406828) (lf 2056347) (lf 2056347)) (node (lf 14832804045) (lf 891803996086911014) (lf 14832804045) (lf 14832804045)) (node (lf 3285391) (lf 891795194289455126) (lf 3285391) (lf 3285391))) (node (node (lf 127004935774343) (lf 6715371533333206204444) (lf 127004935774343) (lf 127004935774343)) (node (lf 98531217785703672605851654) (lf 8855401021365870575662) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241445) (lf 6124949611188743929864) (lf 15638241445) (lf 15638241445)) (node (lf 3293509) (lf 1044926379994775590) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335429) (lf 3424597) (lf 9003056034351061729318) (lf 1335429)) (node (lf 57727649128485) (lf 8264925057125391384604) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729259970569) (lf 112162266251316) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257863) (lf 738665108900970504) (lf 15638257863) (lf 15638257863))) (node (node (lf 5033287691) (lf 711654507528044572) (lf 127556637229126) (lf 5033287691)) (node (lf 1071952929991475342) (lf 783713201815928862) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 102762974726248130400632900) (lf 138552156323916) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 69826572574799) (lf 891789696731316236) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12147925139) (lf 1080971124496269356) (lf 12147925139) (lf 12147925139)) (node (lf 7010591510958326464662) (lf 8264952085320225423400) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101272279) (lf 10403020812) (lf 15101272279) (lf 15101272279)) (node (lf 135805928259798) (lf 8560181040999756775438) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 8117414155484147122316) (lf 13087260750) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4228309023) (lf 1008900880974069804) (lf 4228309023) (lf 4228309023)) (node (lf 123160269340830) (lf 891820488761327684) (lf 123160269340830) (lf 123160269340830)) (node (lf 3522845) (lf 140747555733526) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483134469) (lf 3490139) (lf 1044943972181000240) (lf 2483134469)) (node (lf 128104447385737) (lf 7527172387765978988572) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560262138234951729288) (lf 7822320307239519846454) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13282160193960348811304) (lf 1062924286098276360) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 95118293049477) (lf 1134996726765027356) (lf 140751984918616) (lf 95118293049477)) (node (lf 12282405043) (lf 900806792127774750) (lf 12282405043) (lf 12282405043)) (node (lf 9003002018649834406036) (lf 138546921832526) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 70926084202601) (lf 8560181039900245147660) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 10256777031044682629126) (lf 11678277678) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12416622761) (lf 109962437656616) (lf 12416622761) (lf 12416622761)) (node (lf 1810635) (lf 1153006726691160084) (lf 1810635) (lf 1810635)) (node (lf 114852675792889672121417788) (lf 9002686729286012026900) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 417827) (lf 1080987068958376032) (lf 417827) (lf 417827)) (node (lf 17181425852) (lf 1135001672554086444) (lf 17181425852) (lf 17181425852)) (node (lf 1892581) (lf 1044943975603830854) (lf 1892581) (lf 1892581)) (node (lf 3391789) (lf 1071946878650023972) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1543577607) (lf 3178861) (lf 1153040260453302320) (lf 1543577607)) (node (lf 8633859947400709554314) (lf 116558702215196) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12249124504285601103884) (lf 963870384271835190) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 15772246187) (lf 129751499767816) (lf 15772246187) (lf 15772246187))) (node (node (lf 96217938911367) (lf 1080953531370700830) (lf 9445831971600308535400) (lf 96217938911367)) (node (lf 99517816152213) (lf 116558836432926) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511432038389123694614) (lf 9298240000213807661152) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986913395) (lf 6124994650483552600078) (lf 7986913395) (lf 7986913395))) (node (node (lf 10134659209) (lf 13087719478) (lf 10134659209) (lf 10134659209)) (node (lf 1548459) (lf 1008898683964227624) (lf 1548459) (lf 1548459)) (node (lf 8389402717) (lf 11006861348) (lf 8389402717) (lf 8389402717)) (node (lf 2105473) (lf 134150351650836) (lf 2105473) (lf 2105473))) (node (node (lf 8412490009117514285188) (lf 1335422) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681115943859833552900) (lf 963865983540903982) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315726437) (lf 1044953871208480856) (lf 7315726437) (lf 7315726437)) (node (lf 3277113) (lf 134151425392676) (lf 3277113) (lf 3277113)))) (node (node (node (lf 11208417415) (lf 3449251) (lf 135252279214136) (lf 11208417415)) (node (lf 1062952877763674252) (lf 8264898036627138740254) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12322920488879339945998) (lf 9298167929425630068808) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 139104396091621) (lf 81373255860236) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 401417) (lf 954870334661230632) (lf 401417) (lf 401417)) (node (lf 65424767508519) (lf 7527046293573482151976) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076770979996205891734) (lf 137997836484616) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139104664461525) (lf 9529851918) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 253979) (lf 13691805772) (lf 253979) (lf 253979)) (node (lf 8389107765) (lf 7822230229749414133804) (lf 8389107765) (lf 8389107765)) (node (lf 14832738461) (lf 1130531060959739942) (lf 14832738461) (lf 14832738461)) (node (lf 3449251) (lf 1107967979624464406) (lf 3449251) (lf 3449251))) (node (node (lf 8486285992611741450374) (lf 8264898035527627112476) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 118210990497927) (lf 123156980039726) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443547845) (lf 7969624018563054534664) (lf 16443547845) (lf 16443547845)) (node (lf 3260743) (lf 1153012772662280230) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1335431) (lf 3408215) (lf 12348489776) (lf 1335431)) (node (lf 31339370061833) (lf 783712105525526556) (lf 31339370061833) (lf 31339370061833)) (node (lf 128106595147973) (lf 1080962874132250676) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911015) (lf 9002749773083725561864) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476787339) (lf 774704902311346204) (lf 135253218738246) (lf 11476787339)) (node (lf 26941189365801) (lf 95668115193886) (lf 26941189365801) (lf 26941189365801)) (node (lf 102762974726246480931749908) (lf 1135023662652096590) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 69826438094895) (lf 1098955282677366796) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 12147990677) (lf 1135001672419401772) (lf 12147990677) (lf 12147990677)) (node (lf 9076653869361651826838) (lf 7379517376979811090472) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564368585) (lf 747682759824424974) (lf 14564368585) (lf 14564368585)) (node (lf 135805122822326) (lf 127552879132686) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 855771350710796430) (lf 14228414548) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8523341855) (lf 116559775957036) (lf 8523341855) (lf 8523341855)) (node (lf 141302345490649) (lf 13154345028) (lf 141302345490649) (lf 141302345490649)) (node (lf 3522847) (lf 9076843001849941131286) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630814725) (lf 3408225) (lf 1153030364848504880) (lf 4630814725)) (node (lf 1044928033423917192) (lf 109961632350236) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15772262603) (lf 900819989488533558) (lf 15772262603) (lf 15772262603)) (node (lf 128108474212521) (lf 1152996279987863560) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 774704907278172292) (lf 878296495940796446) (lf 135255500439656) (lf 774704907278172292)) (node (lf 8929043885775664726162) (lf 8265060166213724373022) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1761367) (lf 9298167936022699835476) (lf 1761367) (lf 1761367)) (node (lf 13577380161132323242032) (lf 129751768203276) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 12282159251) (lf 819754099167117364) (lf 12282159251) (lf 12282159251)) (node (lf 516157) (lf 112161460944936) (lf 516157) (lf 516157)) (node (lf 1827019) (lf 16845553686) (lf 1827019) (lf 1827019)) (node (lf 9445872513900345131228) (lf 828743699055116308) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1466531) (lf 1135030259721961539) (lf 1466531) (lf 1466531)) (node (lf 581699) (lf 819750794927980590) (lf 581699) (lf 581699)) (node (lf 1876131) (lf 1153030366660919366) (lf 1876131) (lf 1876131)) (node (lf 3359023) (lf 8560118002699601379364) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2617368583) (lf 3285391) (lf 1108019656671526960) (lf 2617368583)) (node (lf 59926672416781) (lf 123155772080156) (lf 59926672416781) (lf 59926672416781)) (node (lf 130306960629957) (lf 9298239977124063477814) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727060930637) (lf 140746616209416) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 95668115988618) (lf 13087522846) (lf 95668115988618) (lf 95668115988618)) (node (lf 134702591025317) (lf 9298122870339612098590) (lf 134702591025317) (lf 134702591025317)) (node (lf 122610110881991) (lf 1135030259856408672) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577880275) (lf 9076473702282449567758) (lf 16577880275) (lf 16577880275))) (node (node (lf 14563860617) (lf 109964249645128) (lf 14563860617) (lf 14563860617)) (node (lf 1564843) (lf 138549740404776) (lf 1564843) (lf 1564843)) (node (lf 6241820701) (lf 1130531060825522212) (lf 6241820701) (lf 6241820701)) (node (lf 70926889525345) (lf 90170020102166) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 30239724216359) (lf 138551552360572) (lf 30239724216359) (lf 30239724216359)) (node (lf 117111747289221) (lf 1135002771931119662) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315693637) (lf 1099005862830047336) (lf 7315693637) (lf 7315693637)) (node (lf 3473723) (lf 9076770951952484466724) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1122313) (lf 3391869) (lf 8560181070686570725444) (lf 1122313)) (node (lf 61026184060967) (lf 756691607272882206) (lf 61026184060967) (lf 61026184060967)) (node (lf 14430150867) (lf 13422805064) (lf 14430150867) (lf 14430150867)) (node (lf 139104396091565) (lf 7969669056758351577100) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10134659219) (lf 11275624488) (lf 10134659219) (lf 10134659219)) (node (lf 34638307581975) (lf 8264916056523206393896) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348821) (lf 891797947497889800) (lf 53332287348821) (lf 53332287348821)) (node (lf 1135041812513980628) (lf 1107963581577953294) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1269899) (lf 112163273293900) (lf 1269899) (lf 1269899)) (node (lf 1548469) (lf 810742499382820908) (lf 1548469) (lf 1548469)) (node (lf 6510338127) (lf 138001057775664) (lf 6510338127) (lf 6510338127)) (node (lf 3178761) (lf 7969822184643240591382) (lf 3178761) (lf 3178761))) (node (node (lf 26940786663461) (lf 6420241642551826022428) (lf 26940786663461) (lf 26940786663461)) (node (lf 1035937878814244998) (lf 9298239972726016966702) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449944167) (lf 6124958618387998687240) (lf 7449944167) (lf 7449944167)) (node (lf 3375437) (lf 107763280150566) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 286725) (lf 3359055) (lf 127554489745446) (lf 286725)) (node (lf 26940786663433) (lf 8264916049926136627228) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729259987013) (lf 8264961099116549947444) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927751) (lf 9076437670186895654920) (lf 7449927751) (lf 7449927751))) (node (node (lf 13490004103) (lf 3359103) (lf 130855037943876) (lf 13490004103)) (node (lf 91277957943850287122169870) (lf 7895981169550786134046) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16309182611) (lf 9298113888429124780108) (lf 16309182611) (lf 16309182611)) (node (lf 9298240007368016167116) (lf 8560027917512914272268) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1220629) (lf 900814494413422636) (lf 1220629) (lf 1220629)) (node (lf 101717107957927) (lf 783718699374067752) (lf 101717107957927) (lf 101717107957927)) (node (lf 1549291054346977364) (lf 1044920334828765192) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 2023543) (lf 7305793436785970806798) (lf 2023543) (lf 2023543))) (node (node (lf 85837127663780156267462668) (lf 131954482479182) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12685058205) (lf 109962706092076) (lf 12685058205) (lf 12685058205)) (node (lf 6376054815) (lf 138005084799024) (lf 6376054815) (lf 6376054815)) (node (lf 3277077) (lf 7969885235038023893014) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335443) (lf 3277145) (lf 891820483057057840) (lf 1335443)) (node (lf 92919941079177) (lf 8264952078723155656732) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107668906181) (lf 963869284760207412) (lf 128107668906181) (lf 128107668906181)) (node (lf 1908841) (lf 91268592222216) (lf 1908841) (lf 1908841))) (node (node (lf 3020136461) (lf 954870333855924252) (lf 9076843028238220197958) (lf 3020136461)) (node (lf 7583703087) (lf 8264952079822667284510) (lf 7583703087) (lf 7583703087)) (node (lf 134704738771141) (lf 15033172046) (lf 134704738771141) (lf 134704738771141)) (node (lf 1080995317913796782) (lf 7305793435686459179020) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 99516339626117) (lf 918829986596020270) (lf 99516339626117) (lf 99516339626117)) (node (lf 171527639580712) (lf 8264961092519480180776) (lf 171527639580712) (lf 171527639580712)) (node (lf 761931) (lf 1071934784021946382) (lf 761931) (lf 761931)) (node (lf 2072827) (lf 140747018862606) (lf 2072827) (lf 2072827))) (node (node (lf 253981) (lf 116556688949315) (lf 253981) (lf 253981)) (node (lf 12819292319) (lf 117659287601196) (lf 12819292319) (lf 12819292319)) (node (lf 140752589668572) (lf 1130531062973005892) (lf 140752589668572) (lf 140752589668572)) (node (lf 3309861) (lf 91270471270436) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10000375941) (lf 3195235) (lf 16375513136) (lf 10000375941)) (node (lf 3154485291) (lf 8855355975473992138780) (lf 3154485291) (lf 3154485291)) (node (lf 59928551710733) (lf 963870381587415094) (lf 59928551710733) (lf 59928551710733)) (node (lf 1080992019110232232) (lf 7969876220142187741192) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 918828892453707908) (lf 918821190502998046) (lf 135255903092846) (lf 918828892453707908)) (node (lf 64324987297813) (lf 963857187447881758) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426915254295) (lf 1135023662786642004) (lf 65426915254295) (lf 65426915254295)) (node (lf 141303419363561) (lf 8560262104693537964044) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12282159239) (lf 12080930868) (lf 12282159239) (lf 12282159239)) (node (lf 417835) (lf 116559507521576) (lf 417835) (lf 417835)) (node (lf 1728667) (lf 747687708499165220) (lf 1728667) (lf 1728667)) (node (lf 70927023792239) (lf 1107966880112836628) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 88255274414891845003001860) (lf 16107724912) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1663171) (lf 8265042160611307880494) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 16846258284) (lf 1990891) (lf 1990891)) (node (lf 3178801) (lf 7969885242734605287460) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9597689991) (lf 3195253) (lf 8560181064089500958776) (lf 9597689991)) (node (lf 90673421238059478307602444) (lf 10470015004) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1062962225558880396) (lf 112163608428616) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 110016382146554406048989228) (lf 6051171644292049518604) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 3288457229) (lf 774711497837576227) (lf 3288457229) (lf 3288457229)) (node (lf 9002857885867424759972) (lf 9298239963929923944478) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 118211661586583) (lf 2056219) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329415221) (lf 8781388847497343172622) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 14564139145) (lf 109959619084355) (lf 14564139145) (lf 14564139145)) (node (lf 2056371) (lf 783720898397323308) (lf 2056371) (lf 2056371)) (node (lf 15101305037) (lf 91269867372582) (lf 15101305037) (lf 15101305037)) (node (lf 141304157569248) (lf 91269531746326) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 88859811120685952352403462) (lf 9297870667660967264284) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412670172895966150788) (lf 9298113871936450363438) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906709733) (lf 5239505895649074839560) (lf 15906709733) (lf 15906709733)) (node (lf 3178821) (lf 828753594659766310) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1106053) (lf 3539279) (lf 135251071254566) (lf 1106053)) (node (lf 57727112241161) (lf 6715398554930970476572) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259986953) (lf 8855337974269622157364) (lf 57729259986953) (lf 57729259986953)) (node (lf 6912794663) (lf 675614714117668872) (lf 6912794663) (lf 6912794663))) (node (node (lf 900812293645844612) (lf 3473791) (lf 8560262135479863541828) (lf 900812293645844612)) (node (lf 131403384938639) (lf 9297933719155262193694) (lf 131403384938639) (lf 131403384938639)) (node (lf 48933972254741) (lf 123158993305676) (lf 48933972254741) (lf 48933972254741)) (node (lf 9298226494919463764140) (lf 747674507178983436) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10182981059645083369476) (lf 954857684640227372) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 135802102669463) (lf 783718702595293224) (lf 135802102669463) (lf 135802102669463)) (node (lf 123709622509781) (lf 1130537656016338952) (lf 123709622509781) (lf 123709622509781)) (node (lf 13798700558169410289718) (lf 9002893891570336563214) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 990878240020267148) (lf 138546787237955) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 16980091037) (lf 8265060173910305767468) (lf 16980091037) (lf 16980091037)) (node (lf 15101321431) (lf 1130522266074546232) (lf 15101321431) (lf 15101321431)) (node (lf 3326231) (lf 127553416003606) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1409359877) (lf 3391835) (lf 1153029265336860720) (lf 1409359877)) (node (lf 128104447402121) (lf 7379517370382741323804) (lf 128104447402121) (lf 128104447402121)) (node (lf 1044953874296258756) (lf 138550545711156) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 13282160193960349040680) (lf 9127198728) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 95118293049483) (lf 10940022812) (lf 130856380121176) (lf 95118293049483)) (node (lf 7583703081) (lf 8264961087021922041886) (lf 7583703081) (lf 7583703081)) (node (lf 134704470204565) (lf 1135039055815114830) (lf 134704470204565) (lf 134704470204565)) (node (lf 1974385) (lf 9002893890470824935436) (lf 1974385) (lf 1974385))) (node (node (lf 47830836371475) (lf 963865983540813870) (lf 47830836371475) (lf 47830836371475)) (node (lf 12416639145) (lf 819747499614322728) (lf 12416639145) (lf 12416639145)) (node (lf 104576584825608356753915930) (lf 1107970730014720014) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 70926889558125) (lf 9003056021156922195982) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 303139) (lf 1135024762163740739) (lf 303139) (lf 303139)) (node (lf 12752224440) (lf 131952938975276) (lf 12752224440) (lf 12752224440)) (node (lf 942181) (lf 16845946950) (lf 942181) (lf 942181)) (node (lf 3309863) (lf 828752495148138532) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221666949) (lf 3260777) (lf 1071975465952673840) (lf 13221666949)) (node (lf 15772000427) (lf 10469621788) (lf 15772000427) (lf 15772000427)) (node (lf 12249052438445024641036) (lf 9298113876334496874550) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 15906726091) (lf 9076689871766028861448) (lf 15906726091) (lf 15906726091))) (node (node (lf 5301985295) (lf 954870333990141982) (lf 9076843038133824847960) (lf 5301985295)) (node (lf 93091568025196665124454420) (lf 1134993975838097438) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 103367511432038939215151174) (lf 138552827412566) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140753663541484) (lf 9003074034455920082956) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 100615985488007) (lf 918834384642531382) (lf 100615985488007) (lf 100615985488007)) (node (lf 94905178124558540946620442) (lf 8855446054063609479208) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810525) (lf 1130511269615927332) (lf 1810525) (lf 1810525)) (node (lf 115457138711704186634616894) (lf 8560181044298291658772) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 125905692565637) (lf 16912769148) (lf 125905692565637) (lf 125905692565637)) (node (lf 97926681115943860034904130) (lf 112161863598126) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990819) (lf 16846323828) (lf 1990819) (lf 1990819)) (node (lf 3424567) (lf 127554355527716) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10134610055) (lf 3252619) (lf 129754720993336) (lf 10134610055)) (node (lf 846771849111306380) (lf 6715371534432717832222) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 61028197523471) (lf 117661166649416) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104127639757) (lf 78074720927756) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 106505) (lf 900812289282998307) (lf 106505) (lf 106505)) (node (lf 9002857885867424645268) (lf 1134993975972691998) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061571270) (lf 747682759421771784) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13724936101521842143284) (lf 91268994875406) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 118759605059720) (lf 1008918473160097859) (lf 118759605059720) (lf 118759605059720)) (node (lf 9224227824150015983770) (lf 8855220876281263800364) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980353237) (lf 11141341222) (lf 16980353237) (lf 16980353237)) (node (lf 3293443) (lf 10066722838) (lf 3293443) (lf 3293443))) (node (node (lf 100617059360903) (lf 7527028272577902870556) (lf 100617059360903) (lf 100617059360903)) (node (lf 98531217821732469624815622) (lf 117659421818926) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443613413) (lf 630578717843881992) (lf 16443613413) (lf 16443613413)) (node (lf 3342661) (lf 1071947978161651750) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1597573) (lf 3473749) (lf 9445777892120896274470) (lf 1597573)) (node (lf 31338833158153) (lf 8855220867485170778140) (lf 31338833158153) (lf 31338833158153)) (node (lf 57730333745161) (lf 9298077846437966217268) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638257831) (lf 6789140484234552836104) (lf 15638257831) (lf 15638257831))) (node (node (lf 9597722763) (lf 878288799225069596) (lf 129755660517446) (lf 9597722763)) (node (lf 1071961176664260750) (lf 7895990176750040891422) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102762089264516544363790356) (lf 13691240524) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 69826572574767) (lf 9395634188) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14295408787) (lf 11544059948) (lf 14295408787) (lf 14295408787)) (node (lf 9076653869361651925158) (lf 8855247895680004816936) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564384969) (lf 16845471756) (lf 14564384969) (lf 14564384969)) (node (lf 135805928259766) (lf 9002902898769591320590) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1302559) (lf 1008922871206674499) (lf 1302559) (lf 1302559)) (node (lf 8523341879) (lf 11543363628) (lf 8523341879) (lf 8523341879)) (node (lf 1843297) (lf 1130512371275055172) (lf 1843297) (lf 1843297)) (node (lf 3408159) (lf 8560262110191096102934) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630618117) (lf 3539291) (lf 1071965570347876400) (lf 4630618117)) (node (lf 128105521160329) (lf 900805692616146972) (lf 128105521160329) (lf 128105521160329)) (node (lf 1044953874296258696) (lf 7896107283534492270646) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 13282160193960214593576) (lf 1071931485487235080) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 112710479093893) (lf 1134992876326379548) (lf 129757942218856) (lf 112710479093893)) (node (lf 12148170899) (lf 109961766567966) (lf 12148170899) (lf 12148170899)) (node (lf 9002984002601856041108) (lf 117661971955796) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129856913457) (lf 9076689873965052117004) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10256777044238822162438) (lf 11677491246) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1515701) (lf 9298059825442386935848) (lf 1515701) (lf 1515701)) (node (lf 2056413) (lf 1153059503249293332) (lf 2056413) (lf 2056413)) (node (lf 114852565098911132447113276) (lf 90169885884436) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1351843) (lf 15033720928) (lf 1351843) (lf 1351843)) (node (lf 17181425848) (lf 8264952088618760306734) (lf 17181425848) (lf 17181425848)) (node (lf 1925349) (lf 1130531063107223622) (lf 1925349) (lf 1925349)) (node (lf 3440941) (lf 1098968476816900132) (lf 3440941) (lf 3440941)))) (node (node (node (lf 2617319431) (lf 3195245) (lf 1153049056546455600) (lf 2617319431)) (node (lf 1417261) (lf 8855401011470265925660) (lf 1417261) (lf 1417261)) (node (lf 130305886871749) (lf 123157516910646) (lf 130305886871749) (lf 130305886871749)) (node (lf 1941613) (lf 130851011411976) (lf 1941613) (lf 1941613))) (node (node (lf 783713206178758790) (lf 1080950779504255006) (lf 9445831973799331790956) (lf 783713206178758790)) (node (lf 134702322573461) (lf 9298113863140357341214) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311441748167) (lf 1080987064327864416) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577896691) (lf 675618012652552206) (lf 16577896691) (lf 16577896691))) (node (node (lf 12416376981) (lf 100064014393398) (lf 12416376981) (lf 12416376981)) (node (lf 1548443) (lf 131952670539816) (lf 1548443) (lf 1548443)) (node (lf 6510321693) (lf 16845668388) (lf 6510321693) (lf 6510321693)) (node (lf 70927023841393) (lf 135249863294996) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 8412526037914533249156) (lf 1032259) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 117111747322053) (lf 1008901980485697582) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852597349) (lf 1130538760896692312) (lf 7852597349) (lf 7852597349)) (node (lf 3359035) (lf 135250937036836) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13355901063) (lf 3187075) (lf 9076770962947600744504) (lf 13355901063)) (node (lf 1062952877763625100) (lf 8855193846986918133790) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12322920488879339913230) (lf 131954818023496) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 132507057823949) (lf 9002677717688710758412) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1225005487863463944) (lf 1008898686447255592) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 65424767508503) (lf 774711500119310376) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798002144061472918) (lf 1130504670667014152) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104664461493) (lf 972855590743572494) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1286299) (lf 1135019264605519939) (lf 1286299) (lf 1286299)) (node (lf 4094009373) (lf 8855247897879028072492) (lf 4094009373) (lf 4094009373)) (node (lf 16980353181) (lf 1130533259983028262) (lf 16980353181) (lf 16980353181)) (node (lf 3482023) (lf 1153003976569258006) (lf 3482023) (lf 3482023))) (node (node (lf 8486322021408760414342) (lf 92369446043676) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 127008023044231) (lf 9298167915131978907694) (lf 127008023044231) (lf 127008023044231)) (node (lf 16443547813) (lf 8559919828922833928200) (lf 16443547813) (lf 16443547813)) (node (lf 3293511) (lf 101166210285606) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1597575) (lf 3424599) (lf 1044936275599491120) (lf 1597575)) (node (lf 57728186064937) (lf 6715425576528734748700) (lf 57728186064937) (lf 57728186064937)) (node (lf 110514274869385) (lf 12080234548) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781959) (lf 9445471630853560107016) (lf 16577781959) (lf 16577781959))) (node (node (lf 13624270987) (lf 783715955829489692) (lf 140750776959046) (lf 13624270987)) (node (lf 3288719405) (lf 9297942726354516951070) (lf 3288719405) (lf 3288719405)) (node (lf 102762974726248130400518164) (lf 1080981565829988430) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 132507192090799) (lf 1107962482066325516) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14295474325) (lf 1135014320024813612) (lf 14295474325) (lf 14295474325)) (node (lf 9076653868811560468630) (lf 7527091329569755938856) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272265) (lf 891797947900542990) (lf 15101272265) (lf 15101272265)) (node (lf 1112522164304265398) (lf 129751902421006) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 999886538786652302) (lf 14227767363) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1564855) (lf 9298113870836938735660) (lf 1564855) (lf 1564855)) (node (lf 141302345474265) (lf 16845930564) (lf 141302345474265) (lf 141302345474265)) (node (lf 3178789) (lf 9076897045045469675542) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9463472261) (lf 3473761) (lf 14496235568) (lf 9463472261)) (node (lf 8560118005452542083208) (lf 9298059818845317169180) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 13758980235) (lf 7822338321638029361206) (lf 13758980235) (lf 13758980235)) (node (lf 132506789159081) (lf 101164197019656) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 918820095354028164) (lf 783715955963707422) (lf 140753058660456) (lf 918820095354028164)) (node (lf 1482805) (lf 8855355976573503766558) (lf 1482805) (lf 1482805)) (node (lf 48934106587159) (lf 131955623329876) (lf 48934106587159) (lf 48934106587159)) (node (lf 13577380161132323209264) (lf 130851279847436) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 14429642899) (lf 918833285130903604) (lf 14429642899) (lf 14429642899)) (node (lf 499755) (lf 9298077839840896450600) (lf 499755) (lf 499755)) (node (lf 2056415) (lf 972862741730230294) (lf 2056415) (lf 2056415)) (node (lf 9445872513900345131196) (lf 891794094777827348) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1351717) (lf 123156242088032) (lf 1351717) (lf 1351717)) (node (lf 614467) (lf 7896026214343152943150) (lf 614467) (lf 614467)) (node (lf 1925351) (lf 16846094424) (lf 1925351) (lf 1925351)) (node (lf 3408175) (lf 7305793448880598712356) (lf 3408175) (lf 3408175)))) (node (node (node (lf 4764852231) (lf 3375473) (lf 7305793459875714990136) (lf 4764852231)) (node (lf 59926403915789) (lf 131951865233436) (lf 59926403915789) (lf 59926403915789)) (node (lf 121509793800333) (lf 138550679928886) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727060930605) (lf 8560262102494514708488) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 95668115988614) (lf 1134993975838007326) (lf 95668115988614) (lf 95668115988614)) (node (lf 103915996881045) (lf 123155906297886) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804653084887) (lf 138554572243056) (lf 135804653084887) (lf 135804653084887)) (node (lf 16577880243) (lf 9445408583757311688718) (lf 16577880243) (lf 16577880243))) (node (node (lf 14564139159) (lf 1080973874818842696) (lf 14564139159) (lf 14564139159)) (node (lf 1564827) (lf 11275321384) (lf 1564827) (lf 1564827)) (node (lf 8389369933) (lf 1130534359360454692) (lf 8389369933) (lf 8389369933)) (node (lf 141304224686305) (lf 7969732112650693017622) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 88858040197222780681601030) (lf 7526983236581629083676) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8412670172896167502018) (lf 95665967972398) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315693605) (lf 1130534364192292972) (lf 7315693605) (lf 7315693605)) (node (lf 3506491) (lf 9003056033251550101540) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4899020805) (lf 3416479) (lf 9002902928456405270596) (lf 4899020805)) (node (lf 61026184060943) (lf 6420241643651337650206) (lf 61026184060943) (lf 61026184060943)) (node (lf 16309199059) (lf 1135017065716875336) (lf 16309199059) (lf 16309199059)) (node (lf 132507057627309) (lf 9076473701182937939980) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12013707411) (lf 13087604776) (lf 12013707411) (lf 12013707411)) (node (lf 65424633159703) (lf 8855211866882985787432) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106603593) (lf 1130512367248523272) (lf 48934106603593) (lf 48934106603593)) (node (lf 1135041812513980596) (lf 1152999578522746894) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1286173) (lf 116553870327875) (lf 1286173) (lf 1286173)) (node (lf 1548461) (lf 100067101294636) (lf 1548461) (lf 1548461)) (node (lf 8523620447) (lf 1269808) (lf 8523620447) (lf 8523620447)) (node (lf 3211529) (lf 9076626829067826954262) (lf 3211529) (lf 3211529))) (node (node (lf 31338833174565) (lf 6641602571436743295004) (lf 31338833174565) (lf 31338833174565)) (node (lf 8486466154191170060422) (lf 138550143057966) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986815079) (lf 639585917098639368) (lf 7986815079) (lf 7986815079)) (node (lf 3391821) (lf 108862791794726) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 155655) (lf 3408207) (lf 129753513033766) (lf 155655)) (node (lf 57727649128487) (lf 8855211860285916020764) (lf 57727649128487) (lf 57727649128487)) (node (lf 40136939708425) (lf 100067638165556) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927719) (lf 9445372551661757775880) (lf 7449927719) (lf 7449927719))) (node (node (lf 11342520453) (lf 3383707) (lf 134153572876356) (lf 11342520453)) (node (lf 91277957943850287122137102) (lf 8264916051025648255006) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8929188018558074372242) (lf 954875279644983372) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9298240007368016167084) (lf 8707601870102859120652) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 46732801187861) (lf 900827139401121836) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015777091751) (lf 7895990182247599030312) (lf 105015777091751) (lf 105015777091751)) (node (lf 1549287205854937160) (lf 1130531058946473992) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 69826975260759) (lf 107761669537806) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 103914386137229) (lf 1335374) (lf 103914386137229) (lf 103914386137229)) (node (lf 16980091061) (lf 900814491930394668) (lf 16980091061) (lf 16980091061)) (node (lf 8523604047) (lf 1130511270958104632) (lf 8523604047) (lf 8523604047)) (node (lf 3326229) (lf 8560181045397803286550) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1597587) (lf 3293529) (lf 13153894448) (lf 1597587)) (node (lf 128104447402149) (lf 8855247889082935050268) (lf 128104447402149) (lf 128104447402149)) (node (lf 119310502109321) (lf 123157382692916) (lf 119310502109321) (lf 119310502109321)) (node (lf 57731139051561) (lf 8560036922513145774088) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 5167620109) (lf 963856087936163868) (lf 9076897071433748742214) (lf 5167620109)) (node (lf 3288703017) (lf 98966650126366) (lf 3288703017) (lf 3288703017)) (node (lf 119311307415701) (lf 1135030259721961550) (lf 119311307415701) (lf 119311307415701)) (node (lf 131957436268718) (lf 107761535320076) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 117110136348821) (lf 107214061289518) (lf 117110136348821) (lf 117110136348821)) (node (lf 171527639564328) (lf 8855256902879259574312) (lf 171527639564328) (lf 171527639564328)) (node (lf 778323) (lf 1071941932995690510) (lf 778323) (lf 778323)) (node (lf 2056435) (lf 8560262105793049591822) (lf 2056435) (lf 2056435))) (node (node (lf 6509813789) (lf 14362632278) (lf 6509813789) (lf 6509813789)) (node (lf 12819226783) (lf 8855446056262632734764) (lf 12819226783) (lf 12819226783)) (node (lf 140752589668568) (lf 1153029267149291588) (lf 140752589668568) (lf 140752589668568)) (node (lf 3162407) (lf 8560036937906308562980) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074117765) (lf 3342691) (lf 16509747248) (lf 11074117765)) (node (lf 3154468875) (lf 112160655638556) (lf 3154468875) (lf 3154468875)) (node (lf 59929625468997) (lf 12214452278) (lf 59929625468997) (lf 59929625468997)) (node (lf 1080992018976014504) (lf 8560172030501967134728) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1171471) (lf 918841536971112478) (lf 135256305746036) (lf 1171471)) (node (lf 93089501971846011145191444) (lf 1008893184392675358) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 65426781003847) (lf 123159664394326) (lf 65426781003847) (lf 65426781003847)) (node (lf 141303419347177) (lf 9002983962463372509196) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14429642887) (lf 12080144436) (lf 14429642887) (lf 14429642887)) (node (lf 417819) (lf 9298113868637915480104) (lf 417819) (lf 417819)) (node (lf 2056395) (lf 1130494776941264932) (lf 2056395) (lf 2056395)) (node (lf 69826975227999) (lf 1153002877057630228) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 99517413531813) (lf 1135039060579942512) (lf 99517413531813) (lf 99517413531813)) (node (lf 1728707) (lf 109962840309806) (lf 1728707) (lf 1728707)) (node (lf 1925315) (lf 15973179502) (lf 1925315) (lf 1925315)) (node (lf 3391797) (lf 8560181053094384680996) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10134560903) (lf 3277173) (lf 9076689898154307928120) (lf 10134560903)) (node (lf 130303739125901) (lf 1134992876461064220) (lf 130303739125901) (lf 130303739125901)) (node (lf 1062970472097464460) (lf 13422411848) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104396091627) (lf 6124958620587021942796) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 122889) (lf 774711505823563816) (lf 122889) (lf 122889)) (node (lf 9002857885867424759956) (lf 1080950780444147742) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116164759) (lf 1130481580922486792) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727329169461) (lf 9445471634152094990350) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 101165137297544) (lf 109964250038344) (lf 101165137297544) (lf 101165137297544)) (node (lf 1400987) (lf 7822203208151649861676) (lf 1400987) (lf 1400987)) (node (lf 16980386013) (lf 137999849750566) (lf 16980386013) (lf 16980386013)) (node (lf 3162371) (lf 9076545764274534137878) (lf 3162371) (lf 3162371))) (node (node (lf 100617059377319) (lf 711654511487467548) (lf 100617059377319) (lf 100617059377319)) (node (lf 1630279) (lf 954858786970566702) (lf 1630279) (lf 1630279)) (node (lf 16443580645) (lf 5534653800828964536328) (lf 16443580645) (lf 16443580645)) (node (lf 3195205) (lf 882796790993518630) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138821) (lf 3375445) (lf 140748629475366) (lf 1138821)) (node (lf 31339370061861) (lf 783712102304301084) (lf 31339370061861) (lf 31339370061861)) (node (lf 57730333745221) (lf 109963242962996) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040927463) (lf 7305586267904576503816) (lf 16040927463) (lf 16040927463))) (node (node (lf 1138699) (lf 3506559) (lf 9003056050843736145988) (lf 1138699)) (node (lf 855780147877691534) (lf 774706005782396958) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327403610133) (lf 9298167931624653324364) (lf 64327403610133) (lf 64327403610133)) (node (lf 9298240007367613317292) (lf 91268860657676) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10182981059645553156100) (lf 1008900880973979692) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 135801968418983) (lf 7527082322370501181480) (lf 135801968418983) (lf 135801968418983)) (node (lf 14564384981) (lf 1130538755527983112) (lf 14564384981) (lf 14564384981)) (node (lf 135805995245751) (lf 108861181181966) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 990895282651873428) (lf 138551552344142) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1564735) (lf 112161729380396) (lf 1564735) (lf 1564735)) (node (lf 15101321375) (lf 1130531062167699512) (lf 15101321375) (lf 15101321375)) (node (lf 3375389) (lf 134150485868566) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483101701) (lf 3440987) (lf 13288128560) (lf 2483101701)) (node (lf 101716168319113) (lf 8264961085922410414108) (lf 101716168319113) (lf 101716168319113)) (node (lf 972888033719779464) (lf 12080627764) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 108807456308923179341512744) (lf 972852292208689160) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 112710479093899) (lf 10469531676) (lf 134154915053656) (lf 112710479093899)) (node (lf 11216124826914795126824) (lf 100066161770526) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 9003002018649834406084) (lf 16912449614) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129856946281) (lf 108861046964236) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 47832447049751) (lf 1008901984982138926) (lf 47832447049751) (lf 47832447049751)) (node (lf 1515703) (lf 7527172394363048755240) (lf 1515703) (lf 1515703)) (node (lf 1827037) (lf 1152999578523361294) (lf 1827037) (lf 1827037)) (node (lf 68727329366077) (lf 9003074035555431710734) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 319523) (lf 117656200593475) (lf 319523) (lf 319523)) (node (lf 140750240579768) (lf 138550008840236) (lf 140750240579768) (lf 140750240579768)) (node (lf 942183) (lf 972886381565771846) (lf 942183) (lf 942183)) (node (lf 3326247) (lf 11006246948) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221798021) (lf 3309929) (lf 1098997064119550000) (lf 13221798021)) (node (lf 11745452171) (lf 1134992876326469660) (lf 11745452171) (lf 11745452171)) (node (lf 12249124496039062568972) (lf 8855401025763917086774) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 15906726059) (lf 118756383326216) (lf 15906726059) (lf 15906726059))) (node (node (lf 43433863667727) (lf 963857187447791646) (lf 9076897081329353392216) (lf 43433863667727)) (node (lf 93091568025198314593222676) (lf 86869874950174) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 103366625961301253300994070) (lf 14362329174) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140753663541480) (lf 9076897039547911536652) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 118209782210711) (lf 12215148598) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564861) (lf 123156577386536) (lf 1564861) (lf 1564861)) (node (lf 6510321749) (lf 11006148635) (lf 6510321749) (lf 6510321749)) (node (lf 115457138711704186097745982) (lf 118757188632596) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 6641602578041397330052) (lf 16912449603) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681079912863791333380) (lf 9298077843139431333934) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8929278100447367282850) (lf 16846340214) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178809) (lf 129753378816036) (lf 3178809) (lf 3178809)))) (node (node (node (lf 11208351879) (lf 3309943) (lf 130854232637496) (lf 11208351879)) (node (lf 1062952877763674276) (lf 756691604051656734) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12322920488879339946054) (lf 8855446071655795523656) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 139104127639725) (lf 8559928838321111941132) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3288440841) (lf 918826688060915747) (lf 3288440841) (lf 3288440841)) (node (lf 1499191) (lf 6641602578033813061672) (lf 1499191) (lf 1499191)) (node (lf 8191327264458147414166) (lf 1130494775062216712) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139104664576213) (lf 8560036925811680657422) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 118759605043336) (lf 1080976073842098252) (lf 118759605043336) (lf 118759605043336)) (node (lf 4094074925) (lf 95669054717996) (lf 4094074925) (lf 4094074925)) (node (lf 14832803997) (lf 16845684774) (lf 14832803997) (lf 14832803997)) (node (lf 3318163) (lf 972859988790083606) (lf 3318163) (lf 3318163))) (node (node (lf 6715398561535624495238) (lf 7822176177757792567324) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 98531217821735768159698950) (lf 963865986225324078) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906676933) (lf 7305541231908302716936) (lf 15906676933) (lf 15906676933)) (node (lf 3162439) (lf 1098969576328527910) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138823) (lf 3539285) (lf 9076897053841562697766) (lf 1138823)) (node (lf 57728185999397) (lf 95667980976156) (lf 57728185999397) (lf 57728185999397)) (node (lf 12101460469257547055112) (lf 918833288486420532) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16577847527) (lf 90169080578056) (lf 16577847527) (lf 16577847527))) (node (node (lf 11476770955) (lf 756694358065217564) (lf 130855172161606) (lf 11476770955)) (node (lf 1071961176664227982) (lf 8264925058224903012382) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102762974726248130400632852) (lf 1135019264740130892) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856700463) (lf 1044912086343614476) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 117110136283283) (lf 11543273516) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653869361651925142) (lf 98967321215016) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709622493385) (lf 1130534357749841932) (lf 123709622493385) (lf 123709622493385)) (node (lf 135805928128694) (lf 9076689875064563744782) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 2080563215) (lf 1008922877850550356) (lf 2080563215) (lf 2080563215)) (node (lf 4228243487) (lf 1135001672419491884) (lf 4228243487) (lf 4228243487)) (node (lf 8657838169) (lf 13153894427) (lf 8657838169) (lf 8657838169)) (node (lf 3473695) (lf 9002983967960930648086) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2483200005) (lf 3318163) (lf 1098987168514752560) (lf 2483200005)) (node (lf 828755251310133384) (lf 7896107269240841109532) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1044953874296242312) (lf 109963377180726) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 132506789404873) (lf 1098953083654111240) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 112711552835717) (lf 85770363232284) (lf 130857453863016) (lf 112711552835717)) (node (lf 12282388627) (lf 9298059819944828796958) (lf 12282388627) (lf 12282388627)) (node (lf 9003002017000365523092) (lf 963886876946251860) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 62129722695729) (lf 118756651761676) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10256777044239291965446) (lf 13087653934) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12416622761) (lf 7822338313941447966760) (lf 12416622761) (lf 12416622761)) (node (lf 1810587) (lf 747682760361295894) (lf 1810587) (lf 1810587)) (node (lf 141304224719085) (lf 7305658332095684329492) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1368227) (lf 15033172035) (lf 1368227) (lf 1368227)) (node (lf 17181409464) (lf 98967723868206) (lf 17181409464) (lf 17181409464)) (node (lf 1990885) (lf 1071965573368102982) (lf 1990885) (lf 1990885)) (node (lf 3457325) (lf 1153011673150652452) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4764803079) (lf 3244397) (lf 1099008059235991600) (lf 4764803079)) (node (lf 26941055082509) (lf 117658213859356) (lf 26941055082509) (lf 26941055082509)) (node (lf 112713566560397) (lf 9298167919530025418806) (lf 112713566560397) (lf 112713566560397)) (node (lf 68726792478797) (lf 134149546344456) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 86871016292486) (lf 10940039198) (lf 9076897093423981297774) (lf 86871016292486)) (node (lf 103916265447589) (lf 8855401012569777553438) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804250415315) (lf 138553498501216) (lf 135804250415315) (lf 135804250415315)) (node (lf 16443662547) (lf 6789077437138304417806) (lf 16443662547) (lf 16443662547))) (node (node (lf 14563860629) (lf 918844280247222339) (lf 14563860629) (lf 14563860629)) (node (lf 2056381) (lf 9298239969427482083368) (lf 2056381) (lf 2056381)) (node (lf 6241820749) (lf 1130522264732368932) (lf 6241820749) (lf 6241820749)) (node (lf 70927023841377) (lf 9003056024455457079316) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 8412526040113556504708) (lf 1597566) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 112713432342661) (lf 1080959575597367342) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258181) (lf 1153040262265569368) (lf 7047258181) (lf 7047258181)) (node (lf 3391803) (lf 140748495257636) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13356032135) (lf 3219847) (lf 108864805060676) (lf 13356032135)) (node (lf 1433647) (lf 92369580261406) (lf 1433647) (lf 1433647)) (node (lf 100949364644899552838074382) (lf 1080973870188331080) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507057823917) (lf 7305586270103599759372) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1204243) (lf 1080956277062172707) (lf 1204243) (lf 1204243)) (node (lf 30239992635415) (lf 7822194198753371848744) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798001593970114710) (lf 882790748243132424) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664330421) (lf 1071934784022118414) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1302683) (lf 1135019269370642508) (lf 1302683) (lf 1302683)) (node (lf 8389107757) (lf 98967589650476) (lf 8389107757) (lf 8389107757)) (node (lf 1826911) (lf 1071947981182058534) (lf 1826911) (lf 1826911)) (node (lf 3547567) (lf 7305739397988488773654) (lf 3547567) (lf 3547567))) (node (node (lf 8486322024707295297670) (lf 9297915703657241051164) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035945575462789314) (lf 1008901982499110958) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15369543845) (lf 9076428662987640897544) (lf 15369543845) (lf 15369543845)) (node (lf 3342663) (lf 8560118003799113007142) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204363) (lf 3473751) (lf 1098979471933243440) (lf 1204363)) (node (lf 57727649128457) (lf 7379508363183486566428) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107668906183) (lf 98964502855732) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577781927) (lf 747672308155727880) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624500363) (lf 900805692213452828) (lf 8560262136579375169606) (lf 13624500363)) (node (lf 62125695688749) (lf 783713205037154334) (lf 62125695688749) (lf 62125695688749)) (node (lf 134704470319301) (lf 14362001486) (lf 134704470319301) (lf 134704470319301)) (node (lf 132507192058031) (lf 101164465455116) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12147925125) (lf 107213927465004) (lf 12147925125) (lf 12147925125)) (node (lf 1515577) (lf 819747496393097256) (lf 1515577) (lf 1515577)) (node (lf 1008925627905638600) (lf 16845488142) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 2056315) (lf 130851414065166) (lf 2056315) (lf 2056315))) (node (node (lf 999903581552459926) (lf 14228676692) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1564847) (lf 954857687458938924) (lf 1564847) (lf 1564847)) (node (lf 1153045214564942040) (lf 972885282054144068) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3195173) (lf 747687701318516772) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000343173) (lf 3490145) (lf 15570108464) (lf 10000343173)) (node (lf 1044936279962468488) (lf 7822338307344378200092) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1053954476615417994) (lf 8265060179407863906358) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1080992019110461640) (lf 8560117987306438590472) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 918828891447050372) (lf 810734798842003486) (lf 130857722298476) (lf 918828891447050372)) (node (lf 31339638464533) (lf 112160789856286) (lf 31339638464533) (lf 31339638464533)) (node (lf 52232775720983) (lf 9298239993616737894484) (lf 52232775720983) (lf 52232775720983)) (node (lf 13577380161132188991536) (lf 134149814779916) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 10671546503) (lf 98961281540148) (lf 10671546503) (lf 10671546503)) (node (lf 499739) (lf 1008898681950814248) (lf 499739) (lf 499739)) (node (lf 1826971) (lf 1130531059885998102) (lf 1826971) (lf 1826971)) (node (lf 9445872513900345000124) (lf 9932505108) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 29140078370853) (lf 16107044899) (lf 29140078370853) (lf 29140078370853)) (node (lf 680003) (lf 8264961095818015064110) (lf 680003) (lf 680003)) (node (lf 1990887) (lf 15570526312) (lf 1990887) (lf 1990887)) (node (lf 3457327) (lf 107763145932836) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2617434119) (lf 3408241) (lf 107764488110136) (lf 2617434119)) (node (lf 90671650296583557193433100) (lf 9298239962830412316700) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 130305886822541) (lf 12214845494) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129722466349) (lf 9002983960264349253640) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 783713206178758790) (lf 1135014319085289502) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702859460757) (lf 9298167906335885885470) (lf 134702859460757) (lf 134702859460757)) (node (lf 135804250415303) (lf 16107159664) (lf 135804250415303) (lf 135804250415303)) (node (lf 16309182643) (lf 6125057700878335901710) (lf 16309182643) (lf 16309182643))) (node (node (lf 12416360585) (lf 13422362691) (lf 12416360585) (lf 12416360585)) (node (lf 2056383) (lf 1134999473530830888) (lf 2056383) (lf 2056383)) (node (lf 6241755165) (lf 1130537657895387172) (lf 6241755165) (lf 6241755165)) (node (lf 17249050865) (lf 9076536757075279380502) (lf 17249050865) (lf 17249050865))) (node (node (lf 88859811120685952419553314) (lf 7822131141761518780444) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 7822338331541218279556) (lf 8265096203806836424750) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852564549) (lf 1108016360619688046) (lf 7852564549) (lf 7852564549)) (node (lf 3522875) (lf 9445777891021384646692) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4899282953) (lf 3441021) (lf 118760409858116) (lf 4899282953)) (node (lf 61026049777679) (lf 6715389548831227346974) (lf 61026049777679) (lf 61026049777679)) (node (lf 14295916691) (lf 954875276826361932) (lf 14295916691) (lf 14295916691)) (node (lf 139104127590605) (lf 6125057699778824273932) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14161191059) (lf 1134999476013858856) (lf 14161191059) (lf 14161191059)) (node (lf 93694038668630720082395158) (lf 9297933724652820332584) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332287348809) (lf 10402988040) (lf 53332287348809) (lf 53332287348809)) (node (lf 1135041812513849524) (lf 101164599672846) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1946329101) (lf 117653516173379) (lf 1946329101) (lf 1946329101)) (node (lf 1548445) (lf 819749698637578284) (lf 1548445) (lf 1548445)) (node (lf 6510338079) (lf 2056240) (lf 6510338079) (lf 6510338079)) (node (lf 3326217) (lf 7305793441184017317910) (lf 3326217) (lf 3326217))) (node (node (lf 22542605918217) (lf 7527046286976412385308) (lf 22542605918217) (lf 22542605918217)) (node (lf 1035945575395639430) (lf 11677974574) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047274567) (lf 7305550239107557474312) (lf 7047274567) (lf 7047274567)) (node (lf 3440973) (lf 7969885243834116915238) (lf 3440973) (lf 3440973)))))))
set_option maxRecDepth 524288 in
private def p29372 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x488c09a523d8be612948e2510d8782443291dc2fd245948e63f088510c5948de1dd83ed0266488e91187f2a46b182426583ec8637187403583fc86330c641ac831aa46700f48fe523180b2065c099522f8bce190a8dbc1ad236d48b60d79228a45713841fe52298c02017c0f143f787860fda913c1af01f20bc40f18135244b1eac911c85b0f150bb603883fa85d30bb41a882e8a443158c90fc58d0b41455603b9154a43b050c2c884f0a437137c1fb470b8bfa1754369862b109221d4435870aa43306d402381ce8e071b9c52946ff8ac6145c2d0468f8e0616dc37f468b8d1e16d434552178e42157405484530cc2098c90ac8810f6f218c3db52138bfe18c2908c5f703ad1286250854aa41f1a4c1558770a41b025405d520b8daa17cc37e41f7874a0e9c0fb520987460c4a903c5b30b6a1a8a902c7fd10fa201a901c0cd0d2e3c7a885c2850e46442a8fcc0a914851ece8fc87b2a3db47b473680f11de5049e09382e6a403025406c51ff812a03528fec095017d1c6e04a80288e2f1c5c2df871aa3f7410482186af207d47e643e8888a3ef06dc8fac61f03ed45c61cf91708b530f042b1856507c9169e2d4852f0b4d47ce44887df869a1f8c3ef4303860647c644587cd90e61f320c8c175032147be2c785a0a3db03ac0718e94a3d7025405e51e982f605d405e51e78fe2219643b8864a3cb025406b51e38372092c01451e185e6078a8efc39f0759477600d85cea3b70eec1f551d98776018c1f6486790b6219a8ebc2b306d91e7e0db861b0b9d1dee353877a89b3040426c84868efb1e7c43b877ca3ab18bc8e9c1e123a31a9c42451cf90ea1f128e6c7ef10ea1dea8e5c019003e035a8e4c249051d471e249887f102721cc40950fb8e4243ea8e2c3c1084e470e02183e28db7173c39386db0a9547063078640879f0ee41e751bf90ea1fba0e1c1ad038546f607680f31d2946ee14786a4a373183c31f51b7857e176401b81c48647175c2078630818b0c8c3d388750f9d0306060800f018944461d291108a4b15ac1ea846288a70ddc3308732833f05dc0cf444f889e149422951b58aba196c87d51b399a21d5466c47418ae21d021dbc1b5008217d416d822f03a90ed61db834f076946c6328843ea35b01d48d651afa1e620e28d6c3c309d646ae30e83fea35317a41ee51a7836e0c2411581f4a34b1ad42fd8632895317640e1449f893e12a42a5476b8c2a07d2359c5fb0d6618ca3b4c7cf0fa61da43b5886b109a1c342d68630a33f179c32047d18ad6119a003d1930fa100060038001233e0c8a86fd0df148e02a450451a390b61f4a8d0c3c1036a013c014519f821a21a43e8519d8912141a8cdc5ef08b60f92695c24904d921a643b87828edf1dbc4344d279a56349c2a551998bee013c1f05197906e1faa8cac823232721dc3cf51918c264612050c17b0141463e42d8824a31b027406b518b858630828c4cf0f230f0f0c1fc518587860fea8c1c6190c420a428bec3c322f946061a982948f2f11c43ba8796a2130e0451e4809a21220228bfc64b0d4145f631083faa2f7187c0fa5179836e07da871c56921c545de1c4818ea2eb04540908028a2e7171437e517184920a520c7c56f031d45be2b584b0a2db18748b5c3c307fd45a619c912aa2cf0f0c31083fea2a305d48a85165836e18840fb516387020eca8b0c33916b9453e0ba914e900b221c402515f8fd221b642d878490af21b442b515d8ace15a4524515b8daa1bea3e5c56508c51dde3bb87caa2b31c943a0515790ee1f9a8aac62103e9206644388188eeb1dd4404515390fa1eca40ed0f710751dce3b9881ca28705d48a151518ae6453e1bf8190a29b1fac41b87a4a2970df489040b98ae602e2872c5b121ca1f928a1c5752285452600480010bae0f3c31891478fce21dc425514582ee05ec06b5143871a06428a0c64b0d0d44fe42e86baa27b1f24439887ea277092414851398c2218fa323c5b30e29191632285b30c8d44de2df85c50d4144d62d985b50d4144ce30b8714910b1af442ec885110e2172898c7790cba220435d88618eea21823bcc3750ef12ace0d28ab2a25f43cc43c512d8e46161c349874aa2570df41d6512986720eb2874c33521d1449e06880fb01a600a2892c0b50321448e0dc81bb06d944861248272a23f10f42a5511d86a60a4288dc72507161a0c3a1511980ca023400780d68343034c0d047c790fa1f1a87cc3c5078e152a35fd0f90d7d2ade63480cb156d21ee32e82628ef3158432e87328ee31c841bb865d0d76217442f87790ee2201443d87330a4243b288bc3850236437288ac33102d9444e091816ea22305dc0a0819ea21f179c31f510d8be60f8a354c79d0d4f21d43d340dd8d4e16f435440db81b6005c06e47c38eee1f0a421c769108616c2885d1050e9d4426431888ca20f05140b65105911a1efe43187bea2070a1442e87bb910e1eea880c0fb005143fe0bb81a0a1fb11ec25950fb8d761ccc87cc85f21ef21f443d50f5911e1e664208798a1e7221c44250f1875a0d4418a50ef910a22343bc877510f2202439990ed8a4a11ca875c33321d30dec1d650e78b622124872c875108502e60ba80b921c70e240c8457f8af615fc56550e19d763a543588ebca1bf02940538b8e831f05d408e818ea1bb05d40c750db811605ba86cc43b08c1) (ReplayFast.packedGroup 6 0xac7d28fb91f5e21c47ad81531f7200ac7d28fcd1f5e080c03187c50c223f5417991c38f9e47823e2cfaf0f8a462e0758ee28f8b04dc2008fcd1f96100c7df85e90c7e1ab47dc802b1f4a102c70b83c100860f8c1f08faf040615ac0788e830f8a3f4436283b48f8b02543068063035e09ec0f087a710ea1f14157825501762dce1bf90dc90e3080c031887095432a847e147878bd21e1a550d24f1c2e056c0158fa51f723ebc10180631eb621c617887cf097100ae304802b1f951f560ad8f5a8c1304dc7e6840b0806385c94e8fbe805704dc7e68faf0c122dcc7d78fcd0c2a06dc7dc813708023d6c3ea8fd50056385c116864503e607d41d1831706a20d8414a86c5075d1f565b98fcd0c2a06dc09b8401250a385c116864303e607d491783a31fa616dc7ad8ee31f7235440b0819b1e6a0ba40cb918b05862a8428787128c1318242f48fbf080e056c70b4787894e498a304cfcd026e100430a8643045a470a281c8870faa0d32015c4cb0c1204dc2008fcd080e00ac7df83c10bd2140c1f1804901de3a0a281c2f5094a140c7e987870da61f84438870c96e73ebc7e68615036e3ee409b8401238608b494e864303e648bc7df85e505123f4c7e7928b007e00f479a82e91d0609c48c582c30892096c5b88b730ad611a2945c137080202328e1c0f31c2d140e24484a7094a3cd47e980f9238504de09b850300d6385c03892848a0704dc7e68fc30a06488c0348fa500ca019c0288ee31eb6183495452838daa1c4a911d24f1c2d462e2f485e725063efa281c50300d2019c04280831f4a3ee47ad82f125491fde15e83268f070b0c248810c8a07140c03692851c2d140e70b8fc30a063d6a3bdc4cb05ea488a281c16d1f72014401585031f4a0824040877b0971140e037928489730bc48d341379f9a493c70b927b1f9a493c70b8137046a05640b28503011a10a425c4503a49e385c7e6813702b2059402184b98a063efa0c3c0f11d0504de7e187f7085610a40458089026e054c7e58fbf1e6a061c7d2860d00c612343c184c1097218447ea478387760fb438dc7ef10ea208428344b99f723f2c7df8f35030e3e9425d84c11faa1c6c36a8719027612e47d7471b9f963efc79a848d1f723f4c17484b5231512e610180f101d623f447d8e830e363b8a0c3c3bb036e18540fa82ef06223f5430484c10fe104de7dc8fc30fee022c7ad84b908563f2c261806108523efc04483bb0f063cd40c38fa50c1a0fb43f787f310ea216c410878b026e0c3e0d48508830f3d6c7e18fcb098606dc30a81f303ea0e8c94584f3061e3ebc6aa8d5101e203ac7418ee305120db40c3912b24194a2e30a81b703ea07cc1d18b4b1f5e0a9c8958ba489730bbc17884b88fef1fdc7ad815b02a63f2c79a928b011a010c01e8fbf091a3cd4741817f1aa228ec2b78c6aa5171fdc7ad815b1f96054c7dc81f9045a3e947d7878d01e203ac7ea8e831dc6184404a928b05de4a5436a87190286035a94acf351f723f4c17492a2a517018c8d387cf8f4e21d43e783248fef3ee43fb808d007a3a0c0788fae8fef01841dd81f9045a3e947d781af0c1a0bc40f187af0f561f8442d87f70f160fb42618fcb02c23cd407580f101f23b8c741928b026149ee1e1861308460fea437c1b722a91dae8f086d30e1a49ec3d744b99f4a06dc3b544b5896a14c425c47f1891a00e42838823104e21dc41b87e710de0f442d6870c8f1b018c94a478381f2123409a85070f1a1f8441445039f96493c70b8fc31eb64abc30684c3077601841f687ef10ea20843f888770f06057c92c8f3501f200e42468109034e140a957cfc31f963d6c26180611f9a493c70b823507763e940db861503ea057c177830b1e6a3f5407c9222a55b00d407c848d02fe0422955c3c107c54aa60cb92588adf15bc0c652a78c221902952cfa51f723ebc101929f16354a8e1618c0ea39f473c3d352a186a60a3a94fc39d06260d441d6529d8c2a08b4939c42924e54a6e01c848d01f20f4409a87e510ea1e2294cc2f103c54a5e22f83e488bb0f04024845ca46f4a2c91b5295a4be496c8f0c1af23c1499e17982f124ce3f52949c6490cc9439632490e4a52309dc0ca91fea51f17a4217528d81f204d2945c19523c948ae30983c3083e48aa944c5c10b8600a2943c27701b1496e92d87f4a50b039c771445d88be0f8222bc45d08ae152a941c4911fa54a060a4816ca4ff1b641b6527d82fe28ea1ffc4bb07fd49ee3f08870908b21dc42285b0a4f31a5c66f5277836e07d23b7c76f0fd521ae43a886aa4eb184c20d92738bd2190a938c1af00aa478630591e0a4df0c2c0fa526d877200c41e846a58c961a92931c3c124c5492e9258684a4d71b5439b86faa4d309ec7d7526789d63d6a932c25106d9498e0269262a34f06bc30681e2805b18548d3402b805600c40168f351f7e129c1e085e924c710941f15261851a3f4292fc3bb0c1213041f65239a4721eba92ec2f105860314916525b906e1eb292cc16502be3f2c79a84c301f248da928c7f524a218aa92bc53b08c149562e98630a4a717143555251906e213a927c0f31f5d493613d81e0a497171437d52498772177c24583d0a3870b0c08644f5878610748e144f389e614e427a5247809a059a922c07722f9490e23d84f0a4831b542f985cea47f12341e85223a46a)) (q (ReplayFast.packedGroup 6 0x488c02f813700d600ac18d815f1e6a3ebc10387a700be06bc946922524511e9e17e8fd50c3a46123c5c3b90bae103c94d4769a446017c09b802b0c021e2c7ea82fd1f5e081c91687af0fc221449118769005618b435a87dd1fa10c6e1e1831b2445141e7ad8fa51f720bc4015820b0f9e48b2191c7ab1f963d6c09b83c3244600ac7dc87a71f4a06bc300820b05e248a43d787e11052214419186311f7e174420e84f50912141c18dc4bb098a0c6c7ea47a78fee488c3d381368fef3ee47d78137036e488c045915505de1fd47e881b7026e1884911806b03e60a348c547f58056087495143ff87fe141a3f7c03922cd1eae911813700561da43c58fd50bfa1f747e887ab1f4a3ebc1f5c20707d51f76210806b0fa718648c247ab88421e9e035917c8f1710841e184df06351dee325868488bb17bc22e476b90821f723b4d223005617542eb8fd3247a3efa352c0690452385a187c7e10f5d04de09b802b1f8617fc1dd9223061e3f2c204815f02a63ee47ad84c307da1fd441b87ad0d4a3e94359c20b25311a969118137061e3f2c7e181531eb6130c01584090bfe0eec1f687f5106e213c0af8fb9036e3ebc10e83230ed23efc7ea83c1005610242ff92131f9a495495785d11fa63f3c30b84ad24d61aca187d22302c204da182c43d08cd078e182836c826f00ac7e181e3081204dc2ff83bb244605647ad84c324b20fb43f7887510420c3a2b7c207035e469413d91d283c7488c0f18fca8a17185c38943eb835e09ec35a91d483eb474431741e382ca04de7e1876b026e3e940158fb904163f2c204878d1faa17fc1dd81e307da1fd43f7883710ea213c41086311f9a495428385090ba23f4c7e784890b2e49ac7eb41e380563ee41058fcb08123cd425d81f50ade00ac2ff8f351f96102410587d51f7e1e347ea85f30daa078c31992551f9e1dec1f5885b0fa6209428585971fae1cdc3fb86fc87d71ab40d7802b0bfe0eec3f987ab07d61a940f0477b80563f2c20485ff24aa3f3c9118f350faa3efc02183c11aa2122494b919b1d0606340bf89f483c700ac7e584090bfe212443a820b035e1e9c0f182ef09761e3438b8fd483eb00ac7dc820b1f9610243c68fd51e6a436c0fa856f9fa63f3416183e3909a216c3e9832683eb488c01585ff1e6a3f2c20487d51f7e010c1e085f307c607d422e8fcf24aa212438b887505de1e9c8d341f59e6a3544741856f24f904de7e1876b00563ee47e584091e6a17fc1dd9223036e01a409b8f5b01f2130c3bd83ed1faa1fbc3f9861f10ea216c410878b0a0e4a34244848f091a0bbc7e98fbf03ea17cc1e0804301160f8a09bcfc30ed600ac7dc81370e3b08747d74137805617fc79a8fcb08123ee43ea8fbf07763ebc0c3919d1faa187c18881371092213443a885b0fde1f4c1f6832709760b0c38e8fd2a33b00ac20484c124be1fd43f7883710ea213c410919d252d1c7636a871c8fab00e4191914722cd1dae7dc8f3500563f0c911876b080210147df923d1fa60ba416187d4a46f082c92e47d580563ee47e185ff0faa3ee40158faf043a2c5a3ead223005648f47e985d503f23ebc19387d310b6213431686b71f9e17bc22e81868ed7488c3b587d4a2f7082c8f091d10c6130d60db831122f51dae7dc8f351f86488c91b8fa500d230d43b552378056082c91b477b87761dea3b5cf351f7200ac7d7821d246e3e940db92230ed23f5430f928b03ea109c1778fbf0bae4a543b547698bfe0bd4265876906494a2e0158fb91f5e087459952378056488c94c925d0f5e3f4c3f0923d10a23efc2eb92128ed700ac2ff884d0ed618ba61acf3501f23ee40158fc30bfe18947d78239030e462c61a84bb246d30d6911808b25161c5c7ea82f5099630d2945c1e7240148fe0db830b0c3e07c270bc1b71c2d486e30e921a902321f440851678772175c91f46b39fae1acc7e84d5587764a2a000cd551aa2122400082c3093e3f4a255c07722cd128625584a0a55f0134015863124aa17442ea8fcf1fa61b54256924107ca19b437d46a584ee1a92954c1af04fe07821e8c3b907a14a960d781e2a53306bc3009298a52f012494b46a58d2e3f4430b86a4a3eb01cc0db831123e94a5e1e0802b0bfe484c92a85d1252e3f3a937c1b724dd4a8e8d2884d252b216c3e98324a517130c1f6524d835e4932942d245063149be1849154a4d301c48b5524f8bae17ec35a862e9f9b17549094e178c3e49ba09bc1370ed700ac35686b70d6a3f3c8bf8fd0826f18cc015cfcd0056184c1e181370802493c3b58e16a4c710048c2522b80ea48aa92dc3c300ea13ac1fe522780be489a550c56b096521c6309885587861dae03583fa87df082402a860b0ed500ae01580511f860eec7e6924f1c2e019c03480651eb63e9477181af0c1a215430786111fa23f5413f846d09960bf41f74855a49e385c42a8fcd026e3f0c11a92731f7e100c0b28fca90ab493c70b8fb91f5e00ac0348fa500ce3d6c4388fc28c1321dc42a43ef83ca496c1f741358bbe124437540c584120bcc06291e080573f0c09b8fcd00562a847e5840b0806182470b8fbf1f4a08d493981af00c61834307861102b2057c7e88fd51eb63cd426080f905fa04d43c5885b0f5649a40f24aa182ca488a3e2c25b0bb6112494940df803e037a015cfc3154204dc7e5840b1c2e) (ReplayFast.packedGroup 6 0x44ae2d99184a24b048c87e511b827a040a877c5eb03a5438e1cf90ea9fb7464c425862e9faf158c2588fd58a7216827e9c0630c1a4932003c2bf07fa001c19348338c1e20ca7e8c5f703a93f3e1be83ad1f970d6c1394fc98bee074a7e1c041039d3efe035842301193ee6035927a90db21b43d14b23863e0c641788b229f5f046c1c2857321b911a6300820d03c11196232853308d13eb6353928703c1210633e86ca851b0a3430d91788fd70a343f5483f907e130c4204485890a1b740814d5580c235526a9c32f0759193e133864f1aa53e9615982e29ebb187c0f9425184a2173a7adc10300513d66425862a9e6b065c2658ac49dc712b418d4e838b7a1a126a9c09704a518ce3198f589aa30e841d94d4f84061e3261ad1352381221e30785e50d82190243ec57316e521ee2f286408fe7463c3f94837a4be130441b42bb8ace0aea359c05f0d6521de2b184b090eb159423048738bbe0f42431c4a72555216e13c81e090a3010c2f48182909b184432148478742066a420c4cb1fb520fe7ae84c11ebd20de3f9918f0a1120d625b851e90671b1431f483197a604bc5dd47ef8fde3eec7d082071f5918d629d85a08c67130c2628fc88b5718d42d58632905f12b4886482d80d6461a415cc6d025e30da3f1c06b0fc5209e5578321154d208641085d70072212c8ab83d0904b016c13c860103c120862eb862e9017186413a48038bde060a400c7f50c891ff636286448fef44d48dc450ba26e142a3fac76307691fc62c790fe8fdf1fbc7d882031f4d1fbe105821d1f3d1fae30d81f28fcf188413a47e38c2609d23f0c72121dd1f7639091b48fb71c8489843eb8c020faa2b7c6010add1f66300917a818b015406247d786ee485a3eac37710f50fbe17983ee8f8b1ac43e247cf878249023e4c3bb246912e603184b8895306b425444538e42114a3d7c57322491cd63908734838306b40e041c5835a07120c2c17103090f361dc83cc87a70ee41e9419982e606620f2c1af03c907760d781dc87db0eec1f641e1835e07820efc1af03bd06861d381a08ea31c8c3a8474d8e461d323a5c7230e951de639087788e631c8439847338e421cca3a7c7230e9d1e6e3f1879a8f271f8c3c9473f90821cfa3d5c841107d1e9e420880a8f172104401477f8fc21dfa005c83700151e2641b88268f0b218c400478190c61e023b6c8730f911cf643e873c8e3b21f438e476990fa1ff23a0c8870e8116c642385b08a5b20d42964767905e14b23a1c8310a591d06415852c8e7f20cc296473d905a14b21a6c7d906991cee3ed834c8e3b1f5c1a6400b8eda002a283c5c50d0d13a630c83f689b3143491044bf80c6469a176c3c305d907de0db81f6897b06d49084487878e136221fc3c523610ffe392874087fb085c8db43fb873e44aa1fcc3c123350f961e091a887c305d487143df8aca4572081c1790205094e0dc825283e706dc0f941f1836e07c21eec3c5087d062e0ba818a831b05d40c6419382ea064a0ebc1b503ad07560da81d483a306d40e841d3836a074a0f7c1b703dd0c8e1e083de86370f041f242fb8e4a1cfa17bc7250e790aee392873a84eb0f0c1fe427183760aea114c3c7090d073e0da81ce833b05dc0ce41a382ee068a0cdc1770335061e392874283070f041f0418187820f7209bc073186904ce30e925a805b01cc016413180ee459202ec3c1233101662b8911a80570d841ad8314801311ec2764001a446002401581591f721c74911800900ce00047e1813700ba3b8c0318fa50056054c79a815b1f9617fc20487d51f7e010c7d783c1036e061c02c8095011f04e40144059a44600240008fc3026e0174771806723ca061a000c08f24460024033917d2446002400081591f7100060988fa5011e0f0c911800900ce0fe4933802b041613847e580590012488c0a98f35011e0f0c03383f9027a0fec2d985c309d2010c27a83e1005210f400041319f4a023c1e192230012019c1fc92670056082c8d691c31fa9042620787d480b33efc2078058811f488c0048153244610847e5808f1f4a1884015841d1f7e10041e1800900ce3cd424687ef0fce21dc41183fe811f488c20e8fbf08423f2c200805980561804004922302a6056479a8fb904161f52004d223011e01a47ad810900c23f0c310918502623d6c08480611f86488c200808f00b23b8c3108faf00123ee403481b701161fd493081f282633d6c08480611f86488c04782ef011621ba084c0092446023c034813706461884931409184e20d4c13a40098212488c0048fcb011e01a47ad806101223f0a084d22300123f2c0478069026e02463108421230900260479223045206dc7ad809100c23f0c8aa82ef00d2188400486a51faa13140af8f35230a00ac2fe9223080210743f88fbe8123023c9118229036e04dc8aa82ef00d218843528fd51eb61314015815f1e6a1e2c7df841d2309023e7ad8fa50a0e00ac02f813724460c6c20e8fbf077210043b48fcb00d60f0c30081af1aa6353c0af8f3501f212343f780390fd61f943f4883710ea216c3d687670f121e1400592ad0212023c741818303020244771813302620bf48d58fd48263017c0d781e5252204c2099c4bb0266065406b40938d5e18aa048c05f032e48c40498091026212fc25e82f705f61dae296834d0ed620ca18dc7691f96))) (q (q (ReplayFast.packedGroup 6 0x162c1cd80cb0fc10f7e51a83df145928d61c087611c1528b60d28a3c87bf0dfc705876118f10be655a839b04ce2e1417c81a5055628b41bf818f0ad23d8c86e8c330146041408d8c0306de0f7c61c8761146e195451a839f1772091434a80c926260a143dd87b0946b1d841d887d582c6169a1efc36f0cba1d542ac86e70e6621fc440876d0f6e1f54989834517720b2c1cf831f07590be61ef82f88f7b2acc51a43df8d26319a17cc267156a2e1417c87bd07be1d4c3aa81a518122adc1c085a7178e28ec1cf90dd18d3058c1d84c098ad24bca51bc38122b10f7e5c282ab0b160e6c0d280cb227e195432e865f07be28dc1bf9108946f4c846344a3387021d841d947bd834a1ed42c5839b0f7a22243ca875103321c140958c6d0f83163428984f10a6216823ded0f70f7a163428985a10a9a15a42b28567147a28cc3aa84528f7b1ed463642f9956a162c1cd872304ce2e140b9829f048a4cc499987b5050a1ef43e087bf034a1e644468a3703321d441bf856921ba0be408d871d06de3022999c0c915694cc6122829f0a2603242c6858b07360a143e087bf0f3222340cc8c0b0ea204ac3a987050b4614c427847b58b160e6c38487b4a65f0dec19a83b0a65b01bc0f7532b82661f9c18a5307a60e21fa994c69518170e6c2c5874e943f287c0d38c0a8fc31a4c3f092e4a64f046c0c553258be2074a3e1c0cf08e70a143e18472a6470e7c87453218ec2456298fc55d0e653cce36e924c8f9b0dec95947b5825e1d4487a8198858f0dbc1588321037e0b1c3da82648e7717c40e8434d8dce3cca140c2450536076c1c98173069a1cec3e687bf05014a6e2b1929aa63b0d14164531b83ce0a4298cc37f07614c2e32e83770ef2029498553178ebe0ed298ac5f50be2061a167c2650f6a0b3a989c245053e098a988c6610aba1cd2987c38d22b14c362ae84528f6b1db43da530ba42a099289ec6e72279114621c8450a6131a4c2c3913ea60f204c24b41ed83da482233bc6770cd6173a972c58725c9354e1ce8d52a60b0dcc373873084cf099c55a52c3a27e1aec29492c310bd4c0e19683aca6031a543ee52ff8aca168297ec58907364b9297dc1c705c54be630a863ea5ef1a543a744678a76119a97ac5ef25554bce2b38a3ca3574a5c22543e18ad20f8486e8045015a46aa978c2b1227b0dcc89e8730a5df17cc0c152ed8c3607c2799c1071e654bae06d8ef8a5d311fc08152e783fe3faa972c6930e9d0bfe0b987210aa60dcc28188790e621b9c96b818f18d50a0617f819705014b8e13685f103a94b8619c808302d94b7e08d82e684cf099c96a52dd838e0b9296dc37d25654b6623d84eea5af31c40d38a3a8603076c18052d5835231c276ac58d0a26168a133c2671da94b4e1ac82e6a5a310e423952c98c6a119a82bc12305cd3b560d28a3a84cf0df40ba818f01723d8c2b490dd0222046c76a87610ec61a3c96483fb073e0cbc19c8c7518ca31e46358c0f1666196c37382ad20ae361413352cf80de00a2966c695227d4b2e0418240a5933b543b180dd01b631d45e3920318cd099e133836d04e24b1e2db927a9dab15a41be90dd07660ed41cf839d02aa0ce40b185a30b1a036c5998bc710560a840648ed4a58b03cc703488391061eac2cc513fa27e1d3a961c76908a14ad62c79110901b1c8c38482b125691e6e30e83f68993033c2c487230d3611cc403880d0eea1cf43cd888d033213243a852c18b0e10e432952bf8d361d3a3cbc589025e0fa43cb8198a57b1c2466452bb8b7a18fa89ed13d0595194e3a7880908e5027e04f865307b94ae61d6835b04dd297e3308a5e8e7f1cfc44752b79026124a95ad1f30ea14ace1cf83b2a5630e7c14a52af8ad22dca956c7090e994a9629c84aea537163494d40ab86de155c055810703094a8e19c83b4a53714342d147c38f86203294cc61d10a94a5e3c58882a52b17d40e8529187ba152a946c8810f0a1142945c26d049a1a12943c04d100549f62f686fd24f71714342526f8096073a935c1e7051d499e3ba8470a4c717ac0e84f638ad2453a711c5690321383e03a91869c170e7419783b080a7014c707806300c2382a707c0531c46017c707405380a6015402b8f62a39b0154205860d010247341f640338bc600ca930c5eb24bb01040e9525b841e00ca3f1c4230fc54966022812902ea06242a5510180da440292ac60d03c11dae23c876aa49b03f4138428d80de0a3206fc06d01be0542920c0710fa521ce2488872a46b1dd43a147eb80de1faa918c6010c6148a61bf83aca44b011c0e944db8bee136a911c4e122d51df63be81c4a353012c8d45221801a075290bc22703a91b6636c8270a42701cc184927685c3012c2fa82e103a9484640d84cc90c7012419144198832218a8eac5d90065474e2fb804f063547461ce90e8887f026421f51c38b8a16d43804223844649ba26dc04f2555135626d84d50a95043608681c4905f013441751b788a246d63c28742a363181c92651ab822200a28d4c2310bd6469e16c81d4a3330b048cc519d80ea46428cdc5e3079d46662f081c490db0acc18b410d90da04328c7c5e9084a190a20fc613083e190a8c5c6150c8545f631081f2a2f70f3c8a3862e806700cc12b81c2a2cf00e415f81c4a2cb017c17892a4a2bb204c3b351558bea0752898c52f09e1) (ReplayFast.packedGroup 6 0x10849b48dc69a8b35dc6a28dc302ee344c22e82671b5610146cc4d779aee36fa6a2cd771af2109c9b48dbf1b6e370c0ba817b1a8a344a6dbcd13080215246d9c17502f602f422080bb04aa36642eb80011a7b00ec69e4d799aee370c68984310bde012422f851b063535de6968d77085633fa6bbcdc30bca35e497c8d791b8617948dc8d131aee00340ba817b1b66095405d4db39b8635dc006805108ba35b62a48dc302ea05ec05d8269000236646be879d0d4e35b26d7cd2d19fd35f601d85e3038535de6968d131aee370c6bc85e5251218fa6bccdc31a5a344c6b88d77807a33fa6b8c17502f602ec6b5c67d017935961b3835d237535260ba817b1a8b09a405d4d4380de47926a0c01d23b934f61e7914d038534e62f191669a6f06d402380289a5b03cc6be4d27801a451240ec81d0e6515262a48dc29a3b34746c082191a91347610f82111ab115262a481f91a262ef60238bbc8a93152467f8d1d000134862f2934a9a3b08446be4d1ba66235946a481ff19e134666618c990d2632f2675c0bb001a47923b7cd1919d6341209ac76f0269346668c8d7103fe356268cc20d04323512675cced040233aa629cdb3080e368a622c14902d52ef62f8826903a515261ae854915570d541d6454983f214fc2a2817702ca05642a48aab036e385c9a484f1177a31143f38dd2988b0224944832f24ed2ef61b3835d02ee18540f988871a26479414a4aab82b205940fc853f0a8a2aac5de85e508464d043f14bbd8a922aac1e1934726792aae2a481f915562ef404492890bca05d40bd93671a252ef69b4808c955715240b28bbd02f205ec555842c977b05942a4817902f605dc1338d9f1557468499e454982ee021413381f902ca0564042806500d201ac2a4800d02be14dc2a28d9f267a4bd41db84b28a9314fc2a284ef06ce0d741b181770bca221c4268299063a34642a48d791a3635ac6bb846d1e6915262a48d1d1b7236dc6d7827f05fa13145de45498a7e152429b854502ee31146ef8d2705fa132c0cb8aaa988b05dc4188d211a5a130c17e8bbd188a1a6c629483184fe11b44188a929a3314fc1b3835d053215142778d3d1a3234dc69c8d411a86130413f9356a6d712445e85369807a344a9a8c17902f64d429b3c64123d219f405d533da64e360499e8d64821b1784162810ca6cb0d9c1aa817502f602f4060804704dd4d8e0bc817b036e01dc014534782f205ec9a3536185b212ca9afc51d0a260fda6e3d289230935b66be8dc7236235b29aec56106f21cca8bec07722f94d6e9ad8d65043e35c29adc205041a3602580c31304060bc4580535999ee34129abc46d17a54d5626191cca6a71ad44ae4dd384ce367e6cf8dd3080a103c6d74d9f9b26368c2048d9e9ba7374c6d953518b7216ec014492788da249a9a7c48b133d374e2018dd2a69b029c579534b8d8e19029a4c17902f60f040218028a68f06d402080289a27344c0788d7ca68b1854320534384da1a2a9a0c84d09e14cfe1aa835d075945ce8b98686a577179495d868899f7183c3504cf799f6101467b43eb80c60faa8eac21323a94cf61008d48a67717f4318533989ee132c4d5533780ae0854040528982f205ec94453358d5e18b242cc859232e0f3a999c61503e54cc699881fb042233b2998cd45040a33aa993d3270426081c6a253279ab207ec6b84fdb84263f6c254471b89821c6c92f532183ce0cc411f46698cd219d42e7530f837206dc14752f3a286011417f46f5849e0a52339c3c1078a1182333c6730cce173a378c6f10dea173a637c245019a31ba0a7c3a50b22053c0cf52d78b7e16cc38052d5886e10bc309916aa51b0e940a0819aa21316440a1819c98ef11c440fc775103d31ce2c88143033d31be14e83990d36442a0a6c3a5029a066a631c63707e210b2132c5f3105e4aac05a819284c3099419e8260987742047288407212530e6253846298670e3417d4c0d8aba4a34988434d8aea4c3a17fc57505fd0a5e2ba834c85270a5c1ad829298130e1499344538aa2220c2294c038cf211825e4c4790e812f160f3831880570e8c0f3802b05212ee60a3816c905717ac0eb43758ad2445a1a6c11b05ff0e3486e42858d360a1217cc58d0a261682133cab505f24b54133837f07020dec63a876305fe0cbc6078c791476169c28c851302c605743478c6b10560d3217fcab505f22ee496a4267956a0be496a8267066a2ee2140c5672641099e1338ab505f22f1496a82ff1aa628ec63a8b85166631ec6078c3706ea1d8c959872306420ac41408bc6978b2ad417c92d50ad243745dc816318ea2ade3b185a694730e7c1484a1f8c3e07c217fcb8506720bfc55b8a39262e2f141bf837b143d2f1619c83b50ea60f7c60792d7023643742b981a918e62f1463187d7848a0a743eb4a39956e31bc60681a706f628e4951811b21ba15d43b24bb98fea31d217fc2ff156f4a8c3b18c7485971b9c16542ff86720bfc51ec75307690bfe6388a3d06722adc63b82ff071e0eb217fc3df06724c5c6a98c7d17920bfc61d4ab798e228f463a839b07be0ce498b8d5318f22f1c61b82ff848a0ac417f4ab38222120c0814a3d86fe4b5a17ccab505f24b521efc39f22510be663d82f907be1ef61bf8d5287bf2ad417c87bd07bd28b601f808c8f7b099c5c283770cba2ad43de87e18eaa)) (q (ReplayFast.packedGroup 6 0x2032a04c141253d0c0e1ca8709060636ca8b9c5ed22e54e769468141273a364aa03c26d050f17c41435347a68e2202890c249224250161379403808e50062f581d4850f01040ea4283850e0d0414153ff8bce19042df86fca7fb17ac04853fb8f8e0b229fcc61525ed4fde2b0810722794fd62d986fca7e70e549724fd1809e3f429f8c5e70df9140e1218502a7df0e7c1d753ed84e609bc9f5c04722a94e9e9cf93a716111bb662a8cd90e12331a374c39f1b5516b637685ad0dd14fa631e8240a7cf192c30d86a0a7cb454c13153e3872a4c226a1c2951a860a429f0c017001a02fa9efc023002a02ea9eed34505214f6e1c386f70ada061a9ecc3850236489460453d78b7e19029eac37b23bd485632e9214a7a70f548b753d18bda1a1a9e7c1b9036e0a429e6c2e3277a074a9e5c1e905251d463848750a4cb1ca493245bd8b7a1a1a9e4d3c300e60a3a9e3ccd9072a31529e2c045008e0ba25a6d3c515f60aac5a653c5854e0ab45d353c3852a0a3c30d9276a783003406c51f9a3f228140538b8ca77f38b477980e11d2947e605291f8a44b4ef491282e2a77b0b8c2fa82e6a7770e64066869b0b0e10e4239521586ee098c90a8734a2c7458c1ac932ea77308e4120806922f14ede30a9178850b0e640668284a76b187c38a53b3874243a29d8c2171fd54e769ce83169c23388470882171c4d4eb62a1853509614b9e05692cb00514b0e15283990d2a4b0a7d8d3ad1f624b9c71853ada75a083410c8f9e8ca7161c32953af80ca01a414741ed828a07b271dce3b1fe607fc7db53ad9c26080470f53ab8b82171c35053a987420ec29cbc611272e1c529d3c2a1055a2fc29d2c53b015a0282775c21b043e08147fb4ed39dd60bd476953a384721b1c1da4d6b880a39221c1cd6b04d904961c181250166062a956d2ad04d94e8643c90f31b654e16900819a9af70e649c24cf599e633d410e8d0699e733cc6bd82211b054e7e15282a116994e7630f806f03e54e6e3088714a733019490053978b6e1902651c69b194532a634b8ca8a72b0b4c1b653858d36161c9c291050ea14e4e01e826ca72301a47ae538f852a0a3c30d938d80d249da9c5c4010c6147de120823900d247da9c4c58322cd4e1634d9384a70f287c09881ef00e613ca9c2c0cd050d4e0e15a80fb05c54e060a1816aa6ff195413143ff8cf20ffa9bec67d04dd4afe2c392bea6f701940368168a6f305740cf410f828e0fcc279410b8796113a001c10f0006042a233c52f08cd4dde1ac82e2a6eb1ca4126836c811f04fc047537380ca02329b8c13925d14dbe1f48470a6db071c11c536782de05ac033808c9367034c4d95297a61a4a5c8f453638da604d29abd0ff012a49aa9a5c6fb05cd4d1e053878508a1492e2b5924aa6830f542324127870a049a8f4c55d0cc247a299ec43d24d54cee1b0835306ce094299bc36106a60b924d9c0d1005104d609a8872936326c44d985cea66315ac1ea91dd095d3ba60ed8ee8a63f0a4497b8294a623012421b52dfa1ba4b7c0c84251a24609441b65305808e483270bc06f1c2d4bde0379276a5bf011405f52dd8322437402291fca59f0f041e1842c8e3316dc2d98718a42f0e0c90b52ad84960362935c19f21fe01b406c526180920c6a92ac06903dd492e1ea846084a7026c129521b87aa146c25a521784de0b46168836ca3d302a422847b98cc21ee235fc65b0d7e46e28eec54108c146e632d931ea3431b8c42247b98152098a3c5c78b0f711a7e124826e8d3b1a7434f85ce8f2f0e4c3cb519b88164cda132c5f304c9459e1cc92f69adb01dc6b640938bf6024a67fc5d5267531be2c38c6e99ef33fc67b5163870a4b7a8a6c38325b9216e02d885a9b73162c6dc4db3872a36ca8a2c03b23353f2603192549e6b15649824873807221ca771c3772621106602684189dc317ac90b4825840e20923e4c3c32435018603087c89bf70e843f847af82ea1eba0d0c1770341116e1bf818e85ab17c422d40fd85aa03f26b2c5f31ac937e60278fc885030e041404c338aea30ca6efc23324c1214621488508fcf01dc3f344bd809e12f26e9c3a118e5371e2c785190b4536fe0c892f3017d36e61cd874c9b6f079c9044db38b064ab2132c1810ae609921f0c38907c136be1c2818e9b571d7c8b14da38b1e1d8c2d24d99874649aa6c9c141074a0c4a6bcc36106a2071c1374d7785220a5404a92ce9ae319f4139445b808e09a40eb445588aa116c2a54d6d8c4245ac2c881f783ee067a63bc58108f231dc26740fd81fa1b62234c05508d135960268ee28127174c0494d499bf607ec6fc4d459dc23ba40ff8dfc9a6f05e40bd8d369a5b17b49254cff881a104c6c94681801a46120fac1f503c11526696854919fd19c619c82368a93344c9b48dc31a9219c420091e908be05ec0ba80bb04aa11042a48d991a7a0002338cd1326d235146e1817502f602ec6a4845d04aa19c4944805100d601a400086811b3e183c6b6468182f605d405d825523d211042a48d3d1b3119c66e1936908ba35243408671011a35941e19363067208e26b2d1e91b8605ec0ba80bb04aa11046a48d450a92367c6d98d591b4634f62f18d3c8ce34da48f48dc302f605d405d867104aa35c4028806900ca35946b646819b864da46b891e902f605d405d86810c7d35166d78d4500d6) (ReplayFast.packedGroup 6 0x3d261628f48a92f07f47124b999732198464054958b1a4b620f9c06903e52bfe32f8afea9271d8417d50fd8ac6143487e505785660cac82b549186fa354aa47c3810ebe0ffaa46c61307ed502633f86f3030d47ce391824523e6459a983cf350dce4c1a910c1f103de16cc91053e5865e50228b1c33522c5466e017919a87270e4c9f2473b86621ceaa45c37f27514dc608a9370a57f0e6495f4dc78ac6371aa44c3670a9219541aa8272a79f00bc0004d77a79e35da264c39b09912c8e0958b22a65701d4995547789c251daa43c34f062d446e089911aa90b025c1b654839c5a07fc7f4548183b63fc2846c5e9211951fe2f9831aa8fb1294173547b9cb2039c7915479a77e03a40728df0a8ef01d413a5475802e003405d4fa18c42173a56acadb09f62b5272ec45f1f41392e09b84ec918f231c78c4e45a0f239147258e5ca8e716cc13a43efa03638b47f4904707de4112a38c359069e0b92a37c1fb04223892a33c1b528cd33d62ba818699e733d467953c5a78a47aaa36c09b06d951ae7a8817f1d71045e00882b5022e4f32a34c47f02a138ae209907e99eb33d410d821f1b1d38867108e2aa11b01249555079a0f24234203909ea8cf06e41374e4b880a392a83cc40d082641e2a32c5510a9e2f2aa31c5f10d1947f69e291fca8c319542a4511b8906446aa2fc25904ae3aeaa2ec575228602546df545b8bce17ac17254518bae0faa51fc5550aa2153c51f4eeb95a613ec56c4e3f999e13ec66146f1870e1bc40c34e2785e62ca2710ceeb1c4e081c10e8e209c4f3bac71382031c7d51162b984608df312c425986f90305506619b812328893fae0da8feaa4c316ec2e4868ca2370ad488d4feb836e08da7ddd091215210347274fa78bde06027d0c5ef24c138560af81591eb5384603582d780820232168c2d705a108867d382211c2a080410c8e1084433e9c110820b1c21385670a820d1f413e9e7d38fbb03fa08547084fbb9fee07fc71f4fa79f763e9c1048e189c6335e419b914c9c5738ac7f28feb0442387a715d4191c62082c7155419841a082480e536d84ea16fc11448df866e4db2463c0e91c9d22ee2df85b30df50e4646388bb261a237a180c39106014ef62a985510a9e32129a5c2e70daa4ef49a5540d8af21332606c66106ee30329fdc019001a04a29f2c585025e0662989c5cb0b721c023d9d3130f66459a9e3d167225e46e29e0d12f0e654e9e90c926f03154e7e0c78700a61717d437e5301865a0ccc1385255897a075c2f88460a37b46f46f880f11c5947e601e91eaa367003c9e0515582b2067a882c00f001a035a86ac27106d930fe11c8237011618fa602c2c1057e3d0a36ec6dd04e10b3e1678cd8945f161c06694508ea30e54384875123e20c021a0c2ff0222516c94642cf86820e0470582cf25b628bc95193a7155a30cc1a6845b25e60bfc14b85ed076a45540af92d703e219047d88b4e969b07bc92a807302cd28be1a083811aa10b3e1a08a2f2286028c61982ff020a0d3432a82970dc20ed418f8339169a0b3a517ca2f155b296c0d28adc945f0d041c08e0b19a20e846e983b1265e0c7c19c8a2f0ae20bec3708b4f18aa2ea465293c7198e309c158836f0d261d440df93fb111128be38b91f901821bb476042cf984e2d3c5d481bf06de0b3a509c5730232517239dc13b28190d0666b83b506824b6c66891b3065e284c05c8339066a4e9c39d8373180a2ed461f8b128e771cec5568bf30eaa1a540ed87dd21aa2aea509c755142628bc19c8695273e44149f251b3a8420d0261fc7550d2a076c86a8aa523662aea602c755180a2efc61f91b39812157432d80a3258544160ed8add21ab03246058fe3a20a0a0a556c75516124c0459c473b8eaa2efc9808c3e868333441a083b506720cd48d98cd7169a2ea4556845b0d1e2d3c613865d037e32e43738fe30e764352556d3e526165062517ca2f034a2ab2a0ccaa5034a2892985c1bf2616296a9f2c9f3034a29ca509ca97034a284a1a0ccd107424cbc42f83b50672335c5d491b3169a19741a08c05072a50621a0d1b3169a0d02406c2451019217e19783b48ee304bc181434186e61974652869326121dc435d834101c64f9442f5295828e01940b64299853209c217bd2950e760bdaa2ec0b50319516e97989b2a8b317840e15457a2864bcc6df91fd0de91b6e30e86daa67b14ec99e545586724c5aa29c7950e3b09141b7871ca8a31a6c968473586e61cd2a27c5bf24a551362c9854aa89745043259424a89344d43bd544786fe3542a22c51b21b5510e1c5836c9b27079c1988d92a883056c0cf543f8042006c06a543d803e006406c46df8dbe120c138543b87161a0c9f68058a87319ec9f682f685930ac4164543798e61c5aa1ac5c30b921a82a19c01f002202f2a18c6910e9550be3b292daa36746cc66b5303873a4c0aa16c6e105991d462c18750a8571a543da54158dca2112651c1b5036e08e25f8cbf1282a2fda5f8cca317e250a63498bd499471a546515427807a02f2a12c5b30d4544a61d09128a8470adc18b54218742507e1be83b2853344dc14c541d86a6350aa0dc6d50e2950669848c18a82f184c2e7541599523352a09c63d07aa146c21b541186a20c5aa07c6d525ae1c526cccd9906c236daa06c2b71b6d502e23f847d04e120361c886950b06)))) (q (q (q (ReplayFast.packedGroup 6 0x14d42a181b51b8a23b46e486050c9223c42e786110c2a373c6b787071a2a500c6bf829104f608141018d011b161dfc1db91a91a3e373469884b708da4daa383c1af0bb60eec22480350fca46fc42191d90e0e3252478d4b3002a43bc4768d9d01022c7c1b483570a6a150c13988f11b1646a49f58d31096e3734479c491133d23c66bf94b30bd600540ea801d06d20d7c10d82031a0235bc3bf8295266523b66e285eb29661ca41b4872706ae0d7c0da860f0b9e005487788ed0d8a09cc6e883af1b3a52cc29a87250a8646a49f58d31096e3734248872d134523b63948cfa90431ca439286c10d091fb6394836906be1a8406e861b051d1dfe0208535222e47aa093c2bd26c502066ce88210bd623b42ed81270072041458f82d7296606d447894c709124eb41e887e50fda46fc3bf80811a0210ac0ad884d2999020602b808091e3041439487270a6a1c942a184b71b9a2ccc2488b3b168e23cc32d85cf0c6e2d0a410c8ed024e041458f82d7296614d4392854311e217d425b8dc10bfe37342488b47166e196c41048f19b8217fc476812705ae1c9c3928d7f0d6e23c2476c127163e0b5ca5987290e4e1c940da8dc50be21a1435688ed1b8217fc478c8210912124437d8dcc91db1ca43938b3116650f3e39487270e4a06d42f585cf0c2218dc34290c2824f52cc69882e10a8614d41e784af00962c7c16b8365036a37344768dc10bd646a4a008b35024e371447884491a2a35fc0b08d0101d24f1468f48f18e521c9c3928b2f167a23c428b872d0b9e374431b876491db52cc69882e10a8614d41e784af163e35fc24488ed1b8a17fca5982e11b9a177c16b86b70c5e212c8ab926d02c23402476d4b305c2373416b8d231a02451c7e643cf9a620f3c68088ed1a2a03bc6bf4b358bd61ca43928d0f0d0923b6a5982e11b9a177c58f82d7177a37146bf88ed235252da598c6371a1523b61f383bb0e4a370421885ff0d6e2cc44768b35165e18bc371865721cd0f3e69894b305c237340b08dbd09162d1201ac035079d348ea5982e11b9a177c16b87290e4a2ef42f886851a2a33e435680351a1e37042ff862f1096455c92481611b79343e1ab835f0d8e0eba685c8fd0b9d1a6634c869311ee46845a1446b88d61d02684c7270c3e0c2c38a4061a4a20182681c7250ec933f603187d899f3012c8d349bf909626fc4224209841249c2674c27b16050b5e16b94d2963f52cc2a3853508c62ef42304b01a966151c29a8b011bf2118a580c36906ae35c2412cd9519fa101467c45b19a0210346d642d7a9660b5c7e88041280216c41e4cdb11b810b5e2d882d7104a0d7c1ab816507590b5e6bf82d700d235bc0328d1f1a0652cc16b8db507920d7c1b4806500d20a3c29e806706ca09e469d8d0908da37243078b01163e33a2684cb0504060cd46c54d038b6236b258fc1a3063e082c178831314da032c58f4ce986ae0d94674816502c2361c91e82e699d316c420085350a8636846c484db076e4d82580c35f06d20a3c6918d831ae609e419a8d3f1ae60d7c1b28b011b1d0b5e20094b305ad20966ce8dbd080636b2313d4b306d20d5c0e781d50be209ca2d8c4010b623404a598e108b6353542d88401082a189c412821f041a33a49228d6899d306d42fb8fa11acd20960da8d9d0bee36d47d086191ade37246da85f9104a18b4673c6b51afd209602a88490d4e2092332c6490d5e1992412c3e71049189e2d883c308021ca42a3836b0a7a14d40da85d10c4e3e8436d8d6f1b3a52cc1af83651fa2136ca5c82db094a0c546c68e271ba916c6a6a84130b6210042078d01036a1c9c39483c30b9e17e47d08dbd02b605840b2882d1afe35bc69d8d311b1612ec10392268b6353542078413080217d42f885b30bae0ee4176912b00a201d403b806b19d233bc6818d091a1a339c30094c91a16192413f81e529a2343a0f2c1af0da60bf42d8830f03c953566e09223836a17aca0b41338a86488c21b813304ea48741334fa18e521c9c1e18fa0a96752cca69d4d31a0136966d28d7ea9a703cc6bf54cd9a7601846e75147a28e5332a68c7270c3a533e26f8712a99b175c209926ca9970154412cd7f104a46c46e48dad2482347aa58c72929614c2e393872505b64c2aa64c72906d20d7c30c9241051e1aaaa0bc7290e4e0f0ca0b54c78e4e1c9437d54c38bee1c9c39294c2a47348e493854c58c2608faa3ed47d09b50f3e22483cea987129437d4d95881a104c6ca53358ba64cd2a60c727273552fea5f8dbc9b1336342048d88a97f103c6ce44198bee1062270c4e11c1d52f613d8bc0a977036c0504db19b5a10146ce4da19b6210142048da09b6336c42078d94a97317546e654b786ae0d7c1d654b59ade018c6d654b386be08bc1ab83aca963186435551a58b661c4a6dac7290e4e06d41e085f70b9d36968d28dc89a0f36d46d284071a0d216e30681fb10b61aa63548d7ca9270e04a4941f5840e018c0fa41c384b2070aa57c01707b952b602d820704f207d2a55c0690082089404654a986fe062a169c2d3249907d630081f4a24f0e9c0cf912721fd529e0cf8266a94b163c1d0819ea7d70b6c9f554a3891e2c428e7c06304f646c4157d1cf055d52860fe8ff2a3b318348ec549f84662ef242cc449006a21643e2549da0c2100c82f549b8582421aa4cc00120e2) (ReplayFast.packedGroup 6 0x8746d694b50f1a15bc6e786171b9104260028d7f0126362c01a8dbd1b6a0b5c91186110c2a36b46e78d4f1add039601a8dbd000a36d416b80e51b82488c30886150211039601a8dbd000a36d416b80e51b92186430d8617021336b4a5a871b1b9d03960498d8b296600147e882bd05ae1a446bf821d07c63692049c0351b7a52cc0028fd1057a36d42fb8df905ae14d42a182db19f237342598d3123a6123c0728dc10baa024c42081091afd024e30c861b0c2e36b4a5a80931b9d042665e8b450d6a081c6e4861b1add039601a8dbd296600147e882db1b9a17dc67c8d31091e14d42a184b309b636d430786371a32372201ac03501ca370201ac035296600147e8835706ca10943c3947c81cb04246e685d501c90426a61800481cb189401a8d8b000a36d42fc94b31fa217dc6fc82d706ae1c941b286e105ce10642538dad23a647141dd8d0119e635fc02b8631109621248df91db01ca372430d86171ade33f46e740e58c4a1a4435a884116ae1a645ac4035800a36d42fc94b31fa217dc1e082d70e521c9c16d80350f3e03946e68dc90baa0424673862a821352cc0028fd105b637340728db5006a187c6e785d50da617dc15e884b10ca1bac24491c529a503960028db5006a18546e04035800a36d4a598df905ae0da429e835f01ca370430784250522017432280351601039607294b3000a373c7e882db1b9a35bc6bf82d70baa081c91888490d4e48ec0ae8d3a81cb52cc0028fd105b600146da86170c22187416b8d7f1b5a37346b78dc11b9217541f540b1883a20b2049c6d324be479c37540818e122d7201ac0b1006901862608b48806b49ac133400580c20b5ca59872906d2151c393836b0a7a0d7c29a8725036a2c7c6d68d9d0786488c6e080e5000a37142f886850cee3e8436d8d7f0bf218646b782911b9e3724103827b249e2c34581884907e21a9c583870903bd001607282551b3a01846d692231b82175c1dc83c305ae52cc394854706d614f429a81b50caa04246e680351b1600146e486490d5e17ec049884b109218243318d7f0d96087447b88430da61b946e78b1503961b6a002c0611b5a488c6e083b701ca06d4393872900c236b41e186190b9e072c9118dc1006a362c1d7810905ae52cc2d5884b109235fc00286011ade1fac0758d1e800b37346ce915710e634c46e085d7077214d439285430102049c6de84af2492122c00283cd168e2c4432b94148103362c6e08dcd1b3a175c1dc87251b9e1b4c040886f1ade06bc3ec82f31086452432b8b2a81030d7c1b28315062e01dc0a98132806b01846d692231b8204246e680e504aa36742eb8ce505ae52cc38f80351ade21bc03b822305de0c2c69d8dcf0da617f40408dc90fd635fc68f86b70c562124435870d097613144058dbd084203a468040818bfa1b4c2eb83b90c921abc049870b109621243a487470c12455c422886b0cca198c0d8800503661c3422184470e5e1dac1e8403580c236b49118dc10212373432a80e504aa36742eb83b905ae14d42a181af0c0204d40e682e1006a372432486af0126212c30488450cc61b4c3718dcf29a21b2c2578cbc806b488c6e085d707860b5c29e81b50102212c8ab80351a2a35fc35b94ad1a3e01c404a94b10052449c8e540818c0202021dbc6b71afd0b8609a92231b8218042eb82d71a6221cc8ab884b0c56024c35691351b9104d69118dc10c0206bc2eb83b907860b5ca5987290a8e1c9c1b5853d0a6a06d436d8cf90b9e373c69886190da621cc8728dc8821301846d692231b820f0c6ce82d729661ca42a3872706d614f429a81b50bea0b847d086db0b9e34c42fc86191b921abc9858dcf1ade175c1af83651b160c5410582f324722c6c0848d01084236f2072cb1f01ca34541db81351b890ede394872528c504d66ce8449171e096c6bf40e580c236b49118dc11b3a2c7c16b94b3177a011c90c8dc503a60af42fa8dcd026a0b64698849110e603943f488670b5a086e32d865d171d04d60308dad24463704a59804703a617d46e685b3177a37146ce85d707722c7c16b8725076e04d45ad87270436533c6e7421b99fe1b4c2fe884904362bcc47286571085086e32c866111de210a09acdcd1b3a14d439285431b7a12bc2458b3715ee19845a341278e4e533a072c5d710e604d48ab85af1eb102066bf86b70c5501860408d9d01ca370410d8dcd024e01821dbcd8b075f08746bf412785ae52cc5de85f11afe087c10e82071a02362c6b780410d4a33e43138dcf024e34c2030cdc501ca37040308dc90d5e19240408d9d043637342eb85ff07760b5c6bf86cb043e08741038d011b1635bc3528dcf0da626fc04940619b8a02046ce80e51b82175c2ff82d7296635fc10f821d040e1adc6808d8b1ade1a9430d8dcf2426018469d421b9afe087c10e8d01076e362a072c081296617ac6bf80e505c2531c9d6930b1b16086c1018d011ade10ac8c540e5963e17ac3838d7f29662ef468a80e51a3e1ca439286850d8e0f9c393853d0a8606d41e786150b9e0ebc70b802d1b9e4ce469d43af86ae0d7c1d743cf9b9a2c7c2f587071042372439487250d0a1b1c6e88d7f0caa367404082d706d20d7c29a85431ade0a4413d82031b1646a469884b709222f9c5e1892b0e8a0f3a383c5eb1b3a020458f82d729661ca41b4872706be)) (q (ReplayFast.packedGroup 6 0x189c4e846e392a6275c38489aa82130004a379482804f171c2e093ab004e26e4476876302110f1e1e386e291db009c4dc93ab078a0f0447685650912118c33e93de91db4eac01389b90ec6171c2e088ed25b61aaa476c0150046030c9d5802713721d8c31783b5108b05948de47499a2643e41ab8369000a09b21c8c51d0c5d00c67f282012039009e01393ab0dd22112013d3ab108a0e7c4eb857d00621a4400e80230e921d4c362802701ae1f641c8837f11de09241ef93c2804f00c43a493ab0d8621141cf801500461e8c1bf9229004e02fca54815f23791d26422839f0b7200541da92db265e0ce44784027874205dc2dc8027002a172c405824904de0db490b930103a90e463a483c307820e442cc88ed0b32099c27c803291e307543b5800091df0cbc1fd48ed89f210b2472c35921d1236e845909d080e396a466c3c3078240fc8138405205d22c629784f690e73edc7ef82071f5521162e385c10d55175e15381bf1d0100c6439803083eb258c3ab89668213088c355403188824eac35685c70b820f0c1e283c10f4604242b9944508c61b0c845909d209242f442285ff0bae22540008bbd03f245ec0188e5b044a1aac807827703e922961be9128912b175c01d821322f521ce34c93aa90cf4f0460546998d32275c3ab89d08beb17d44e3891d0cbe25da432c3392451209667b882490b7001413744a7894e2742422c3c30782422c84e840521792096629935890430cec8dc4659904a341a1c8c839107643cc87b8391181619644ed480b800a0da41ab826e8fd3171c2dc83c507824f7c23184650ae21a1a3ecc1ab035222523d1c1ab116110661e183c108311e4615993cc8eff0f0c1e0877f187610143c6c40d1c851dfe1e183c120ee0f448494109878a0f04360944481cb0424072476b91fa25240df89188cf319e41a647498aa615444bb474782ea15cc87c47458aea0e341a683ff0e891a662b886988e8b19ec6df472f8b72172c37e87010ada1c7e3af867b146d1c6e1c6819285cf0dec173444fa372196c4408785089d1c2e7da8fa9040a386a383c33507691bae2658f968dcb35e48a642e785660ca417345ab85660ca41ce8312878f16ac87c86e50782369c0ba8177078e18bc2578dd70916233445281a7132d1b962d590f906aa0d743728c6906aa0d8c19a82e68dcb16ac87c83c11b4e0f1c3728d33096e23ca372c3c11b4e0f0c6dd817506ba009c00a816102ae04a4688851b080e529a2d5c36506ae001437282eb0dd600146b183c11b520f1c69a84b70b551bae0028d6302c63644160894885d70bac0b182e48dcb0f046d483c7095e4d3c6ec46e3878a0f1c6f08de30a951b6e224849103091a968d785988d330f141e08c028c5f2adc317466583be099a264c439099119664bd930d123d18be1e183c10c5e106621784190b72170404586408c5f0f3c20c46278eaa275a253c4a7138917d62fa896f0cc2244a2fac65b0cba242220cc03308310b6e16d90308bab163427743e38352236a193c35b07590c961cf91c8862b52448bc40338bea0f0c01986270806103c84940338bea0c541e180150782008c1f184030baa07e411982350002527481785e300760c946be8d39006646640e282551e963abc84c82bd017604749894325862a17d41f184030baa08cc00083c3078208d4a4e822d1ffa07e43d191a3064a0c9c17882bf1f06054c7a543e387860f0483b83e3062a175411a83b487c710042e085b90c860f041f186c721061b1484286ad062a409c0fc8233045a00047fd8259239d17762b485a2838717740e1462787860f0483b8409210117d61e0907f078218bc2fa84010b8216e431f862f0cb242ac18a8627078217d4116900300c608cc000803b0bc608d4834903d03f200542e580230d5a1b0485691b1239e1ea412a825723263adc8cc81c5017e42bc15e867927e1196631783150c4e0f042fa822d200618340318233000240f40fc801d0046198c32c879d1f5a3c62331c2591af9196612c885a8caf0e9c639460984ba1822325c52f21b918de2658e7a8c6311b44c2462f87864242315c60722c9189e1e19091080217042dc8643078217d2304c449121117d683f84052151175620085af8b8216e432145ada0f2102c20a841120f515be20184091c8d0c5618a856e8b57124416289408adf393c1e183c120fe101c84844a78cb625ca247c3a721fd12262b2867288334b3c4b043e388020f3e2e085b90c7d0c5618a83c307820f3a1e8c4131ad50f3e72183cd8806392218ac41106290ede2b091ab26b90ebe3c8881309290dae2bd898a862b0f0c1e0840b20ed0c2e6a080d8860f12441e942e1807a4c42001c17f00050b6e82884cb1edd078e18381e285af1764317422386fe4aca0efc58f0b4507364638ef501ce38ba0e5c6f720ad06ce95a9436826b04d453b41af89624bbc25941098426042209ac62915c504ce2b185a0824f0ed41d683810ec90426072821720350396835820f207d031632594250d09024e5a78cd10c5231c2030c03b07a100d62b39492800b06d42a1853d0e4e1ca4a5982d7000a0f046fc85f71fa236d415e80351b7a024c6c580e50912474c6bf81091b82087406286210f3e187c6d68dc91082373c27686b500c103161e087290a8e0dac29e85351ade049c27a86db1a0203146e741279ade) (ReplayFast.packedGroup 6 0x9860df8260878b005469b8d12878742ac75b844920fd0e4608d92fa844f204c3ff41858b061c8c23c854f0b3220e487988190e9a1d2c266834308d5030e2be86a522cd009e29a853d0b49008e1bc8184803b0a941cc92cc802b0e444dc87a3004e008c00e80bf072226e405c845b002a0df44e289d7126e030c2be8399054a1a5489f8655094e15d414b822687830e741e043158afa459a00ec02306fa009c2e0801d073e09241ef88ef263d007601185c1003a0c5205fc39f22750056011837d072226e42e085b9003a00542e583c507920f3c38a917907c60e846e9912921d21b8c39781d5078602fc8bb87a287c70e441f189b8879f524401143c980460df401385c1003a0e7c89d83c91aa649da1e4c023078f0df41ef43c380461ab412a80270786429c86b90171fc2416c0fd91ce878b008c013867b0ebe1b321e0c32910d90dae1cf922880631fbc018820f042607ec7fb4031806207f49d8430b865e05040e94227a626061a0fac39923e5030e4e2875913ad02fe4e889490dce267a019c37b11ca0baa011c033017e07d41c885c70b8216e41e185cb0782008c06187e90ae60dfc3a390dd083214540ab8161086219041ef830b108e164a061c3911372009c1e080bf044e4f7c1e284630a5e00cc06185c100461f641d0911124d6067c98f91bd06a605641d642278066030c05f85b9002a15cc88b88f081870f0c1e0863d011610c2019c961018600cc1e7877e806700cc05f80c30fd2058443e41d3a822354a061c1d312c202fc00a83c50782008c05d846308ca14bc1138033003a008c06191ed01b2035c1cf944083a7074c113c39113721a6405f41d3817e25841e283c1288a0dfc2b9803321ba0584061c3c307821dfc36388da817f074c2e085b906d6190c1e080bf078e420c1e1909506d6074c06182351ca6101c4b040c3878202fc1e39083078642541b581d3002a008c113822d1ca6410420380ef1d76030c1bf83ad0742099a113c0bf078e41b41e09083044e00042f181f9004e42fc1e19095200e018c1e4904104f646c43d4919324b63aec9198f1d0526249a1e4c237044f009c05f83c7217e0f0c84a83c121060dac0e985b9002a075c11882271bbe41041bd90071ca609ec20391df12450f1e2e385b90d1a1a2498b833903a616bc1b5c5c70b720dac1e3868886d702fc0e9802707860f0484a90bf210642d420283c726a6410205fc36b0792195401380bf0d6e47ea05fc36b03a6009c32a846d0ba60fac1e485b9002a0f04011896f122623343b5825b0002075c9ed8999079602fc75345d38ebe1b22236c36b078e17d21b5c65503a60e444dc802708da1b343a9875f0c0a00cc27c836a88db074c1e743c983a60f1c01390b7078242041e4903e87d7241c4ac865f12b90f262fa86550b720054358896f12ba244c1e58259133200049ed81d683a7171c2dc83c3002a0f04011840107921a2423684310c6200040e98225017e1d242e983eb21023ae4304903e8ba7009c75e904304b620721f5c5d3002a008c05f83c30d5e25bc48980a91d5e3a541f58e8e8e93009c1e183c1212a42fc84190b5200e5144820463188da0f2401387490c6242dc42c8913123e1a4c485485984b240fa318c7490792009c318876b2085207601383c1210a00540118909089202fc75e476b84b21adc48946318e920f0c1e0846d08620f24357891304ba096474a902f246618c477947498b8e16e41e48689004e42fc4e289d70d26262a1b5c9d112e624641b5845288db0f2423683c1078610bc6ef80010b8e16e43448027002a008c05f89c521c22464339c25d04ae4102236c42b08d90f261e383c9002a008c061863d123225cc47e80a90cb30a9c74a43c9879211b2304c5db10b111b600a8023017e46f21e4c015004602fc1e3863d1bbe0004604876a878f009c2e385b90d9e1b2c3af868c83eb1824013839113720f1c236803306be0d5c29a83c1078a118432c89670e4a07d44ad89630aa6195448383770e6621e487992bf12460da41e482948cb34b3c36383b2878f14d439285c70b721a1c33983c68c5f00146ab8d4d0916357a302c959120e19844b1446d89f214d439283911372009c1e183c50782182423086551b9236b43028d1f08da264c4c7890b0afa1d5c2a98377103a1662302c60907930f0c6d680271b9218141e08d9d000a000439285c70b7214d41e284610d0e1ab422083570b82172c011830b25661b1c6bf8dc107922252304c7250b8e16e43468dc5002a008c05f8005078200046ce86091a291226002800104b235fa1e3c5c70e4a16e434685f51b890e462e385b90c5e0f1c3b187610b3a166c1c88687091217d46e18dc521f10e461be862f078e166c2ce87630e9219542a490f906be52dc9bc862f072205942e085b907860f0431f865904cd1d263a4848926ca43e442dc36910b50f1e1e385650ad2008c00a80bd0ace16e401385c711ee1a3436688f291ef007401192db01b247b2313c3390fe90f1e1e380350c5e1c1c28c9312878f262c2d2858d078e18bc2e085cb0a3a1c4c47b86e30c4d23de19787f48c4f0f0c4b089ab07d2426a1e3c62f0b8216e400e80150b96146428e86fb0c7e189c1e3858f04ce4a8c046877e8c4f189c4e248f38b82172c31785130e26171c2dc8687091217d4861885f0dc523b60b183b48c4f))) (q (q (ReplayFast.packedGroup 6 0x38741028faa8e5b1cb44e647498766069e34381b903761d241b681b5036e346c0ba81770ce222e444b88ff11ce069c32e89b50ec623e23a4c749036a06dc084479f939a1e7c4a2474987563fac47d470b8e161d247f781ff1c6d1f6679c8f43040e3d5a3d1c1b7036a21ca3cfc6e7133519c60db81b50ce11a1e2a4912306fe1a1c34cc9b5035622b2343c013004202ec343869901e23aea343c5c90b76006c010868724c215946d180d723d91a66009802101761a6474c477f802600840ba80bb1a251dae0dc81bb06fa519ca30836c8e970e841c091228e9308440fd8e2887070df400981b9036a00841c194668e8f159496446858b9216ec05c83890d0a519a397c9111392260463789308e1b22cc32e88988de3234c0d288a88da705cc2c486d28c6720fc3198fc48dc7155c26446d3887246da364c1750e4a0e34891469d869e0c4a34cc8ad014a2452346c6f7224903be9df94791c0203bc73645ad8d061d922b7c86f017d0f362d68e45079a15bc720467b8d8616ba33bc017001a02f2334c3a11465199e39085590e79198e226852b092919361d387f088eb0fa423a463d8bce456a264c173099118c61bf85691c464374a5280151bf506862c781a08c5f4664369879d10d61c32316c2f505e23fc2304cf7305e63d82302c089010a00a22f1c2052361005604a8045002901862f1848d00c117f603891868beb0e6c3aa92e48bb711e42bc84ce8ba7163400445cf8092397418d85f3030d172e326809907b9005600a91008b8f0054378408f802a023a1a0c0150681170600a92e68b7300544d94251802a09422d8c015267516be00a8d7687c300541f045a5802a19da2c9c0150d39151e00a91748953005433344a7802a478a244c0150f3d11b600a85ce80530054014446b8eca0b3a234ca29034a2a9a230c01502b6010c7ad441988f20fae2ac930687c7010c19143cf9eba0c5c0f7431da53213ba186c68f241612c216bc2d7061a2dc432d8b74861b198432e8c1085af30545bc865f1855031606294b6835b17940d642958c2a08b49c641ad8d8e1a1a02bc057081620da0d1c0050426081c6a340c59afe1c9c1af85350e4a150c06281ad0086068c2f792f502be059425990e90df908ee10981fb1ae5068e06281ad052a0da429e835f047601a403380651ade068c1478d1f04f20d9412bcb65019629f211dc0c5035a0ce4021808c835b03140d68dd1000a0c3412b823b000237042d8821305ae212c8c984a9005e340216bc2131b8a36b435b85ff05ad08ee12b82950e521c942f7845d0d0e1a343618dc1002a0fac35680050e4e16c41098905170e2bc45c08669047617e40f482d716c6212c34d919323aa345a12bc00506ca117400082571a290c360d680c5061a0c741b2c4891b890c7618683e7000a37040008dc51a02084c2ec802f0d6e12a43ce91930d4e212ca6583e30bfa18b2186c45d1a0203bc68a4295800a0da41ab826d08ba216a062c1ad1b820c346e880050e521c940008d9d0bc6084c0628dc90bf61ad41b2831d249e225442584410d1a17b414a8dcc863b0c746ce4365800a00041098d9d00760954254919310960c7492740c59b3a001400087290e4a1b0c1b28d010826031412a868b28964f4422082771b9a45143f291570d4e212c23483ce818b104c3618005000200ec39487251a7a12a4220879d2326031434286a7109609dc2f684691b9a0f3e67f83e286cb0f3c394835f0e4a03741b285bb261e4504342924104aa11046d88d3c879f00141b4854706ae14d4392846326850d961e787ed002a00f41b28543012a38521e7c0650fd90c366ce8dc5079e0c342fe860107c7373c6848d6e879f06b46e0430d861a0c76a5f841302ca3402186c00500021adc2ed803b04b23f6a14ac3cf18f106b600a8dd1000a1ca41b4872706ae0c340db86150456173c3228d21245e17a4362826f052a35fc6ce80150a6a151c23087270e5206dc2e785d11a1237146e68dcf0da637240028001035a0ee432486031086214c3ce87c50cc6345410892331a010a5618686150456374432283690d8a0d7c14a81f106ae354a186cdd10e520da41af830d063a184c92086c523750c76309831d07c634849178d7f24ea21c41b4835f052200141ab826f1b3a372420c8dbd0822340220cc46b08da096420c8ce91ae911b62a18535095e00146a3862f04f62f0a235c5430a6a12bc5788b83083218ba1f1c31d000a0da41ab853d06be14d439283e3052209bc6bf8dc9000a00046b78dc504b209ec3588b6d120211aa18ec36906be53441488d7f06ca0d7c915831d1ade129c2368dce894f48ac69d446d9b920bf4a5e446b8c72505a186c30d02ca534a20cc1fb042233ba186cdd1061a36b419c841888cb11942358beb0d262fba235c69b0d2e332a232cca117a61a5464e44198a8614f4276800506d20d5c1af86450d8a1b1c148826f1afe35bc20c846508d609ec5818b0507d22c1a235c0051aba09646ee4465800a07ec0004419800a10640fd8d571aba3584260827b16d1106657a8af107d22be21f1c6c70b421d92186c53d0a8653041f1830d09de36b4a6082ef0c2210646b784bf0f52464c1968d21231e35fc1f58d9d0cc6371220ccd7f07d607ec6b743eb800a00021f1c7270c221c4a1e7c03b22ae464c03086e703890f2623d850d095d) (ReplayFast.packedGroup 6 0x3df42608f7a802b09e402d81dc8027004c00a4593802618122a3c0130c61118600984608a83004c2e3408f8026023a1a0c013068112a600985c088db004c2dc442b802616921f0c0130b250e3e00993488707004c2a3425d802612a20dbc01307c106d600987ce8347004c2364029802600a200dd27f05f5004e12e81b70efe06d40d180310026006c1be86850d8e519a12ec1a3003606dc3bf81b5006207e42e185bb070619020d1c0130efe07e42e1801b06fa068c00983a90b9108ee925854127a5084e297819e835b15a42d0406182fe3a42009c38f0efe16ec0db85cd036a004c1da833504761bf4030870b035a1e7a07ccd49040a084476f406182ca169a009c01b04aa1dfc0db81b50026097471d815f1e8e1dfc0db81b51c7609741098ff31f6e07e42e185bb0c8649cc200842b084640b4829903b00c218343f291bf1aaa05647ba4037806e03e23bfc8fb0f461dfa3f6c39922151fa629c84b68f7315a417c47a380361a1419c801b06fa519c0db81b527451dfe47d833911f6006c0da83830b8616ec0db8c3e82671464099477d8cba154c87d469f8aa6220c79a450d88f6143427841c983921a7a3b8c86f1c951dae2b881868e9f144490f474b847e010411c474980ea45aa325c64b033d1cbe39b8d2c8d13171434445e18bc200bc8cd82c1042a1df2086c0770fa503e607c810c8a5b157421c852c8e3b0e3467a471b865e1c5a378c0e500011a3627c84b28ce719cc74a4685871e1a122edc4fb0bb517ee287868c860f00e418345e38bf64cd218ac7590629015602a85e28ba714342e943c986fa4fba1c3c5630791072e1c381ca8b9715c4a04436986b60da222cc4590b95170605985c08d9b0dbc40646c983b22c8a2d8c58126dd11fe1bb87b885a30014168436986d216c20dcc39d1b55008623f84b080270e3c009891500421b34499402180262454342837d004224c444e82ad034a23a489488bc80431a143644013922a06e40da837d28ce09b4378867d0026008405e8277054203ac079871b074250fc38e8f250d8e0ea4651471d917206a447a92af0fea1d8c0af8e068e3706dc2e483b30d86372413d8d6e8de30df41c78685054a0a84378912911f11c3639294428d9b1c3440581b7017e0e0c36182228d9306dc05f838328691a6615883028ce30ac43b8462d8a3a169a109c1b70f46084c7f9820120a9084e0fd8213202917263b5801a871f00841c785c90706006a2e4c75f0e890e3e34c862d0ce21b242e4839f071e15d41c085bb0b9a06a447088bd11a615f434a8759054a063c14b913f0caa1b322e4c39f287e17242e186a30b76173449788d1136226f406482a50d2a3bda386c39f0ed51bee2be801c8d9b1c040c346998ec219c4619838d0b7617341ba939e8d0f144c9c046718c5a235c0d288ac8c5b05dc392874a8c1305640b284f08347519c69081a288ab1d5c6d943658a22169a1abc1330ac64a92172c58d09e109f609584ce837709fc13e8fe8834f15f43a740258aea1c6a00dc01b066a17340d3839d0b861c54012801b073e0d3c0db81bb036a0b8c172835711f63fac0a9835d86ba0d943048f6886cb0bf43168fe486bb40843168f7286af06dc0da893303b63e7c7f88fe505ea08547b081531c3d0b960da81a7069e006c0dd82e305ca16ec2e6835702461bea11dc9cd047626d21abc1a7073e4c5c1da87530e5e0a941558900804b00940d3425d836e06d47db94a1204500961ce894e8037069c1cf839d0b7617340da802500361cac12e86fd06ae240c49d892111d60a6c0df8fb486af006c0d3825d004a0e7c49985bb0b9a1cac37e88fb036e076c7f7829b122909760d3839d129e069c1cf893304ba0a7448a425d80361cac01281a7073a170c2dd85cd0e2a1bf482d81b71fde0bcc19c901e84b71d548b3401b834e006c1d088d68037069c12d839f003600841d080d5004a03244e6825d054a0a74150891128aa239a12ec5bb0b9a3be40d2870108b622b212dc1a7073e24ca0fac69b019e1ed20d6c5190b4d00963708025006a069c1d088d7035226d2012c1a7122a07d493089cd03ea0e741cf83a111ae05cc4a783770e421e7c2e685c30e2a1b841c781b7003600944a289d312660ac4122871d035a1e5411d89b504b605444d3812f0e120e4c7b382791ee5096e2b5835f06ba11ec1e4858d08a907d61ce839f0742096c4e089cd06ee235c4a78173128a274c49982b10eaa162c0fa425b87420e741cf89cd11ae09744da894f04b6274a12ec5c90b861d8c35586cc84b708ec1bb839f02e625144998245035b1c841c782b10fbe224495f8986834f069c392835707660eb42e4825b035a068c19c88fa84b7069c1b2891484771d5c4e941a3836e06d40d18d831a9608046b341a3836e06d40d1823b1ab5069e0d381b903760e0433841a7834e097434c837f06f6057c48a86870b7617340b286fd04b61e7c38684b484b716ec2e686fd002606d401080bb04b51c3634c825d0756069c1bf86870672170c93981650caa1b442d389c1136a06ac3864699837206ec338c77f06d9097648a83ad0d0e0dfc4e6865d13821fd434c425b8ce2097412d8fb48ce33a2412c8e9a834f1a1c0d386710e911cb67468ded03fe3a02338c37b0ce21cb42dd81b70b9a06d437e870b11f51cb60db81b5122a1cb447d8e3b04b2)) (q (ReplayFast.packedGroup 6 0x1c8c2c5858304fa05c42ad880d101e06541db84fd0b0e1fbc24a849302561c2408281070dc2529446082e7117d0ede2c187230d0a206c22788c3294a04ac26992b512950656227819504ce09f42c587a30ab605c4406880f0ff20ee41df83bb09fa105c2c3849500f604ac082810702ce0cd44a3427d915e09f42b283b70b16160c39f87a3089e151c22588c309fa1332225c27d0aca2dcc082873f076e162c3d1844f07720efc0b9880d101e11dc24a427d876e162c2c1873f0f46113c239849904fa255c45084fd0ad2151c266427d876e162c2c187a3089e0ee41df877902e6112c3fd87ff1032204c13e85690a8e2dcc461810509fa125213ec7a3089e0efc1dd889f112613f413e94a488971cfc1dc83bd0896113433080a31ec6226ca1088928ef30edc2c5873f07720ef440687fb0896113432a866101463d8c44d837d0ccb3f2ca0f449987720ef44ba88b51ec6151c05188dd089a05cc40687fa88e7162c39f87a3089e159c239847789f213f43324473806a1b8414086550b061e8c1dc83bf07760ef4249880f102a20644068785099e05cc225812b294a23121dbc58b0ef21e8c2ac85570b061cfc1dd83bd076e1ab424c8473114225d42a382230f3e2314492880f019e1a6c402847688e71e8c2ab8559076e12642a6858b0b061cfc1de948f116a368c05c822311ba246c49c839b01960a7434d824508e512664c6948f12d10ede4c4858b0b060eec1de8499101e2014238846f018e1a4c6fd83b711a9126624c87798e7e207224cc7a30ab215341dc89cf006a1b8424c810516e622ba2c5c7230e7e1e8c0d683b90ef2229c2c585690a8e2dcc4678105112a15644d6803512fe169c1db86e109f2201c4088498912b06b42a388cf02e615a45b981050e7e1e8c1dc83bf077a1d9c4098495103b13e42d347798e461cfc3d181ad07760ef40b8855b0ef21a14403897f08e211bc06386910d3624b41cf918125651de60d6881c8e7f06b44d48895115e27542c187230ec61d843a987a302e2156c39f880d0d0a254443c8889139e270c12d8779126a23bc48b489582fa15a42a38b73020a2754429858b0f4622542ac8721089e0ee41df83bd12be236427e81730fe122563b089ce899b1e8c1dc83bf07762dcc1bf81051c1612544078819101a13340b987091181221639087050fdd214e0d689a8901b0efc1de87230b061d023d1c7a313a91fbe1df83bb10a51e8e3d187e588b626723d1c7a3115d162e0d685830b16229c2a388ce8f471e8c4ce88d90a320e6c2d381710ea61d843b189cf138615843f289888f4706b4a5292b5025626744d489511b8e160c26987530ee6222c6d945878e46160c399455f8aae089e226822709290ede2c487ee835b144c2c681ad13aa0edc2d3876313850ede2c688730abe161c3d186ad0e4621cc2c683b9077e0ef44b4880d08961fec3a0858b076e220e2b387610b45203632a865b050226323d1c1711145161e2af858702e21e8c3a987550b46159c45a455f8a9a157c2d147a386861e8a2c3c6930b0e1c8c1dd83bd0d0a201c237455f8ec2203445a855f12e921ce2c692fe8e670efc1dd87328a1b16342864871870600a41ed84b090db0124886486b87ee461c2d9800d03052176277861d05d91d762b3875c90b70ee41df8f350dce471a3aec75d0b45216638284cc90a71a14908481d8b0e25fa3f8d15d09291cfe39183bf077a160c39f8db28fcb1c8c1df83bd0b0e214a3d1d2e510122072399c6851036133a2fac6e10e661954998444f8fe2273c2fa817106f21f942c7885b0a3a169c97f87530ec62164227858713861e8c4b4485b8fca163c37f899c9097238c2a388b690871d8ca0f45f58bea23642a388ae903b161c1dd83bd0d2611ba3d1c3b9077a1e8a3f8c6690fc90ede1dc83bd131a26444b4898311921d5432d8547076e228a3f2c8d90beb27542fa862d0eba1d4c1cd83bd1312032c4e186538d26194a333d1b50899134e1df83bb0e12134a2fac51d156e273c42d851d0cce169c97f853b0aee17d4957811d109517d63908173077e0ef44e187f10bea15843a088790fc91fc639081731112223434287750ac21fbc45147e5a6ba1954925884a8beb22dc2fa88a2889f25e41bc83b9089e272a333c84302e60efc1de87f112d220743f787e50cce201a42dc51d0ea6169a3f8c72102e60ee41df83bd0aba1d043fd844d01463d8c3f8444f814e113a42cc721077e0ef42ac874110f2270c8dc897090a71cfc972484b8ea605cc1df83bd133a26243b1858913862754333888925f9210e2c4858b132120fe1788ffe906f10f41c1481d88b61fc63f8880d8ac2157445047f18e4205cc1df83bd0e861dd43f781a511451fbe1dd83bd019611c23f2c72102e60efc1dd83bd12d625f42ae85890196499c3a147cf8cb64d723d1c65b076d1e7e1dc80350dc2126408292af1142523c455478ba56e1d9a291c6e1006912761bd91d689331264291849c8eff1dfc06680c915911dfe5eb80cb15311a161de83bf0e7919ce1c6857528ad18c635e885d18151836a2f86728c0b309c65c86e719ad083e0fe820f1fd117361ce8db7178a079c1b0870528620a422e4c38d28b9171e122829d277511fe14e824523d21e2c23f45c3898a13047bb45c1871206422ddc559064216e6158913c8b4b221497241dd9eee) (ReplayFast.packedGroup 6 0x205495a8dfb114a333c6648bed0d2a19149968c51169631b40ed862901ba404240ac51d25fd2026404880f102720343cb480f8aee1d8c3cb817d074250846e3932f01821cfc3c5868f1d3520263cb8809101b069456c4809999215dc39a8dfb018e333c645833b17d91e5e2bb880d10121e5c52b821301721cd46648ccf193e2b645d280cb241d1e5e52b8577101a20241cf817508b615a41ba837f1ec64abc10987350f161a3c088879723ca4b74037824911de02fc6c28807a26e43523cbc45b0d1e1e2c40788070f2e1a2c797866b1991203e22d868f07f63be40af80e71c6d20362bb880914ae15dc22d83750f161a3c5f68ad901924baa404c54714ad201e5628ab9252e2a123ffcba319124a5c64e47f986f2158432d934723710b8617091ea889b0f2c226449b8dc2126a2bbccc7035615dc52b47f1824205aa2bbc57708b61f961cf90e90d1e41143c5c78b18450d1e31c834726411d061bf87408aef331c0d58a5703522b640d487f108b60e8433c87f922a23ebc9ab857717da1f9464f8c6f17491d06888874125191fee1dd91508ff32fb464587d717491fc656c80b908b61e7c33c87ef993e2fb42bd87e50e66322a3f2cc251c7e1a7c65b47a3a25e3cd23cfc1e51812046c27ac0ad09e91e5e0658c9e8f171b9c65a477d8ae645445098b73015e044404785868ef30e84914477783522b623a0c52f25b91cfe39f80a9014e280a39fcb8b014a290239dc11b02d519ae32d865d1715079608c80b3295106560ca81e48017065400543d987b212d21e4c755241d078e32a85490bca0df41e4824922e202fc335822b0c2a4bdc0d1872703c50cee34a865b054a1f7435d833d0676440a39accc90eaa333a228c65b0aba1d5422887fb0f0a43cc440882125c90c0615883008e6728bc40492be8d0b0ddc3be46798eae333a332c57b194117d65d18beb199631bc64e45db8bea1cc22e7c2a11dd1162e5d282a71695157e2af8b69054e2c1a2afc29d05422be2291ca85053a2a5224cd32d03de01cc4234495874e19340cf813908d9124e34d92c088ef0e74196922888e715d438f44718aca368a1dfc2ff0222450c9798587015e023a109c763044506b61eb92d4832b06540d581ac832b065410989b6868f021c39d80830051084e10988ae867f18441db864084cb0e341a38265067e00921dec14722860eee05780b500510ede2f385e50e39084e10983b7135213ec3f243b9848a1fb2109c213035a26a41dbc1a91ba623621a3c04d105e4bd438e433f9cba1c72165c57b08a5084e45781ad08e2084c16582ff0af20ee41df8105023a11cc4b58495102220ec2cc87530352173a165c47104260bfc082811d2286028c1db899c842706b416594a908b6084c2918721067e148c1a383bb035223121ddcb730a5e0eec1de827d074243fc09580c718ee25a21a3c5792952028c39083b9077e0eec1de844d0ff61ffc3b488190e82204c41d85db02e6124c2cc812b0dc21b9c3a9827d22c622fa19fc57901460ee41df83bb077a25ac22687fb10321d042678173025611da165c2130a461c841dc83bf077a041408e811b0abe028c2c58579059625ac22687fb0ed21d0441d81730b32113c46542cb8b1615e41bf85230e420ee41df83bb092a12644078811067e0d1c40c883b281a176c2cc83b90a460efc24a88170eee1d4c70583b7129a24f417a82ca8b1706544ca83b712d9157e08d811d020a084c39081950b1625b44b5893d0af2157c24c875302e6173ea2388c48b170dfc08d811d020a148c0ca83b9077e162c4ca8943092a157c37388130ea621fc7718735121e1954332458ba29e14bc2c581a911b1162e1d0819f02aa48a2109c19507720efc1dd8975137615e42a8858b020a04744d08495076e203c05180a91032246c2678389025606a40c8821311b9162ea548195137615442bc83b9077e0eec1de80a3089a1fec40c84cf025606a413e88dc8a4706542a9855d12d911ce0ca8473132a155c4b644f5811e09f2239c54f0aa225aa238c4f508b606b42c5857308e2232c05c8a13121a2dcc8a78111015e25f40478587134a11cc637892888e306b42bc858b0b9e154c2bc857307720efc1dd83bd1f5e284c29188bf16e6453c08280af08e224fa291c5790a461b9c3478dca8b9f23744d08a130a9e15cc1dc83bf07760ef45b9914f020a02bc4c68471892a023c4078847100a031c238458b835206b22c3c3a708da066a2afc55910b5148e39083b9077e0ef42ac86e70f1513d60ca84f50ea619e416785790ea60d341dc845b05fe450c082845f1b2e366c24c899c89eb0ee41df845b05fe04140d68579133a153c24a84d39022133641d859889330ee41df83bd0a9e1fc223bc27d1195084e1d0821288e726843ab89a4889f1d4ca23444b871a15d42e78025009a359418d85ef0e39105e035947309e909f61d0821316e506b64db8195835a06544d7827d032a1cfc22783bd12ca22dc425837f1322032c3cb8e0b12a90ede1dc83bf077a157a13ec853032a09f41db8585082e04bc4aa839d02561e8c2ad81710e7e0cbc7058a3506a227644428316882f1e8c2ad817107720efc1dd84cf0e66206c390881113b2148c24943b78f46113c27e895e84fb113c4af87a3032a13f447181950f460eec1de8dfb294a031c0958c77132106563d183b9077e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29ba465c38302dd0b46168826c91930ab41508bf8918b17949fe48c38a5e495a081c3610206129a323c5b70c8d0abe77f901b01d238f200ac27905e20abc00a448189021c52460c043007e12c245fc06700d64b6245ed1f509dd2256098889491730fcc03c48b7a48a4a6418c4895a98a08fc44a8236916b08fc11b85eb106522ce18684b29127452c449826e9147032445145c1916603242e048b3959e033454f4543a80a09ca278c36d0a861b7427842158002085471e81ff1fe9085610a9496915f010ca3f48ada33a13b2455c24906fa4b8c8a548a98b663a0a2a2c5450a8515be920856e914f09249d7808d00824e4a35ad1fb114e42d435a90be914f1ac435b90b69147032c5ed48a1a5160242325c39f06fa45c4192864b226e44d493284888c970e7c12493c322e20064325489f9c5a38941038e508be309cc2f8826c8dbf03141b645438a861b7c1b645c181962f72125c24b0b81227606680c91595226e20a840f1c8517ee631842a8adb15b42fd48998c3a184421a489788f613b403a92428ae3184c27945418ae215023ffc7ff15d121760a1859110ba487244ac5eb0c7d224e02391ea910b010c401485b886a10bc2f4831a90a70e2405984a70232064a425c38921b920de0a3813d106d19be33791c30e39210e1f98432906f02cc8a1482f84e216fc93b4821871205d41b6937504921aaa40ec53122611e36a008fd108650016002939487a330ec1e8878d20ed206e0568597828e165a059c0ad0165205e0a384ef00d605a23a6c54f0e99052e2c883a721fe067c0a5846c821f1454087474d8aa2321a386c029059b051c9704125835206ac6e989e3059a04943a992da859b0b341c4818f024a374c0d493230e9a2ba44779323073e0794124817505fe450c386879f82221e7a3a6c39f03520924395868f0e9a1ffe56986e7154d1d3682280eb01e203cc7908ebf1cae4ebc8f242cd9ba6049412481a9264623bc2398ae9100e06a41c4818f15a615f40d48aa7155e1b9c79a83730d3e21e443f84f90a0243cc3b6826703ca0e241ca82b10e9a1c1408782cd21ba062c298852f015a13c42cbc13d00510b361c4810502220b3401481bd05f702b413641259ba61ffc40b83890ea6382c0f2845b0b2e06a4092881b0aea0bfc8a182fb022202b4a0783b50052058c0af815509e601c40e6481b95d21d6c571481788e606a4409caeb0eae2ba2407c13d022205aa406c24b297504960928daf0712445c14b811b066a446c60485310a5e02b4014814702ce01ac27b880991ca4d2a3f7c5150fdd1ffe0d480b91ba62afc0d48dd3100e1ffc54d480783522baa3ffcdd303521ccc56547ef8052164c5dc45c1815a028429985c087230e241c847db8d363f8c95f466b80ae1d846638797077f015c3ed82ff077e19ac3f2c8ed0b4d1a2696f809706da03f607e924d0e3a16dc34447db80ae1d841df866a8f5b09241b6879f8b5e1c7e89b924c8cd72b640d48cc688cb1164a2643bf80ae15d41c083a116e6453c979871f031e141c23283bf0aee0f7c2c393e10896055c0a992d5230e19141e68c6c88cb1c7c02b857507422dcc8a7846501ba19ac00b8095270a054c3d6466b80ae15d497991170cd61c7c3cf83a116e6037423283810a0e023c014884700e201bc03287db02c648a23edd2e1274e41347d98fed1c6a40d401781ff239919ae38f80dd08ca229433590428f5b3c7c0738e548e3f015c1d8c57516e60e841c0948f0ebe1c7c2e483b10ce7055442345f587aa145c217449b89361c72005c00b0f59162e619871d0d8619ca11dd341249608eca3a8836816702cc014457b8af60334291c69725a1015e66680570a4617d43ed87f50672162a3edc0570bea1cd65d282ab199119e61d1931a8beb148c02b837d1aa617d41cf83df108619e43ed80f101e61f9439a81a515ae0ab453847e5873e210c1be83df07f64c8c1248d530e2e163c6fd94a526f2455406881551bee023c05b8049101212d43c58e628fb71f6c1568b4a8cf30e7c42183fb264609241be8d5302ea116c7b192af03ca1e2c347811102be16bc0798d0d100d192e89b82708beb148c02b85f50ec64a8c33c45f58cd622942fa864b034a29541528a108fb7332c95e8c4e8c9719ac1ba845b036e1e2c347808301e6395a291ccc700ae192c291879706fe0f7c2c545238a462e8414e8be88a47148c0d58a03053a2842291c55f06fe44a40d485228f3f1e7c5f582ab16d11e7e152829d1745192e663864b0f2f06ac52b473594aa0ab44f8467997da0a845a5466b8cd62c1c1568bea8cd70a941508b488c97331c33c845b0c9615dc99181a9158a2b445518eeb0af61a7a325c7770172116c3cf87ee8beb2a541528ad68aef0e9c124838903ca141c2c3846d011e4e9487f450782720444325405780ae33321ecc5b70a0d06ce033815080af204c2bb805708e2203a02bc57700ae163c0d9851925fd06ce3f285f480af1e5c0be873500ae030434587ff02fa1cfc3358e9880af33242bb85f506fa092499188a5101252941fd8155073e163c8aa9379036637ec068808f0b2a015c1ec87da901349f49f647db999e1e2c3478e3701da322c2288c9e80af383c8178e2d208e015c81e45f58f2e15dc40485f508e220322fac797101a1e5c39a88170bea1cd423287db1749205e2bb88090b1e) (ReplayFast.packedGroup 6 0x36bc4b0872b03520af499188f30eee12ec2bc8eeb0f7a24dc4ad8598926f2a3c49b8a8292c30cd44b0877912c206a414b8ae892c34ecc4ae495f8356299447eca4d11fa28c24aec1a91281256e41c883b21e643dc4ad930d15522ae46d98ac292b72ac45768db315b524ee49d8a568adb2e9427d8b9a860f21bc4ad927682270acc0f68307022511be2b6812327b61bdc0b382e912464c92183c17b08dd00e6183915f0071256e30f84f28a8316cc2da854092b3436435046658afa19924abd18324d1119e0cd819f241a119a4aac4670092230a4a9c3a72792066a1b4c293051e183c1b4495180e649da47ac8f52785253e7c584cb212125368648f93099642724a5c4ab12960a4a240c48109dd252e1479137226a18641b449498af21a949c443c191764a0c1e0494385e631623bbc94307761dda4a1c94303520eec4a3812511e6204c4a4894b0e662a0a4a5c8f30776251c40987d7024a204c4a48c6f1599252657687d7151d251e14b8940928706a41dd8abf1f5e25060d589e2925724ac34d869715cd24ae4958ace927f004c0b649378afa154c023492b8d2a2b223c1c1310f05219e32e837710cd0ee634a83b891e70eec0d48a9a87770eec9d98bb68e8306ac50b46738b7e4fd2227d0f711e6304a1ddc3bb089e1d4ca10444fa766250c9d98c2f07764ecc0928673077e02e48bb8595089e450c17f89370e820a9449f474198221ccc60d4673877604949d983a106fa5084452875f0cd60eb46a9871b0932113c58b8673185e1c24603467385423fc40d581db1439113e05c9177185e4ef449b8579008e30721ffc1e50496023c42343bba7660eec1ff844f12550ffe9d9894307761d4c9d9837f29161d5c1ff82ff0b9219ca1ddd3b307761d049d989411ba6165422d83bf288e1d9417f9143126e24fe6e983a1024e1c6c0aa8163270a211c03882da87770eec9d987418356251a283c5b322f10eee1d0837f07760bfc3af874522864ea400b815527090eee9d983bb0e820dfc3bc8339274e141c24c810904fb05640af827c8a0f2bbc58c87d7161d0eee1bf83a10a0e4ecc2b98a1322a22dcc05783bb127e023c423806f06fe1de419c93a702122c5a4a3c9fd145631bc5114945814e02945b84943835628a23accc2f0eb230a23abcc2f0eae30b2495c9430eb224aa4a1c1ab144d2506152829d16e924fe0a99399108d24f60188fc31c410536037814c853f29745268a09053e298a151c2a30c521af23d3c7ab0f4e43b42cc493b89f6294a49cc709146124de27d8c20926b13048644933a4f232c2498ccb30d2e3382497c03d241924b60d58a62925706ac51548cb8a1e232a438c56b10e124a62878c4480c3018479d49278276508a0ffc1ff1c363f741068fa8924b226c7274923802200340a841d18b6607420ffc1ff0402086471441ffa02607fc730489b9136241a48dce511f76102472443cf950e246c5524313879e0c4a1b0c35b06c20cc418949218b6644d498f491f80e605b2328c75f0e0d12263288488894b1294461469d86a21a7215bc2b7022a4ba248ac5151229247648e8ca917ed247634a9428923706fc53945418cfe1502012c38d0aea4c54012485d90ba442248cc3a52739245e96b919e922b0cdc86d47958f2a0e4a089c113023e00a2004c50f0011244e15287ec8c631a541528630922310e42d8920523d1243e6d990f50725194e21c8652921b16045e448678d2a219a226c557087211322c4c55d0cb60cec07192c2872f16241cb490b8ec65082259c563096524261a9824f25bd240e48183f68f6745c46a1910511551486054865f0a421eca00ec01d0a4314849614907a10242a42088e50920717f448149058002395410c90b6920718649228292920310dc309842e91ff36cc62048f5849e00a2263ca630eae2992237c24f11e90aa6154826086871c8c21c8693225a4b9423784c706861cf247ec709030923ee6d98a0d257e293247ccdb3155d19962bc86648b9b2a6c34d8aca865b0cb42e648f18b2a50ba475c8f115d51d6e475875a91ef2a243308ae491eb0e8c8eb48f3985a4c345bb47c394ee06fc545452d8ea61f3214fc697053e14b21cbc29f048a0e5c21c86970f8523c63ac8ae291db197c52f475b99be1d6c67148eb8eb21d5c66e42798152029c50441bb84f206ec779827b1dd922f632d865f15191e0e45e84ec8e77481c41946fb9496285434d8a608db72a4c3498a9e84f3410c80482791e3d1a36370868c8d0b1d549e344938732124a0f1c6c703c50cee3aa833a8a5b1d6c34241958e4214b201cc0390f05017e02f819481f303e46a2430986124e1a002c2dd0009182e19a873a87230cdc1c843bd827a0ef224ec39d0939177e3ac86fa882f107420b43078bbe0c1a168c3fb04920e7ca44837d05a1061627d8184888f111c36d41958c160652254c269095123a64059216800f085c00348e78aa2153c64040478d4a4afa012c1d70096011c01248d38492234c98f48cf8a92233ca44401584060052471c61309d90c268be923f061213ca470c043063523761be9302876f0edc31f48db99562fe434d8cde91b303240658bd889031204279489d913a2f640658a9a8c2f44cc30b925291af0b047a448d5867208fa469c1d50d8609ba449c24906fa224a2d6c67d0b5923462a48d13119f19549b248cd819a)) (q (ReplayFast.packedGroup 6 0x222487b82cb1259066e0d58a090356094407e856b0022072c514836f04a6154c0e98a3b0a36176c43c90f31b6628c40a09111065e14e4526819b18de1d020e9c3a10af213fc2cc883921e6201440c8db3146205049468a4d018e0fa42d8852b10b2074a129d48f14c509460d58a648477146c11d401181fa116c0d580110182297450482ab148e02a474a419b82da230418b401181fa116c0d58010830f0aac1dc4011874200442ca854d146100460d581cb00220e8414f818722e6119c00881cb09760bbc1d0829f030e45cc2ca87650e2e03f409c819b08da43fc29c84a504a24f4c0aa812684a312ec70790b3126a42720cdc1cb22e603f42b5812107b6066c8ee916e83370e842ca8340830f12ec17780110b2a1d9438b80fd030e211c06980d10706486c2fe894c830f0e842ca80fd0272061c23690ff0a72049c0ae81551541061e1d080fd0b2a0d22008c2ef01fa05dc0e58725030e0e841c08011267a0ecc39b87d128ea4e1409c819b0db25214047419b8742003c1ed819b24d500460e584bb05de061c1c083a101fa1bcc37787250e2e05dc1ef8253108e067c06980d10a7214ec128801101761f4439b8d5084a31b64438836d04a2146c14582890bfa19143114253839628a415883a10b2a04ac093831f060629920cdc139027e0e0429c887102ba4ea439b88c2830f1c9425d82ef0e2e03f42b581770396066c1dd83d507420e04423834b267a0a642e58187287a48340eb866d04a60db413885bf24d20b14213844d9f2242c4261909a884f15ac61c42c59eaa000416290c687ab066c1dd872505de12ec38b817707420e042e5829903ae023c1a583d50a72502ca3690fe87ab15ac213815702a6055425783d51c1e39648588001218e41cc2f0909a884f2a840ae800111ae431a1a5c70914c90a662b5800f02420f6c3f4926a833715ac1d38299033e066c29c80d301a20e0c90d84b707b611b4906937106a20f7c9b991bc85330e9c39282ef02ee165409f813907020f7c1a5846d011e093c1b6882f05310d2e1d3834982420f6c25a834182ba049a18bc587022a05aa185d06d04b2406a14fc29f142d0b2e523930d141106f6190875081fb06f416580fd062e0d041a4830b19310d260de80fd05960c5c5b38bcb17ca4a5c5e84341998a2e7c64387d717cd0c5e165831705fe172442381550ef10c2e3998c6f17110b2e0de8c99059615f418b8a1301fa06f48a88dd3015e023c42380c717c64afc34d8c6f111e15b43d342cb837a330a07ec1bd062e1df407e8b9b19064a5c64c40fd837a0c5c0e58cc10efa0e9c0bb872505fe15d41a0838d02224b7c127836d0db2162c07e41bd862e06f418582cb06960d221f5cc931e6a21e487988fe86970eec27d857d0a9e1a7c1a58bfc85970c5c16585c922120efc946830b037a13ec2be854f0b3220e48798db31782011c623430b859606f418b8657077e0fac21384fb0afa153c2cc869f107243cc6d9830b030a32ba185c3a70e0a0c2c62e442789f615f42a781cb0b32113c41d43eb862e195c1df847909f60b2c0de857d0a9e072c26984cc8597374c16583170efa0eec2b981bd077e13ec23c8b73020a0fac5fe847909f60fac2be854f0697011c65742cb862e06f416583499ba60efa165c2ff020a1df4a47847909f615f42a78599107620f44088861092e1b8438e86550596011c2ef8caa85972fe45ec8b6f05561a4c35d41bd9ba611bc18b83bf0af213ec16583bb0692153c22985990d3e20e441d883d1766325c659880522a61da43c0836f048a0a7405480cd0af6113412f80f519c231f40de81bf00f62d7c19c93e886930c5c23783bf2286028c17f810505960eec27d85790a9e109a165c47909f615e42a781cb0b3220e441d915310221334165869f1766325c659837f07be0dbc054843916be0a9c0df825f06920d2c48642cb83962dec60f8c17059630c2266c3a702ee1c9417f857525e6450c1a0838d020a044496f8497049e1b841b68c330e3a19ec07e446f9ba60c5c2b983bf0cca38fc23c877d077611bc5b981050aa911be3be83bb0a9e0bfc8a181050146109e266847922a6204424b8bb117fe1b841b78245053a109a229c69f1801109e9bf871c83a70cbc0e94317862e06ac5294317835623f418b8427147e072c2bc84fb148e1a9423789550a3e114c39fca1918de293a352c4fb0d4a299218bc4270182195c18b866b0e7e3b0a18bc6570cca24ec0e5895f0eee0c5c4aa47778dd21dda47ecdd314ad23ee49c8a648a3f280402389fa884f06ac52981cb0b2a374c49d88fb291e015c2bc88fd22224a3419781410a5e14ec4aa8317236650f4906812902d6059c28f842708c50c5e0a0832f1ba6015c1d0893b23be0d4418b87050af20614511869f149d23f6a47895b1ba623f402b495b9ba6523c02b857903962556515869f14cd23ee6e98a5712be1dde1d085950a991a962bc86a511f515561f58ce28a9b0cbc0934541a57e459c656446f8702354a20cc4fb0831072e3bb85510a9e15542a9854d057a445c0d481cb11e60eec4ee89e513be4f6ca47865513c2177c4f341cb8eee153488b81a90aa2153c2aa855312aa27744f289df066a438c2a086f70396048c237925d05d125561d390e8823f047c044816e88cf067c4aa84668eef4ecc3bb4937835628223bbc95d1f5e) (ReplayFast.packedGroup 6 0xdfc06d82bd0976450c17f92f3022204943af945508e6382c0e793e102a217047738edd030a04bc1ed418596fe06fc596412581b61704092876105fe0ed477e815f2589049600880dd19aa480c5fb40d388f2155c21c85231a5248d202cc01119ad011e66c80118356004200dc3210ce10046023801b002201644ae83a1114a064c99183fb049223bc18f895301a2034c5328a2900361cac008812500ae23ec2bc855306e629340c28a3114a61154158830307062224447812b21ee1eac0cf87310b3214e4297868c8327006c008804700b22574452837d0e56049402b83bb14ca354c50b8a31032647c422a419391f628c418089f480b3006c023872b0022049402b917703ca02e402c84c7114a0eec0c9810508321ef40d48bcb166e321c61e8c7f03971a6c0de41a980363264661873317c5064e27a94a880b3011c0d4801b002245dc56981a90036154c3958011024a015c2bc84fb0b3220e487987bd0659011e0c9804700b2298c023801b0022069e3af81ca80b3140400d801122ee02e409283bf0f7a0d141ff80c7098e4ef42be801b0776069c27d83eb0b3220e48798caf1b661ccc5e040478326011c531857d003600448bb80b9024a4ef41df84d300b20ffc06381a709f6166441c829f21e615045fd429f803615f42cc894917b60d0c5e741a780360f5464d40598352006c5728a9d15aa2522023c193008e006c008812512ba229402c88ef04924b6c99187170cd650ec4a98939208e03c40798ec123f2396202cc01b002222941dd829f00b21b8452e857d0036285c4fa8a4d07320c5434a82a5019a069c3ed88890fda080410587c7067a4c7214fc01b148e285c3998a4c808f064c97982ff228605d41c087250036004414b8111008e0e7c47787ac808f006c0088125077e133422d80dd008e51945f18bf90afa006c27d8599179a0d0c5ec40478afa006c28f829f11ce011c655451f8d2a0a9482141cb8ca2072a263c01b0aee00420c9c1a9098e147c53389e70ebe064a28fcce30a03006c2398010898f299428084c7077d1406266801b0022116c403857719be006c25d8e3f0af21d342cc8839100a32c464a857b17fd0c5e3f8831689ff1c245574343907220ec87988050685134e00d88f1002109461288a9c899b006c05c8010898f006c0928010853709243d94251819a0324566419380365084008401b8352064c14d801b0eb2064c0d482510537006c29683bb128d09460d4819300362a9c37483ba8327006c0c981a90a5a0eec409419380361d5a0c7c6150631006e0c787530702006c1d983a1035223aa0c7c75b003709441bf87531c16063c0d4822302ea0af4263857518660d343a2914308e651540c985ed25ae1c04327801724ee006c1d08a9b053629da263c2510ea606a4a23881284a3131c15e875304a224dc0e5d41f25460d6c0e54251899a131c37483810ea6382c0d581a904aa030415e8a17148e02a412885c7149909461c089e71ba64ea452c8717067223ec17b82511d151336a4784c78356131a25bc0a50bad12d6150829d14d1129647d8a56832748649378192892f3c8c76c84cb1e1d124e7918f1908eb1304787446f819a173a180c3210601063690c926f0319114e391872119c5113e96b922e85371f0c557829b151510f62cb8ab30051109e1a8948687b72a3c0df8a7a85370a6c0ed8f9e875f023c0ce40ab820e0f2c1d780aa84a3094450542a992560aa454c43d5998a32142498be484e7501c13941bd856206f207ec0fd10e10ef63aa886682270cac08943b983f224f21c5c58108e90d2e3aa8588853315642dc425389f2226a0f1c6c103c5089e4798bb483970e2ca1c41a78d26169200dc727003500460d48010826b183400040118022116c09a40c38b26441c01440118352004454581a904a600440e580c30696089c1a286e71e6a21e443f90f30eda06a41bf80110f7a2abc57583950532069c53b83df0b990d160d48ae8855324ac36d40c380220e04061875f291e0d2c8a194550446382c9f081ef03520aa2165c1bf16090aa60e58025154e1f0c53b8a9b05962aba061c011018606a457140c383520aac0e5801101860d2c113836f0702153c575857d0552166427c8eeb068a0ce404583df02da2a6c1de8521157d0d1600881cb004a1f0c00042a986de450c05182ff020a0e0441c883b21e6454c3e3916715360f7c53b87c30552097e12f8655068a50b438e422783522a9a09ac0111281030e00882670352072c061850100222ba4553857f0d3d030e0d4834b05fe04148a180a3044e0044061948f157d030e1a582ff03960094280837f0a9e0044553801101860f7c322813514ee1f0c03f8fd902c238621a5c01112b90d269378fc302dd0d0649f816e81872bac57180c315350cb657588f915b10b2e0ed8faa859321242f1429986de06fc14c42c582924452113c55107961404162883b0b3214a42938226858b1da44088662856f1b9c649429f89f632f214cc32105910a2e1a7941c851342d484084491d71094e0088ad2827704ec15b4251945606fc4fc40fd82f603f20e9c1351569066e06091bc81fb15ac2a5843d10e1004607e801108b6374c3cb40118022116c07e4011835628240d5819b018200442bc83a114ca36ac0e98db31462291c0548251252e2932128c1410e7e0cb432c89f683a7))) (q (q (ReplayFast.packedGroup 6 0x1ef42a381f500364abc082822903e2044408c8f630146084c1cd8245041a06a465e8c4b0556197416341a986e61b9c2ac8f350352220462c87b7054e197413041f186e62ca40f88b44848b0dcc005837f07be0e7c12480b907f60c7c2d786710d2231645948c41055a1f72114cc5f198616ec5ae401b95d22d6c62e801b19c508365d68b9b1e6a21e487992e5172907d6957839f0ec21f5498c41ab873606aa0dec011184e004400581bd0dd2116c347860509761ef438b807d218d07c63738559035106f600881bd0ea60b3a0dec011037a1ef4005837f07be0e7c0f8877d0ae645445b980a3020a06c40c9846b06de12ec03e80471b7222248a987c7036e0a9c0df825f04c107c600882cf0187340c3b280c305fd06f63de800b06fe0f7c1cf81750492079496d88ab1a0606f41b641cb8032472c9e141bd84921d943cf82fe836f00445a741b180222ea20d5c0cb0ca5064e0088adc8017002c0c98375176e064c1ba800b0a8e0dfc0d58aa7185e06c46148763183a382c0fa8c068363116c610855901920cec1de8c1301722dda0d5c1930a8e0dd400581ab154e30bc60381f5183906ae1ba8a35185906a69d0873083331ccc563419380222fcc00581990742064a0ccc00b0f7a061c0088335076a1d4c56e8011019231544878cd8832743a40c3c011184d00765cc865d0cb62e22005c00b0a8e004400e872b00160af425d845b0d1e18143de871700fa1de482d827d025b03cc731401d803a151c005401d8016007400883b119ad007625d801c8187450c1c6857502ea1a2200ec01101ba2fc43de871700fa4312005c01d00164abc3b187d50fe90076008845b057a0074395868f0c0a12ec3de812d0e2e01f4061412d89761c5c03e905a81eb004406580c917a9034e0088bf2818703ac07880f31e623b3c07a8e6280fb0044376400b80162a6c005807d17f2030c00e8bff06e62dbc32e87e117b1030e00e8bf901722ffc7b180a3179a11445ec400b80fa002c57180d31ec6028c22d801d054a2bac2c180c315a5034e57180b9003a0dcc57585830d0a2afa005c07d003a002c069837f19be2eb409687531c1631640fa8caa825b31bc65540d3803a002c7b180a308b603242c282a50186330c34a87551226091406d80dd24062e42061c6e70ab2030c0698bb08187091490a400b88b602e40058cbd0ab2324466f84c91955002e0db80511ec602b405c92af02220464051845b019216141b9812d030e1a5434287550f6a002c61e851d065e030a0c3c45b198504b62c280d30ab211e43908c950cb61b4c65840f580ca47fa069c25b0eaa1e8a03ec01d00221cac235401d81a6007407a8bfd01a6007407a837f00b21d8c06d8e0b00fa2ac4566869b037a189c53c407d86fe1d8c70583990e4605cc451807d18ba07d4158839328a62e5a03ec37f0ec6382c957845b097602e438b87f502aa01f46218c490dc6313207ac45b06fe0af425d8575291e450c17f92f30ebe515423980a3020a0444619834d1c16073c96e93e10caa054407a92d722d6061c5488a6b025a29f20c3c4bb0e2e061c0c9812f0e1201f47af80cb0595064e5dd80cb092d061e12b807d16c106160088b0916d62efc096c2a7058d03d617f837f0ebe382c8a1834d28aa523c23993e1022212ec0a88655014603d425a812d06de091413187b10f760a14565412d950629fc0e58a6881eb0dfc3af8e0b09761c5c8a1834d0caa15d4a47847325ba028c064807d16fa0dbc14e824504c61ec43dd8285188d01f609787091db5007600e807d01ea2ff4069801d00fa03d405c837f025a382c06d80dd032606145728a8d04a22ac469286cc830b064c06e88a30f6a31249018c5a825b007403e80f515d201f43a980d3003a03d405c8583019233740c38bae81eb15cc0c28b7280fb004400e80b901a6160c03e8cd315be2fd45d582cf01921a541228753122501f6008857316e604448a8845b097603d403e8bf281eb1c940ba8c33069a119436b822880fb004405c875315ba00442c180c919a2061c5d4401d81a6007403e8bfd01a6007403e8ae901a6007403e845b06fe032407a8e0b025a064c3da8c430dc631220c9c6950d3632b2096ccbf2856313207ac0d3003a01f43a98c930e6632ba03ed2af1ec6116c15e8761050200d451a82d501b64b5c95183b503e2057c03e8a9b11b203e4585407d80fa2b2c557846f14ed01f606480f9168207d4594401d8022116c06985830e4600746478cd315be2fd465d8557059e1a5415281730736032423c875318161ed4318913f1112223462b873d0f021efc23b844501ea0a0c1068b50803b004422d8bf300222b740088c8d002205cc167875305fe04148a180a30b061c8c03e84790aae3344994801d1112195440881930e7901f60088cb88017032434a87b501920e6c2c193290d2a0a94446888f1226099c3c087bf10c21e640d88247054603d414186bd033201f4916812d0015064e221849a81a7034c671857316e6011c0c2c7610fc9034e67180d30ea60af406d85c1069a450c1bf82ff1c1630cc16a845b25464b5c1da81f102be03e45ae412580220b3a069c0111962160406d837f08b604940698cdb15da325c66285c10ec605cc21c855708f234bc705873d0f2a3182069c45b01b616045768c01192e338466285c101ba05cc49880d2824b) (ReplayFast.packedGroup 6 0x2c08d83851b5e0a5c1df8fa526960524622831902ce1454a5542b98746079c0a08d931b320d8415c80d126360d1c1f0435f8852010c9554345a32a0cb2008c01112390d0e008860481270044049433f80222daa19ec01117e90cee0088c8c865b004428243218022142218dc01117bd0c560088aa486070044543430180222e4a17dc01117190b4e0088ba6859f004458442cb80222bea163c01114e50af60088a04856b004452142a38022289214fc01116a50a6e00889f28533004459c42858022329a141c011167d09f60088cd084e3004460c426380223292130c6472271097e45d910e84b714740b642578a2e474a129c51110e509362f2877a83471c9c39481a28497092c4f480a913d9092e052934c848f0d3c7e542458b0211e427e83e9099d07ae05988a5045106260c481ea8453004455642138022296a059c01500160cdc1c8811b077e0ad460481e5015a02cc2cb808302cd07d65748abf15964a5c54541eb9c6e039c77c41d58ad2002c17c83be8397227407c4199844206da0c8c92504a638ac483418b80220f3a03cc01118e100560f2800b077e374c1c48175002a09241cf83df0f7a4b6c45580ad0b2e064414d819900f21b0c899880b04de062c169836c83330e7c2a29137033244cc172419982ea340c3b2836d0e3e0bfa0c8c01525b61d4c1fd87bd07120f7c1cf824903ca002c1df8dd302ea144c28a8163018a0bfc3b2836d00f2072c13840798b6e16fc469401580160efc3dc81e5002a01e40c881eb0332091c3de864703aa084c0fa884d0c2e1b3a109c00b077e02341268111027a05a20fac1eb0ea6031400583bf1ba6066412387bd002a191c03c8191270e0e240ba80190dba07d442683a906da036c30b86cb0c9e47b20fac1e50f7a191c0ea838924520d6c12d8228833300440f5819100f200540f280b900160efc22d838902ea1c94239883705fe450c337833f0126044405680290332503c9c386471e661c7461981d50c9e0db41d48244833300446e9832f1c161c4494a87530d4606620f5c011032201e400a81e50172002c1df8dd308b60e243de940f270e191c18d81d50426181412381eb283e0d641ad826d015a165c21e808501b622e20f5c24b063e079405c83890ea60ea40f581f5049a044409e8485020617ec137424d8712129c059826c849707941c4880f24521fbc1ad82fa848f0044235421388e60bfc8a1833f022202b40598593108507fe0758f2083d700440a38213010a05a4385810516722c945898b510aba4bc20c8c07903ca002c1df8dd310ca0b341ac819080f3004400a81e500160efc22d851500f207ac23987bd0d1e181450f864703aa2134114816503fe2d3a114c011048907ae008800b077e116c28a81eb0d1e1814114424580622d3a0f5c0b908b619bc8a180ad02ea002c1df801509ba1c9426b8575252101e600583bf03ca374c432835900f20646122843c80f3005422d886508ee0d7c19c80b900160efc26b84df09c613746e980170032020c0b380db23da01e492c93b50b8a0f720c4c0f301d6380a00ac1e500160efc6e9801503160444123801103d6116c3478015031218140f280b900160efc6e98389028e043c40e84f3064608a40c8807700d60fd4038825f039a513c3558267085609342a182528313002c1df818b022207946e982cd048d0056008845b03d6181434781e500160efc6e983890a2a08a43de801501b6092c2cb8029087a0444241835923da4374432852f03de023427b87d304bd005600881eb08b61a3c302800b077e145411487bd1ba60e2400c8147002a036c8f682510312058c86e85310a5e14d427b807707ea097ca2786ab04ae10ac12683a90a861b4212fc1b70e160b54a0186ca84af513c13888208313079422d80b90a2a0c8c6e9838924520ed41ad835f04b60622128c14702c201ac86e8531116106268f6851502ea059c0c4826704ae094212dc6c70a850946365845904a10056008800b077e051c00c81eb08b61a3c302851504521ab40f280b90646374c1c4825502ea219419c92a301060d6c1af816701b603bc0c4826704ae096c363826f1dc2402c79083ef055e00547c7425b89521b2a12bc6c5087e094626a83d084531d94951822883d7004400583bf08e620dc17f9143022202cc08781eb25c209420f5c01108e6002c1df914305fe0444059810f02c605843de81eb04a3024c3228bf101ba42da0f5c4730172002c1df914305fe0444059810f08b6112c41b8dd3112a036c03c81eb076e0f44133419997e206647cc81971e55091e014824581b6092a114c0110126191485c421387e602143c6420d8f4636e20c5c1e5071243740c5881b103907d61c485310906214c2a241bda09e03cc72f419980222a5c55d819915c1002e0de9323001507c60088c54837b002c0de801b0a8e07c455380b903ea084c6168c2f07362ddc61482ab0eaa19749848c1c83e3002c0de81f50426151c00d81f1154e0b5c6168c2f16ee0ddc60e87e1185107c600581bd06fe0e7c957811102323d8c1ef845b042612ec0ba82490f7a0fec96d816302be1d4c2d7864b12ae44dc89a8c3504e20c6c21986de8353163c24a401b8016006c3a98222803706f4005854706fe116c1ef92af020a07d43de801b045207c40d48827155e0a6456941a988b6002c1bf81bd07be)) (q (ReplayFast.packedGroup 6 0x10046e98902879b111420089031bf6523c02b807d0e2e098c1f48f1701d640e21e5c43507b601e215cc33105710dde21883d100f10dbe1e68078852f4ecc14b822886cf0f2c03c42b783260c7c18182b7015623949ec430381560d9c0db42b7834a084a14dc6471099099e8d9937280f301e451d831504cd01e603c829b18ea0adc5c2890b04cd0ade15b8c7900f20a6c63a8763014a319c133847118ca11fc21c8bc7181a1f346e3801a856f0adc03c429b80f20a6c63c82b78cd2099a14dcc7b00f21d54133858f062a529451d812b2222374c61b8c6d0b061c246d98889111643dc3b987cf18ca4bfc27c851909a211e4635427384f22882128c4cb212507c636586b504f907ae1e784ec836b44342f981b5093e10ec0c141db815606c2081c37d2242221c2f28442815707ac0db837d1aa60adc14d81eb04a2076c042808901560e841be83ad22aa05640af8539108e48040818272815702241d080ad03d60944055837d04920fec4a980d111564554a1385ad04de3f4446141db8536374c1d081eb03b609241fd895312ae1c6c22a82c683b707c414d81eb0932374c1d080d306fa0a840ed83ad0e3601f47f842b786fa354c14d8dd303d60c0c13b8499056d0c0e1d0837d01a6229c17bc71700fa0b1e72c80f3208d0ade150871700fa52040f8429b815a08a2128c0ad03cb4ecc11440ad83ca116c1be801500160a5c08d8c09066a0efc056911b0b2e00a4305816710120942123d2e3048d02ae0559421045102ae3838014803702ac1228cc106861d8c14d87ff00361e2c2c685130bba0ada00dc01b056f0694529429b8ec618b46358dd3121637ec2388cb51736031c6418911193102ae1a187630c5a09143738c790536298c2ad81a50ffe374c485847100ae2ebc15b847909fa02aa14dc56900363b546664245868630b4122856900160be43c54245814e1ffc0d28a28832b06943ff40a78686163c6108c2d048a0e9c32b864d033e30743c580c70256151c2c084791452029c14d8c12814f0de40b885590e42029c21c8195236e199c3c984468537163c23888151852303c1b78693185d09161a1858f184230b45db8dfb1ba65294063878b025609146098471102a30a460783771839091618a8a2902e20d0ca52812b185a374c3c58dfb018e30746108479185a15643908343087216043a187670eea1dcc2918245034e303c111c7630c59069e6148cdd0dce32f20c5c51302d1009602c827d08a211640d384650316009450483810ebe35440d283028317119401280a901821d7c1c082f704460a9c7408d510315088e232802505360e043af8d51058d00963af8223004a0ed2232c2970ebe4cbc1d0822888b309f4a47805888ab1c1403e81430b224de427940f581ea064a228c27d28aa0162225c0d3053a06c217ec2fd1dad0bee0459412815309e405482fa888b1644247434786560d1a050c24f0dea02841479135226e1222221d345017d10fe4ab894a887b337c95e8c588857430c86286b1208d06fe0df8b548843090497c823688330a3489a883303ae08e21f7c3ef16b50ffe3818a6287eb16dc8d243f38ce64a0a106ca7516b22d0c1068b5687df2d143738b16837f30a40df8bac856b0ad41f78aff16790fbe32e865b15e50ad66488afd0cc22d5a054c0a9014a0ad21f5c607255105fe749817f1e790f8632089010c890f6e48d8fbb082a102c84943d5884220b21e7c5311fa90f1626c874f25550ef62e19066877713042618f9a84af095c02e43b789aa4db21d8d27500ea4b521cccbd90d262ffa1c9d2f5064644343b543918a6618d21c5c12312510e262c6851311050e0e34a893286ef1a5c1b7c245103e0e2a15ed38d123e49da151ca07034a2a2200ec01d1739062e0c581a5057a06fc1514367836206fc0c342cf83260c5410942c7834a0b1a14cc5b30b790a0e5718ae90cb62afa103d17f12b107464ff865d1491061645e8a810cba2b0207cc8f71579033e50388ed1489024e07c8339065e033c1b38177073e024c148931f00de21bc94486151a260124141826681270d542a48655030a03e419c832f066a033c1b38177051a490413381d10c8a024c1418d811fa24c9c1378d5904b20b2a0e8c177019e03e419c8185073e0d541d9832f051a490413383350d8a0a0c0db8207053106160bb80cf04ce074407c833903090a0e6cf81651049074607c8339019e0d5414f8645065e05e40bd81d100de21bc0148d13078a4da40248d1d26b1074607c8339019e0d5414f8645065e0cd4141851302ca1dbc14c856f00e2074413a429f8ec64aca14cc76f1fa22092141c53f0a6e1682103c065071d06160ba817713ea069453b40f9873e2aaa067c355073e0eb419c83350a9219540bc817b0b260d9c1aa81751a4e00a40378071019e03e4137920d1a2503e619c833502f205ec2c9878d0a3a06da067cd1b28024d6c6828ced040e33c2012c75f06ee0dfc2ba875f22b21954a478025062a0cbc8a182ff0b92028c9f0810502be07bc067829f059e0a6416585c70505033e07c80cf030a039c1b743778aea4abc0b1800b0b4616341df436f8542384c6fe80c903150c566e982d885a70a9414e82d285b3002c1df418d85b20632066c0cd04c504b603e871706861a3c096905a844f0df49be40cf84e20c54067822686c34afc13143478566) (ReplayFast.packedGroup 6 0x1c5c0ac851902ae1a3c7048e3d1cae0b0c0534159868237cc6f784c11bed039632b815901ca1cd20acc5470182163c1d3819f237a05643fa43bd82ba1fd2072c5470182163c1d3819f01ca0e6e0ad91bc81cb06a42a380c10b1e0e9c0cf80f1026646f475b80410112056404380010c8a101c0728b44872b06dc15381da861f0c3c414414b9c5a01e481340d9812a47940a580d8871f16cc42a43738116041a138c5ff06421fcc1f6423b847609c21b8c00d25550c363aa8b5c859f395485b8405212d07760ee82cf20c6132c83a42cf89860ef2097c12f059d002e2b4800b1daa0efa158c1a5148d090e1608244820f057c0ac80b7294a4abc05a822302e202dc0b285a7048602d419a815f016e4abc0ac94a5065e059418f87530ec219ac38d830d08d24abca52837113c62bac5578ae9055a1c2415893f720a23dcc56984c3020e40e21b8d2af06e219c40d28a6486e30694518430d863e458458b8a770ce22ca2121c0b7016a088c0af92af02b2529419781650712094c2d381d38ea606d60b88173168227d45ad87f9167505ce1568173034a29945238179835629320b9caeb155e0a0c9f18aca82e310ec571412f881e1bac8674107883a3f5a05ac0b7086e1914097817903a610341c4833502be05940ac82430d1e163495794a502e60c340b88a65016a330c0838f5682e71a3c610824521963d5c246908f008606d20b8c16502b20e24229833502be090c34792af294a0cbc18683730eaa05c44f18a5314621c0c0b9839b1e6a0ac4869838f10f20ea41d585030a890c3657481a514c5090e2b190fd08f60c3428641b5a5fe0c8a0b8c389066a0cbc0ac816502be1d5406281b50d1e05c462581070dce3d5a0b8c15f02ca05643aa80c5036a0dc40b8838908a60cd4197831f072a0ac49fb838f0a623b541d483ab0a8a090c3ef889127e632621c7c16502b2163420084ee836b16342b181b5117e11ec1c784b083a705e40b28159016e04bc1c4858d066a057c957832f063e458458b89f516522d6c3aa82b103a64fdc94c92431689074e2c692d90baa074c5a24179816e04bc1c4858d086e191419a815f255e0cbc0ac8165063e30a452e8c5919ba0ac40bc929925b2175465e81d38a624fdc3a98ed482f34abc52e8b55066a30a41c4858d065e490c279868f034e32f443781070fb104be21b8335016e056419781650e3604bc0b2871b105a10dc322815902f202dc0af92af02b2529456c81a514ad04bea52831f03a6110c0978c2919be31642d387530ce104be18f840d22c22c5c594812f0ce21c2435c8f72888733242068b4a8873074c21c843b834a297221cc1d3081a06944fa4437816e059455b44359daa10c6298881d2532175220ac58d083a1052212ceaf1d6e130c73c4415879e13ba209c4c51ced06be2b181ae88233f647e383db1f810c762c683cf063a1f020dac58d036a4b62207c4c309823e72181d02b20660f6c8254247a0520fac81242018d163a347408e991d2e080415a418786b60d3c12340b7836e02ac05b833501563f0c1818187066a057c22d82ff0d1e0d0c7da4303866a0c0a0c3c0ab03620cd40558fc3036e05641098187096e00f490688470451100694c86088643100419043ed88020fb203cc41100f1103631480788817104c03c4409881e01e203fc07f00f1101e27e8078880b103403c4403881601e21f5c40900f10fa6203807887c3101403c43db880601e219dc41500f10c6e287833a82f30c6c0bc4263a306098a1ebc6c50e750f26124890883eb10940fa405b80b60faa126c6c104990d7e2f4835e835b00340d643bb905a52340c841b58ac61634286847b21fa18742589185001a06d21cbc4db06ed0e16921847b11590bf61c282fd1db60bc478142fd85e60bf21c2ced31de10db678d80e71ca10cf63358a3700ad0cee23d8897248604f407e42db85b6130c2608f7286370eec7ca84cb21990b3e85390a11f1213cc262803500ad07d628c83e483cb3dac16d84c520710616124837d073e0db20bccf87213e131485240cb82f215942a5858f2395032606488cd14d5032606480cb160903e60c280f882fb07d40d28a0914c6299452683c914b9046e7338e7105e628c40d28aae821706c419d817d066a079414b810b02364f5419e411b804a0e5c142410b866a28f43308335052e002c02b8c0901460e1408d8daf0fae4c3444090e927aa1e141ac831b0216489448a807882fb07940be82ce878b16a41e240778c4201dc2c6916a84e7251413943d196160a945aa43998d2a29421c1c8db07060e621e6c3e10323064421b8078859701e4322819084c712ac934828e84770fa403c412d85560ab416540b7854e06c205accc30dce30ba047c6ad004a1cac02b80b504c601e41d3877d015643a48de91ed0e2e01f404480d1011e067c233852f0a7619d42318525083a47141a1868f215e429c2618f9c816b02d433e826308e2374c18a947500f20e9c17b803d125e02ec00f808b11e902d605a865703521c5c03e948f016e1df41d380ab058e056423340b780fa1c5c3be826300f24f54055823b0d1e0d0c86340b58cae098c03c83a7001a0f5c05a803d016e4b54461846702ba146c40a948f27aa04b2131c3cd0d5a0e9c1e8877d18e611c4012872b0156015c38b807d04c60fa481c80f301e239344978eb487a3)))) (q (q (q (ReplayFast.packedGroup 6 0x4b42b18029000a03c407580f301661c5c04a849700ce231c6ff84c11c0902ce0a39494812b04b402b833d0cd628cc1da839f020e157c6f286830ced01460288029000a03c4079812d006601f4032806f00da01c40b6833527f6025415c8deb1bce37bc26180b3235237a40fd9495169502ce6f78df504e20faa04ac07100de0194006920d06fa036c05f829f226a47041e5402983aa04b2002c12d0066001405992af1ec60b640888119012a1c32010d0e906f60d64a3882e30246097a002c005025a0ce407880eb01e600cc03e802101fa08b40b6816f00e603ec02293b702a20e7c8719229005103f6002812d0672189c07580b306fe4abc1ba8119002a0f7c41582370116054c13080fc816702cc0968627034a297415582a514120f1c50b40b3825a189c03e8ae305560a9454583c71535008619c86271ec63794735808b052a098408d400581e203ac03e80ff078e036c736812d01fe0f1c313807d0042001405988df01b6037407582d503ba3bbc7948f2b04f61ac415481a51429077607f807d00660f1c06d80eb1e32001407f8021025a01f419c823f0106022c1e380db01d60fac0ee84db09b246220eec40903b703ac783412f825e3b1475983db1d5504be0978ea907c23ac2097c3eb08123a92086cea71d72102475b40ff8672001411f808b0e9604b41da862701fe0e7c87183df06a60a4420c828e81ff04b4313807d01fe4abc14e40ff825a189c03e829d00420ce4002823f02a6020c3a5812d0c4e03ac1bf856906ea04443fd92dd03ae191c07ec2fd051a3162002c021067204b4019822502da05bc039804b000a0dfc1ba801507be141c0eb4005867200cc0968021044a05b4039807d02de03ec0a8804b000a071c014c4d90251001619c8033025a0084112816d00e601f40b780fb02a2012c014933f0c4e0a741cf824f09b20012010c12d06720ed43b0862701e200cc03e82410472021c04581eb073e0f1c87183df03d248a41a980210e2e191ca0d84d92556076c07e82751d8e3b2c2048eac81fb03ac958810d025d008609681eb06720e7c91490e3078e09040458087259608e41da87610c4e03c4019807d004211a407e80ff03b6077449781fe83bb39d47658ea3000e3a220edc7ff034e06941558a08825f3c5479683e11e1903fe0a9812901fe0b9402b87e7025d03f619c83b501161d8426c80570fce03f40a9812f825e18cc16081dc81fb076c0b54021a1c60ce41da808b0ec21a3c01092450ba5008619c83b50ec2438c34785630c4e0f1c8b9839f2452022c02b87e705461bf42f980fd02d600840a840fd8ea603140a984a301f90a8e19c83b50ec2015c871868f0c4e0f1c8b9839f24521d4c04580c508fa0a8c0a984ad01fb045407e80c1084903f646180fc85470f7c1a983390c4e05ac0a891cb226e4ac20f5c12d06720ed43b093b903d60b6415188bb0ce643a41bd812326ed0a8e19c8241011604b431380eb00fa0a748b4837d06b651c4136846904ea07fc00082c11dfd07ae19c8239026247dc09680330b1a07aa14ec28d05460a745fc428d85560a945b7426791920f420edd0fd28d212ca096c07d0452076c153837f06820f7c0db403380fa00cc28e851505b208a2019c0330156099c1bf828d04fa029c1ef812c851b00cc13380f30d5a0094395828d068302ac225428d86fe116c1cf91df21d205941a1868f1cad099e03e82288067144c16c80f101d6144c03e803302b605943fa83b50cd6099c32287e3045a4a7c130849704ea39e475784cb1d81099e2898165076a19ac3b0815b02c2146413382751e3620b4787849707c20fd48e28f0684eb00f4032892f26e60f1c8ff4267a3da3a7c75c8e731cf201941338eaf07c2132c7538ec107ea4712133c7e704ea3a3c45d92371d7d00ce07580f300fa00cc3b191bd1c02036c04a92db19d500ce079807d0066191421c8e50806703ac07985130a320ce41da8761237a38041338e53051a0c7c12f8e57034e00cc7189304863f0ce418f88d484cf0ce422e834104ce23521a0c5e50c7e10841348298851b1ac435b8e551ca222d41eb81e705190cfe07580f31c010c7e12087e7072d0b4e274837684cf1f9c1bb41df894e09ba0d0c24f049202ea03ec1df0256068403e8dfb0446189c13342c3866e041a0efc2c303be0684313812a85870b0c0d0858f07424de20efc12b03421d8c0d0858f02564bfc3ae92b50a8e01f46e3862d03be14c442e80572766242c6fd84990d1e03048d982b9039e101c00d870b16890b0e0d087f5025500160028128857303cc0788df2825701f409582a185420a741528bac85432fe41558b6e82570684a52812b0cd2374c02b83a127664ad403e88a506fa0eb41d9831f0ea60a841e882ad17f10a8615082a518522c9c34c8b58834302ac03e844a814f09f416982ab067d01f603e80a7033f09f415581da814f067c45280a6833f0e9c639858f00fa43a4053824907f6040c21f810726f20f2a0acc921186a4f72040c081165103960b0848508c2164c41a407d81ca195c07880ab062a01f415c839480fb023c03e871701823b02072c90b014f163c1d3819f01ca029c1de92fe814f195c39a81a10b1e039440a91870aca0e9c0cf81a901e203cc053864523de056c8de804906ed029e1d38a3321d2163c0cf81a90cae193495a80870672) (ReplayFast.packedGroup 6 0x34448c91b301a6480417d81d700020184082804706020a140528022808f35ec023406182fe0184602823a81a3053c0a0832f1aa6109c9f2861f0e2647441d28dab07e605341a891110a5e14e49468059027611b4068831701ca04840b340238ac2008c3c790f306c2011a02cc059065e0e940934059a7660164395868f068604b48224059874a01620e0c0db025a03d477c41a98ffa0074419419f85d222bc0b7414b86f60ccc87581c728e234b495c40f99f5e02ac08540ef85b60792074c0870351033e2b2830480f3191400e863e80c7033c0d280f880ab0df40ef403ba66e127200ec01d0bd617a42f285e70c7218ec000803b045a491407781a103ba015416087f700be1ac4614947121d5017e0a58e54807717ac000801d0bd217942f386390c7616cc0fc805f20da420c8609007007646643ce86a700c621541768f1d226a0712031c01d0bca017c83685e7218217ac00081f90bd2420c01d91990f3a1a9c80386390c7642540318fc9039a46c40cf405f8c7244d40e085eb000200742f485e70c7616cc2e881f901d22154176948d233a056425d805f038601e40e28eff1e3e18ac76c40799fea402c71290091eca01e480187c9201a180c17a862e838b016c72a906f041201e486287c92159070e7fd908500b63c1a02fc7a9232607140e187a9232607140f590711fea38f48378eff1ef201e4324827f00be41a43e4907283d70b040c440e98bd6000400e85e90bca179c0fc81eb0f52464c074902683d700742f4863b03f207320e8c1d11c49073680d90271fd240bc1ed8063097212fc81e91e11eda0bbc82384e30e3107062f58001003a17a42f285e70c7218ec2d985d1046e215489a81c104ee06ec09580da838307e412c81c10f3a1a9c0e68ff51f9241820e6c1f904b207043d088570f3a1a9c0e68fc920ee426484b82c100b61ac43e292931e1e30a475784410dca47f20e6cffb1ffa0f6c0199002838303a40e081c3a936417a0cfc277240e42fa077c1fb204d03a601d8d7d0616466482282592181015682f906107d238f201bc39f075a1fdc88e401d803a00cc01b401d8bd608d42f48159000200dc11585e50bce18e431d85d103f203a407780551ca6393c0e1848b0f4a465c1e9801d033d015607481e900f2400c85581c30f3a1a9c02a90ad24820732074c1e92106390c7fd81c30f3a1a9c02a9085248203a478341e983d241fc721840320ed07a60f4807907d242420f4ce4907b6393a0eec1e9210507467fd83e91ff9052e0e89084806f08d42f585e90bce18ec0fc8001204e41140a5903d03f648ac7b6803702c63cfa01bc491006d07267198dfd1c1a065c07c40ef9cae01e4857401d888208ac11a85eb0bca18e431d81f90002007412a880b119e35f43ce86a7039207740f587f701dd07ae2da85b3291a46142c6801707ba13542d041dd8bd216d42d9814b207a38b41f4902f291a4614a5784d4839318ec31c8235003a231422085b30ad219dc8c281fb0c7618e422082350b66231433b918503f217ac00082551afa1e74353822b0bca03bc90381c9112603aa077c0ef1c9238947e98e5481df0fa40e880551ff900762f580010bd217942f385b303d60a04224844106ce03bc0ee80c1003a09640fdce2d07d240ba00ec441003a0e1c16c40ef85da46149f080ee83d7410472981e905da03a478e41e9a12a0fa472941dd9be20fa475741d187d2425a0d0d0991cae0fa484340e187461f9c995920880a3014403c80e11e1505f62c6886f0ee217520acc001279e00ec721408181022d2a067c0cf1412197c0e841198232144c0a4832b086205b208cc3470426069408c411b8566190c1bd832928b504660a78192821f0d343af80d302321c741a6839f071a0a5c22d87bd05b20f7c91482ff281e030c05b816302221fec08782650595046614b801481ff3aac1ed8ec481fb0c0c12383e1081240c2075c34f254102a609680ab018202a474a40599b56016204dc44d129e13142608f82812b0afc7a9407d841a30a2028c07906763aaa014c0291e123c441f08f26805300a478284091e2500a61ed83eb1e150066096803300fa03cc07580f1000a00a400c8051012a026c70080b3820e00f49b3409b9bca041c3fa8801087239ba04ac05101e203ac73680f301d60144700812d04460144014800501d600cc083803d076a02541298f1901661c5c3358fbf08ea3c8a04ac12d000a041c014822301fa0302028c12d003200cc9bd8029000a03ac03e80db239644148f2839f21d228cc4558051044646f408383b502d60544129875302f9014600c803326f601f48f28005223246f200cc00500fa006402891e5012a28b48de409580fa04b400c8051000a088c04a80db01ae0e7c04d8158812b01f4019812d0052006402891e5000a03c48de8107007e036c8e5918d012a4f542928128812b041c1da87610446479406d83fb27aa1a2c1a48ebb0de20ad2028c0eb01e6380404a812d000a00a400c8051044603ac083803f016503f600283fb04cd02ce8f68eff1e3608741e8839f03424e3a04ac12d000a0064028822301d600cc19f8107007e054c14a8fbf079e3bfc78c8eed1e1e3b649cb85d50406130c364405181d603cc5168e00803300a4002812d00320034028809502520cd49ea87f504cd025607580f3012a01ac70040958066)) (q (ReplayFast.packedGroup 6 0x43c0dc80d3019a057c12c819303be093c36388a900f210bc2f283cd058a1cbc345824d0a6a080c0ff821102da46f409e814f0026011492c8269017a0294a3886f50261057e0dc819303be093c09d81910276080c0a781df02a613bc107861d02be06e406680d303321a2c1fd81050c8e49ec38a41df83be04ec08781930372033408c872e83bf077c123825721d20dec96941df8276091c12b81df188a06e4066814f0406205c087875301a609640cc868b11520fec8bc825b050e00c4012425b848e095c09d810f0372034c066825903321a2c1fd88a903be05ac62281ff010e165c9dc82d51019096636388a910f6022c03c42578672041a123c193048e39748de4247827605bc08781b9019a034c0c886c71152091a129c1b9032604ec1b98155041e226412782470321093e02683f8848f0ce46904245a0d2417c1ed906084770e0c11cd0b7215a0fac84b41afa0fe42441f090a8819f08a423d8153035d0046067801082fb05f400840e981d2004211bc2bb0021062e0c58010846b1054008400b80160042115c627002108a6a4a80108447088c008421f8baa00420d7c1af0021087643b801080ef01dc00841f583ea004210cc2530021032e0658010842721d400842118f720042107c7c10021083612b801084130e240084205878a0042101c3cf002107fe1c88010826704cc00841fb902a00420f8c75d002107ae97f801083cb1d1c00841df8d0e00420eec357002107662e9801083af43f400841d5a55e00420e6d4a5002100d601a8010838f28cc00841c59bf600420e0d35f002106f61ba801083730be400841b79ec600420d8d29b002106ae95a801083331fd4008419389b200420c7c5a9002106368f7801082ff1bfc00841678f9600420a7c58d002105362cd801082831464008413b8a260042096c5630021049e28e8010824b163c00841198ec60042088c7610021043e2d380108217168400840f98b3e004207ac59d002103ce2b4801081a7159c00840cd8aca004205cd0891cb2102c85d40b7880a3962057cce30e123172012ca77004a2d52055c3ff0489009e00880c50ea6009a054cf411e8a130479e40a781020b1a047c43306dd01ee2fa801080e30e748784059915221ea011c20f2035005680c81fd1fcd004600880150046029a00ac0150451004600a82290022005405480231ba6023c0698059025a02ac00a8e95125e03347794059815601640d8401581f20054038845b0d1d01c60388315002a116c0a0407186fe477c07c802f002a04b422d833900f50046008802303260464008c12d0022049c19c80b700e2084c0d28193014f374c17b401184fa0e841cf80db01ea03740088ef680f702dc1a1868f1c6d01c609280150ec900be16c80e701e63bcc01780710a2a075403f81b680e30dfc18a83df01b501be11b823f009620aa017c1d5002a00bc22d812d0156042c1a1868f208900be8a880af06fe1ebc43e80b90ae6075403d801508b63ebc09681110b2e1fec0b682cd031a0d0c34780011ee206240de802f00de01c43858fef26aa40da012cb3b16ba06ac5a04015802a1cac05381250d5a0092053c00b002b1d84053831501b61d8400a80a784ee0e7c053810e818745c49f38324814f1d8414b875f0f7a029c33f80ab0185029e3af87610aea48a422d914f0672397417f80b702c60f3200ac7610ebe09f414b831501ea004406e8015014e3bda08dc5ef11c10416082832f0146052412d87c101164e4494f41058eca028c1b2812481cb0fbc20681a68147217c05180e50a26143c197811b02c2008c173814902760d0c94f810503ce070209dc2ff0451046e08d80e50a1e05240a68167029e04ea0b3c14d01ca144c055811b0a1e05240b3814fa48a0ddc92392aa829b039428980ab0236143c0a4814d029e059e2d5823d063212f426f8376829f49141bb84db0481053607285130236143c051813b248a0ddc26d85ef03e21fac01191350ebe47441a1812d055e0adc7da413b8a26143c0a4831909be0ddc26d8198823703942878513014605240a68645065e1d7c09d814f0b66046c1a181a10f924a120a7c643109a063a0a6c0e50a1e144c05181490662007409d814d029e4a7c92281a0829f0e743af90e906850536068818f0c7d04ee3c3816681cb052409d80e482830d0c0e0413b82920c740118193023306943de8212820b0414055802323a204b480d8fc3056e0002082c331020d0396197816c81a3191400e91388147028c2c681330146144c2c680d111061a3a068c0d1014747440518149065e354c94f8381084e491408c40a381461a3c8e192d70e6e1d7c13e910f0d421ad2051c32f01460394092839d265e06e434740e58146052428780e5248a13cc96c870f0e2214bc08c83810209039605181490d3a0c6438787110a1e039496c852f020a0466287870f025a0e2c90593f101f904168ac825d024903960a4850f116e05b2051d29b01ca0cac051868e81cb0394289928081cb144c0a4843481a3046417c40a5987e007411c40a38ace3b52030c061000239a4396821927f23a5a030c21f040a084473f8e6527f23a1202cc0a3014a45441094047a04e102481f4023874a0cbc09383150426053c946832f025a02ac0a08059074a47446d580a91aa64f941da805706a2109c0ec814d1ada1d4c38283f507e6) (ReplayFast.packedGroup 6 0xddc0a08fa680cb030c078868b0b920192078c05d02c203d44258065818647e444280b500ca03f475c80f1207d03f607e83e1205e03c475740fd9d4e03c4813406580ba01940b080f5257601e43228233109622a48fc87391a564ab2061c05d029a067405a813b028219ac7d380c301fa0dda061c1110d16017405a814d033a04ec16c80ff0222512445492c70e260594061810503e6005c18c8f8d2126401478d8831216d041602e813b0cd605340ce80b511ba1c5c24b83c7113903fe02e813b0cd605340ce80b501fb179489c81a900f2191424b93cb113902d605a83f7022222a205ac13b00bb017408c8111115201e405a80e390aa064205ac119022222a403c809700bb01742f7845d110a038c05a80f982220eac450868a816b1b1c05a40e3a50e22140b740b58796064405a8fa681a707a40a78133023200a2067c3e503020f8c19185b30d020f2a04bc097035d02d60c9886b077502ce88988ba81070694154406980060f9c09d814f019a07ec07c80290ea611ec460822903b2031402d4047844600ec044800307ce04ec0a7820309de05240a7810b040610b40c7864709d900ee045800307ce04ec0a7820309de13b40a493968053000c09d803b1ba602540418153042200a4023800307ce00ec09d80a300d100a61f38645223202cc014801701c603fa04ac3390169020e051813b00060f9c0af803b00d3006407e405b829e165c2738246807700141f1400781b60e0c44e8ed11e023b940038f2a8007000c002c0cd0371000e00280030116021c09d818306460e3c06740058006001409d808b040621740a7810b01a607fc00982130326084411590830506016c1584005800600ec09d808b01460014023c13b040608ac0684005a1520014023403b8276022c101885d029e042c06981ff0026084c0c982110812016c855822b05620a0a001c13b020e04d403480030c4a025401d808d145a102402080831e9e001c000403b8c4a04ec0878753029e042c06981ff0026084c10881071ba6088c012817102e600ec3784095800601a409a80950276043c3a9814f0216034c0ff80130426084408290830446043614181a514ca291c0bc8a5c820b189409d842d07e2041c0a784bb028607dc82f907f1f0206ec7fd4095800604ec1018211020e217400bc1990871000e09a8003210204ec0348203029e005c0208fb9011a025427640179f7204ec0a7810b01a6080c09a8193020e13b4277905d1f7a04dc31e81531ff241f417481fd07dd000e09d814f026a080c0838003002e108c27684ef029206649cb40958bd6088c9534017820e066400b803b003240fa01dc0890276053c08580d30a6a041c622810511de073c16e8112802f04ec044814f0216034c29b8535002608440c98107002e02540d58c45020a23bc095810d00760b7c089410d8252472c8f640958026005c09d842d029e042c06981ff0426080c0c9810702fa025427590b520d600c48028f8d05e22c9c58e865b1655025609d820302fa053c0858107103a054c83590a90062401485d8f5105e612345904017820e0662001c13b00d207fc09a80130426080c1088193020e028c00b808d145a05f4a13804102d6000c2758fb9000241ac8028f5128d60812035c8d70129000e101814f097613b4122829b000501a609a81070276019c94a806b010a01a488480a30386043401490011f0e065c83282f1155d070e3128029042e076c2048f7f03863fe20edcf851ffe076c0cb820b14d9085e82e840920c508160fe89eb13de0bcc24690cc800741ec84f84111e9a3acc15f848d000621a4411832c83b720fc7c241358326010c09a85f70409070e0cb820b042d04d600081c3026a041c83041c386be053c09a804303b6070c051801726e602342cb83af1e2601a47c38197200207f410bc2f114d9070e0ed822506be053c09d8135020e07ac11a8203115e054c0a4877105d2428c7a681c32001076e112835f029e04ec09a8043020e12ec2ec8217043e4d9c622816b0642080c3c48771109e076c300938a843f04ec09a8153043d089609d81352121076e8008f371f460ff48ca832083870afc0fe94a283771acc1878320826b010c035841d011904ae05d80c10132084a086c4f30c22053c240409784a6070c8404017801e005c0464083a0d61024834405b8882004c108805b0466020c0489427012e0df413740838116084400981f908820f8c02d823301060d9c000813b097603041e18135068a35f2041c44101063a9c04882788107409c8fc81da80b7022c22083e3010604ec02d810d0fa6094a086c13b011611041f1805b010642a484083db0fa6424a02dc08b08820f8c0518013042204ec02d91f907860434144827904a610249229299210a420c7fd90890d5e0244117905f0d96250a02dc08b08820f8c0fc812b000206ec02d9245035e094c0e1c3db2125016e22081c308120a2485b900500b63c6a0e1c441215a0f0c8018f1900b7030402d82550d5106ee84290832102094c92281c30d4e0b22095c08b08820f8c11286cb052606ec35a8be106ce3c1c813812b0efd094e0d783eb081241da127c2b504963a62126c5e90409087e101821e848f03340bd911e81a3053c03c80d111c5077e23d821c82bf01e40688570802704ec0dc810f01a603340ef815f0d8e22a403c82530276))) (q (q (ReplayFast.packedGroup 6 0xcd448b803b0412374c026818880170fbc0c4400984963b32002c01b043204ec001803b02de05b409e80730412053c10181ff0422004c002819b029649647e74005803604ec001803b02da052410c816f040604143098005021e1d4c6e98024800b07e4320817d0bd60852001c209000a000c00d802902760014004800b0ea602b400d8069036e4f840ea815304ae06f46e9808b0f7a0c1c1dc80248013001400480470145002610480050006095c1da8753003601a46e981b50036022c014400380060f9c09d814f025a008423d80090452054c45940058096001401c83350412053c017813301ae46f43478677009203640c4402f8dc200144688039065e006419a833900963f44104813b1ba601441d583a901061ffc1f781a51f6202ac18480f3015a4b7401783c92791020e039813b029e075c08a84a102aa027c2784051801606c4026c195015500be1048dd3003603cc1bf80ad25ba00bc34581c8809704ec0c8403980ea014401c813b02da05240b782091ba6006c06b80fb029e04a4026804b011e13941208771044200945aa830d16b5014601c813b02da05240a3816f00e608246e9814f003604b408e847b119605ec2a58099013a014411f814f0f060e7c050405183a606c201cc13b02da051c0b780fb00e608246e9814f0ff608640288121007101463478129009a01140259105011e491411e822107de005c86580511cc101d619a93d500d901ce29a81b880db4ecc0de801b00da0196041806480db4ecc06d91d10036037400c889d1ded019e1c180190e2e00c482c40658df6030c1cc8a0e80b731043848c94806312940d28ad909fe2baa010c02102820cd408f911306f6048c0119419025a06340dc80310f22045c0d9403180420cd40a08123025a06e4087802307f6524438b8014804705a41b9816a804300c4091814100b60b0c0328023003601a4416802121c6037411d405b8246050419a816e8073016c18d40218042006c19b8644804300c409181410036444c032823305d21bdc01040318282048c101821c804704b40a0812304060cd437c821d0086444a00ac1110232049c16c8031002a01b406f93b7024a4ecc1d081eb075a0df4060868b237a00640458fc3049e008c0004015806219ac09381c5002a05bc07d815100ea049c0e2889d092500c609381ff05b204640188075007207140a880fb02de436c20e806700e6059c1098bbd000d019ea1991ec807300c409882d9024e044408c80df024a4ecc1d081eb075a0b841be868b05420ee48de808b049d00c60938119079610b40a9808b169a00e406f8125276607ac0bf8fd101ba046c01886b516a900e61e582d9038a06cc00f811901ba07148f6942708be1ad40b840158cd6049c0ff80670366007c06a808b02a62d3408080f71246075408881190852108c10e80970882059c10980bb04d6527c43d9383000222ec00c90450152406c1f780390029025e05e91ec8127024c04b86371d61025e2608412812739f476484c31d69006e111801b016901960b7804326cd006e00d88450331006e05a8141019e42340328097017e08ac049801b089e068200dc1410126523c00d40bf81a602d204bc09705b2033c060822b023202fa067c0b5019e03c40718097023203f2071c0cf016a025c1ea40cf816a033c1bb80d382ca0662067c45d02321b42032c09705b20194a3a918680cb025c16c806509d252344204097829e04ec0f581190362025c111813b019d025e07182230276025c06981e9232246741088223014604ec0a78203041e205c0b693fb066e0a6a069c223012e04ec7dc80d3021d025e09d819101fe025a071c13b025a11ec25782230146053c07183850daa4e6a071c13b029e041c0f880e2820f077c1148153011d038e09d81df024604b423d84af0ce6088c0714105879610bc026824c81ff0f9c00140fd85a61b3a05cc127027603c405c40f98222043a06bc21105b101ae035949881674ffc8cf83350165030e3498697143500d643d88a925ae00d205fc37d076a0ecc1ad87070a86041c2f2810f0282049c0fa841f089e191401a801b0341007600e80da81270cd40cc401d817e0df41cf80930492350c00e80c3110e4482061c249073e4f5444388e8803b024c1cf80bf0492350c307801d034606148e59105015a47ac1fd82312602089c89b40bf86fa036c8a58249220a078c13682d11dc202fc307917e80e7033430c8206802301cc07c815b02820b640d5815d028a030c00891050645004688291e501ae4bd400840b7816e42ea061c01706d901ce1cd80f902b6050426d804908ba218c43692ab0b6e16cc2439477004e04ec0398457029a1c6411b815d02ae0ba406189510441030e1f78081018501ce0a092ab02b6136c0bb836302ea0d549a8839305d601cc0ae822107de005c6ed40f982b603e205cd48d0f3602e207cc4e106ed03c609d81410382461c2d98370816f02dc84d40c3a14e02dc86840b58232043a02ed1690c89014e08c805300ba044434588a900f251dc0ad8377041a17bc22e80f90ef60fec1c182ce80a7046402940658cee461a029c0b500ba030c03280f103524aec03c86151152014c39b873901fa017c0d0838300f218540e8864503f217e412a827703c21ea48c980ff04d246f207fc15928b2000207ec20d1006117469591b281e3) (ReplayFast.packedGroup 6 0x7540b1836a800b0e7c0e3800700020014197800926420f7c0f3815b0d39002600280070002049c0a08003002200241e0868e8013001419781ab0002049c0138007028200241bd811305cd002600b804d217100160028007873e0004093801b00f219143fb8615223a0f7a002c01b000600040a0800f000a002c0048007208a430435b90b8801f000c000812700360cd487186450022073438b8017006242ea005c00300021c5c02b81270282006c34788bb066a438c88780110382073400b8f8d04a242ea004c00102820024991868e80130004991800900664112004c39f0002049c00d800900ba001a004c001024e006c14c8079000f00040a0803300061c5c093801b208e40fc01880e501d20c7a002c68f0e2e10f40d390c680030024066810b00060b6400d812500020374002837d1aa6019a002c00504ae049400080db23da006c06e800305b251d4007871722da0e746a98351000e4a7c00a8312800f001412b8009000201b4007812501b647b401e80cd0a76495400d80dd02a6002c30880068017001412b8003001e1c5c188815300120004036812501b647b401e80cd0a76495400d80dd0e2602940058006801f001412b8009024a000406d91ed007a000c16c80bb003e01b4066853b24aa006c06e800f02a606cc0388077002607cc00ac08b045a019411c401380361854003400f800a095c1da81250002036c8f6803d00060b6405d801f28ea01b4335811102d6026c09480b122d619cc0ee400180060e7c004800504ae0eb41a9826307f64f541da81250a760334335811105b2006c007803d125e0a2c05d925501d60004285861b226a44dc00f809b040e1bf40a981b3253a01ac0f386f1162d003e001839f0012001412b83ad06a6098c1fd93d5076a049429e853b0a7219ac088801b02ce07948f684bd0bde45048b983d90532032c0008a390e264a7404d86f102a606cc035802b162d0026001800504ae0ed4088875305b2006c0078009024a47b406d83fb0d16437c0868eba801f000c0028257076a19ac08882d9003650cc06091f906fa0fec0e28d530e2e00640d980ef02620d7462f8c5d18b231041a58bc08013003c001800504ae0ed416c801b0012021c0448041007e1914029809102d6437c001800504ae0ed43358021025e0e746a98351265500260078003000a095c1da866b02220b6400d800900a63f3c00980210356354c1a8835300460a840f680e1011a04bc3fb86788027000c16c90de801304cc00a801d000a022c0018257076a19ac08882d90036004c92e868b004206ac8e8868f004600247508ecd04863a1a004c2d7056a175c00440238d16018c74c40218222006c34580030e2e006474e8e99087a086c0574013800a022c042800304ae0ed433581110ea60b6400d837d07f6354c0f782670e2e004a00ec0050116095c00182d921be0df41fd83ad00da061a00ac0050116000c12b83b50cd604443a982d9003616cc1fa801500320af400990df06fa0c9c2f840139d3a3a44746843d094a0204057820b00250056001800504ae0ed41fa808b02220b6400d839d1aa64744493837d0d1e04a47e1868b226a00040358c2904e64382007c003000a095c1da866b05b2006c0218851021604cc1fc818f0646474c20b85b307ea0214045800f012247b486f809302a6067c00a80710fd61ad40df8000802b001412b83b50222006c00c82bd0401003ea19805501810016002801d11aa000c00a800f00ea3f4438b80191f62029a00ec003000a12ac1e54015800a000c197816d079646b42558070801f00140c8400d913a3c7a005c5b727ad00261568bac800b000c00d8005001600241ce832f124e05bc16c8d5323a201c41be861500f2066c03d81ad02510026002800b0c4a000c08787530222002419c816f0cd6003400182d900360064007843d094a02bc009c3790d7e016a007ce3901da039c74e8efb008a47aa006c00306720b640b7800b021e006c00680790fee185401b806d00de2294033400d867205bc0b680fb00060b6403d81ad002a438c0944009800a002c087801b0c8a0034007801300f643a400d8645079a3f4400181ad03f6049432085bf268a4704087811101661d4c16c801d05320794004920d01020da40e5401d8036040c00e8383039600640648ef68027003400d8645000a043c0888059002603cc096885b079a012402780910335004e005810f00361914006800f21d24d140858125079a3f4400182d90336042400e808128f5003e001839f075200540b6400d8036001494786448017000c38b86110006006c1978d5302de05b41be831100160fd4320400581ae0012005d1d100dd00163098003000a1d240b64005800a000c19c83b1000a106c00d833901f202cc0ee8613066a000c01193fb22d5002621581a70e1601f2002c613003601e2001c0030036001409d820301a100160c980d70006006c01d8005066a0ce40068219006a245c1048dd3001e0fbc005801d23d60ad4004400f8006006c01d8005066a0ce4197800f001a500410c8dd30026031c00e91eb21be018400c8dec801f1854016927727f6062a006c01b0006001419c8335122e0cbc01d82090276374c006800f24c644140058013005a0c1a009c1cb186a0a4a007c00d001e006c001800506720cd46e980ad0206035419c801b0006)) (q (ReplayFast.packedGroup 2 0x46cc9558376801300241da400b81ae001400d80dd01b6019400640098002006c09383390c8a02541978335000a000c00780090016020491092ed07062412007c0030e35002e000801b024e0ce43228095065e000c004808100fe227a004c001024e006c19c8645012a02e405b40078706017a002c001000a) (q (ReplayFast.packedGroup 1 0x409381410006006c00581cd038a0e8409f813902b600243a980f5018a003406e91b30bfa0c8c003400d824a05dc99e854b090e0edc2db85bf00f2) (ReplayFast.packedGroup 0 0xa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29372 : (runProg 6 (evenMask 217) (s29372,get4 s29372 0) p29372).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [12] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 57] [12] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h8 h16 h40 h60 h76 h80 h88 h96 h103 h104 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s29372 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3675,Z7599,(R u1 Z3 1)⟩,⟨Z993,(R Z5094 u103 103),Z993,Z993⟩,⟨Z1818,(R Z5586 u127 127),Z1818,Z1818⟩,⟨(R u49 Z2579 49),(R (R Z6740 u40 40) u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z165 u12 12),Z3877,(R (R Z7742 u40 40) u104 104),(R Z165 u12 12)⟩,⟨Z1169,Z5213,Z1169,Z1169⟩,⟨(R u109 Z2121 109),Z5798,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2779,(R Z6947 u88 88),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z447 65),Z4314,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1382,Z5328,Z1382,Z1382⟩,⟨Z2253,(R (R Z6000 u40 40) u104 104),Z2253,Z2253⟩,⟨(R Z2996 u124 124),Z7124,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u16 Z683 16),(R Z4634 u103 103),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u96 (R u93 Z1530 93) 96),(R Z5465 u103 103),(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨(R u45 Z2393 45),(R Z6470 u88 88),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3395,(R (R Z7354 u40 40) u104 104),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3725,(R Z7641 u88 88),(R u65 Z29 65)⟩,⟨Z1009,Z5118,Z1009,Z1009⟩,⟨Z1853,(R (R Z5635 u60 60) u124 124),Z1853,Z1853⟩,⟨(R u113 Z2617 113),Z6807,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z244,Z4155,Z7779,Z244⟩,⟨(R u8 Z1207 8),Z5240,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2171,(R (R Z5827 u103 103) u127 127),Z2171,Z2171⟩,⟨(R (R Z2834 u103 103) u127 127),Z6987,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u76 Z500 76),Z4374,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1415,Z5356,Z1415,Z1415⟩,⟨(R u45 Z2297 45),Z6142,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7149 u40 40) u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z774 u80 80),Z4667,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u96 (R u93 Z1582 93) 96),Z5494,(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6544,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3491,Z7490,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3763,(R (R (R Z7662 u40 40) u88 88) u104 104),(R u65 Z64 65)⟩,⟨(R Z1041 u88 88),Z5159,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1924,(R (R Z5677 u60 60) u124 124),Z1924,Z1924⟩,⟨(R Z2676 u124 124),Z6839,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R Z297 u72 72),Z4207,(R (R Z7809 u40 40) u104 104),(R Z297 u72 72)⟩,⟨Z1322,Z5283,Z1322,Z1322⟩,⟨Z2197,(R (R Z5850 u60 60) u124 124),Z2197,Z2197⟩,⟨Z2867,(R (R Z7014 u40 40) u104 104),Z2867,Z2867⟩⟩,⟨⟨(R u76 Z544 76),Z4444,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1474 29),(R (R (R Z5394 u60 60) u103 103) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2322 109),Z6278,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3208,(R Z7231 u88 88),Z3208,Z3208⟩⟩,⟨⟨Z905,(R (R Z4710 u60 60) u124 124),Z905,Z905⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5529 u60 60) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2513 113),(R (R Z6608 u40 40) u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3542,Z7525,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3829,(R (R Z7697 u40 40) u104 104),(R u1 Z103 1)⟩,⟨Z1118,(R Z5189 u127 127),Z1118,Z1118⟩,⟨(R Z1971 u104 104),(R Z5707 u127 127),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2754,Z6871,Z2754,Z2754⟩⟩,⟨⟨(R u8 Z354 8),(R Z4250 u127 127),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1353,(R Z5306 u127 127),Z1353,Z1353⟩,⟨Z2224,(R Z5871 u127 127),Z2224,Z2224⟩,⟨Z2946,(R Z7083 u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u76 Z606 76),(R (R Z4580 u60 60) u124 124),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u93 Z1493 93),Z5419,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2339 45),Z6396,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u96 Z3306 96),(R Z7320 u88 88),(R u96 Z3306 96),(R u96 Z3306 96)⟩⟩,⟨⟨Z959,Z5069,Z959,Z959⟩,⟨Z1761,Z5568,Z1761,Z1761⟩,⟨(R u49 Z2531 49),Z6706,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3613,Z7564,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3684,(R (R Z7608 u40 40) u104 104),(R u1 Z11 1)⟩,⟨Z997,(R (R Z5099 u60 60) u124 124),Z997,Z997⟩,⟨Z1826,Z5611,Z1826,Z1826⟩,⟨(R u49 Z2589 49),(R (R Z6756 u40 40) u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u76 Z182 76),Z3882,(R (R Z7746 u40 40) u104 104),(R u76 Z182 76)⟩,⟨Z1186,Z5218,Z1186,Z1186⟩,⟨Z2136,Z5803,Z2136,Z2136⟩,⟨Z2783,Z6956,Z2783,Z2783⟩⟩,⟨⟨(R Z481 u12 12),Z4336,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1394,Z5335,Z1394,Z1394⟩,⟨(R (R Z2267 u12 12) u60 60),Z6012,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨Z3018,Z7130,Z3018,Z3018⟩⟩,⟨⟨Z715,(R (R (R Z4639 u60 60) u103 103) u124 124),Z715,Z715⟩,⟨(R u93 Z1534 93),Z5474,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2397 45),Z6500,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3422,Z7367,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3732,(R Z7645 u88 88),(R u65 Z34 65)⟩,⟨Z1023,(R (R Z5124 u60 60) u124 124),Z1023,Z1023⟩,⟨Z1860,(R (R Z5647 u60 60) u124 124),Z1860,Z1860⟩,⟨Z2647,Z6815,Z2647,Z2647⟩⟩,⟨⟨(R u8 Z263 8),Z4174,(R (R Z7797 u40 40) u104 104),(R u8 Z263 8)⟩,⟨Z1214,Z5249,Z1214,Z1214⟩,⟨Z2179,(R (R Z5831 u103 103) u127 127),Z2179,Z2179⟩,⟨(R (R Z2838 u103 103) u127 127),Z6994,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z510,Z4395,Z510,Z510⟩,⟨(R u96 Z1440 96),(R (R Z5360 u60 60) u124 124),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u45 Z2303 45),Z6155,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7158,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R (R Z4683 u60 60) u124 124),(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨(R u96 Z1639 96),(R (R Z5500 u60 60) u124 124),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6568,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3500,Z7498,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3793,(R (R (R Z7666 u40 40) u88 88) u104 104),(R u65 Z68 65)⟩,⟨(R u93 Z1070 93),Z5163,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1943,(R Z5685 u103 103),Z1943,Z1943⟩,⟨(R u49 Z2682 49),(R (R Z6848 u40 40) u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z308 8),(R Z4223 u103 103),(R (R Z7817 u40 40) u104 104),(R u8 Z308 8)⟩,⟨Z1329,(R Z5288 u103 103),Z1329,Z1329⟩,⟨Z2205,(R (R Z5857 u60 60) u124 124),Z2205,Z2205⟩,⟨(R Z2887 u104 104),Z7020,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z4460 u60 60) u124 124),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1480 29),Z5404,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u109 Z2326 109),(R Z6354 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3229,(R (R Z7240 u40 40) u104 104),Z3229,Z3229⟩⟩,⟨⟨Z922,(R Z4718 u127 127),Z922,Z922⟩,⟨Z1712,(R Z5550 u127 127),Z1712,Z1712⟩,⟨(R u113 Z2517 113),(R (R Z6616 u40 40) u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3566,Z7537,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3848,(R (R Z7705 u40 40) u104 104),(R u65 Z117 65)⟩,⟨Z1140,Z5193,Z1140,Z1140⟩,⟨(R Z1976 u104 104),(R Z5766 u103 103),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2763,(R Z6889 u88 88),Z2763,Z2763⟩⟩,⟨⟨(R u8 Z359 8),Z4258,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1357,(R (R Z5310 u60 60) u124 124),Z1357,Z1357⟩,⟨Z2233,Z5968,Z2233,Z2233⟩,⟨(R Z2969 u60 60),(R Z7095 u88 88),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R Z4591 u103 103),(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R u93 Z1497 93),Z5425,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2359 109),Z6412,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3318,(R Z7332 u88 88),Z3318,Z3318⟩⟩,⟨⟨Z969,Z5073,Z969,Z969⟩,⟨Z1770,Z5572,Z1770,Z1770⟩,⟨(R u113 Z2551 113),Z6717,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3637,(R (R (R Z7570 u40 40) u88 88) u104 104),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3708,Z7619,(R u65 Z21 65)⟩,⟨Z1001,Z5109,Z1001,Z1001⟩,⟨Z1833,Z5621,Z1833,Z1833⟩,⟨(R u113 Z2603 113),Z6793,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3886,(R (R Z7769 u40 40) u104 104),(R u1 Z206 1)⟩,⟨(R Z1196 u88 88),Z5223,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2156,(R (R Z5811 u60 60) u124 124),Z2156,Z2156⟩,⟨Z2787,(R Z6971 u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u76 Z486 76),Z4354,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1406,Z5345,Z1406,Z1406⟩,⟨Z2273,Z6026,Z2273,Z2273⟩,⟨Z3045,Z7138,Z3045,Z3045⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4647 u103 103) u127 127),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1564 29),(R Z5481 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2421 109),Z6532,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3454,(R (R Z7375 u40 40) u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3738,(R Z7653 u88 88),(R u1 Z39 1)⟩,⟨Z1030,(R (R Z5135 u60 60) u124 124),Z1030,Z1030⟩,⟨(R Z1867 u104 104),(R Z5652 u127 127),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2652 u60 60),(R Z6823 u88 88),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z283,(R (R Z4180 u60 60) u124 124),(R (R Z7801 u40 40) u104 104),Z283⟩,⟨(R u29 Z1255 29),Z5256,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2184,(R (R (R (R Z5836 u60 60) u103 103) u124 124) u127 127),Z2184,Z2184⟩,⟨Z2844,Z7002,Z2844,Z2844⟩⟩,⟨⟨(R Z533 u12 12),Z4406,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u76 Z1447 76),Z5375,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u109 Z2314 109),(R (R Z6204 u40 40) u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3181,Z7170,Z3181,Z3181⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4694,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u96 (R Z1655 u80 80) 96),(R (R (R Z5507 u60 60) u124 124) u127 127),(R u96 (R Z1655 u80 80) 96),(R u96 (R Z1655 u80 80) 96)⟩,⟨(R u49 Z2505 49),Z6576,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3527,(R Z7506 u88 88),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z88,Z3800,(R Z7671 u88 88),Z88⟩,⟨(R u93 Z1083 93),(R (R Z5171 u103 103) u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1948 u40 40),(R (R Z5695 u60 60) u124 124),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2719 113),(R (R Z6857 u40 40) u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z340,Z4234,Z7840,Z340⟩,⟨Z1335,Z5292,Z1335,Z1335⟩,⟨Z2212,(R (R Z5863 u60 60) u124 124),Z2212,Z2212⟩,⟨(R (R Z2892 u88 88) u104 104),Z7049,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z564,(R (R Z4503 u60 60) u124 124),Z564,Z564⟩,⟨(R u93 Z1485 93),Z5410,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2331 45),(R (R Z6370 u40 40) u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3237,(R (R Z7266 u40 40) u104 104),Z3237,Z3237⟩⟩,⟨⟨Z931,(R (R Z4724 u60 60) u124 124),Z931,Z931⟩,⟨Z1736,(R Z5559 u103 103),Z1736,Z1736⟩,⟨Z2522,(R (R Z6628 u40 40) u104 104),Z2522,Z2522⟩,⟨Z3582,(R (R Z7542 u40 40) u104 104),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3857,(R (R Z7709 u40 40) u104 104),(R u65 Z127 65)⟩,⟨(R Z1144 u88 88),Z5202,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1999 u40 40),(R (R Z5780 u60 60) u124 124),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2770,Z6899,Z2770,Z2770⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z4280,(R u16 (R u8 Z367 8) 16),(R u16 (R u8 Z367 8) 16)⟩,⟨Z1368,Z5317,Z1368,Z1368⟩,⟨Z2238,(R Z5982 u88 88),Z2238,Z2238⟩,⟨Z2979,Z7105,Z2979,Z2979⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4611 u60 60) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1506 29),Z5434,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2363 109),Z6426,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3331,(R Z7340 u88 88),Z3331,Z3331⟩⟩,⟨⟨Z984,Z5082,Z984,Z984⟩,⟨Z1799,Z5577,Z1799,Z1799⟩,⟨(R u113 Z2555 113),(R (R Z6723 u40 40) u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3644,(R Z7576 u88 88),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3716,(R Z7633 u88 88),(R u65 Z25 65)⟩,⟨Z1005,Z5113,Z1005,Z1005⟩,⟨Z1846,(R Z5627 u103 103),Z1846,Z1846⟩,⟨(R u113 Z2613 113),Z6800,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4130,(R (R Z7773 u40 40) u104 104),(R u65 Z227 65)⟩,⟨Z1200,Z5231,Z1200,Z1200⟩,⟨Z2160,(R (R (R Z5820 u60 60) u103 103) u124 124),Z2160,Z2160⟩,⟨Z2801,(R Z6977 u88 88),Z2801,Z2801⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z4360 u60 60) u124 124),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1410,Z5350,Z1410,Z1410⟩,⟨(R u76 Z2281 76),Z6106,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R Z3049 u124 124),(R (R Z7145 u40 40) u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z750,Z4660,Z750,Z750⟩,⟨(R u29 Z1568 29),Z5490,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2456 u40 40),(R (R Z6538 u40 40) u104 104),(R Z2456 u40 40),(R Z2456 u40 40)⟩,⟨Z3465,Z7384,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3758,(R Z7658 u88 88),(R u1 Z44 1)⟩,⟨(R Z1037 u88 88),Z5153,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u45 Z1873 45),Z5670,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2667,(R Z6827 u88 88),Z2667,Z2667⟩⟩,⟨⟨Z293,Z4190,(R (R Z7805 u40 40) u104 104),Z293⟩,⟨(R u93 Z1293 93),Z5279,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2188,(R (R Z5844 u60 60) u124 124),Z2188,Z2188⟩,⟨Z2858,(R (R Z7010 u40 40) u104 104),Z2858,Z2858⟩⟩,⟨⟨(R u76 Z539 76),Z4415,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u96 (R u76 Z1456 76) 96),Z5385,(R u96 (R u76 Z1456 76) 96),(R u96 (R u76 Z1456 76) 96)⟩,⟨(R u109 Z2318 109),Z6258,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3199,Z7224,Z3199,Z3199⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4700 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5522,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2509 113),Z6594,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3533,(R (R Z7514 u40 40) u104 104),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3816,(R Z7683 u88 88),(R u1 Z99 1)⟩,⟨Z1108,(R Z5182 u127 127),Z1108,Z1108⟩,⟨Z1960,(R (R Z5702 u60 60) u124 124),Z1960,Z1960⟩,⟨Z2743,(R (R Z6861 u40 40) u104 104),Z2743,Z2743⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4243 u60 60) u124 124),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1347,(R (R Z5300 u60 60) u124 124),Z1347,Z1347⟩,⟨Z2219,(R (R (R Z5867 u60 60) u124 124) u127 127),Z2219,Z2219⟩,⟨(R u113 Z2928 113),(R (R Z7060 u40 40) u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u76 Z599 76),Z4556,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1489 93),(R Z5414 u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2335 45),Z6378,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3272,Z7311,Z3272,Z3272⟩⟩,⟨⟨Z936,(R Z4731 u127 127),Z936,Z936⟩,⟨Z1753,(R (R (R Z5563 u60 60) u103 103) u124 124),Z1753,Z1753⟩,⟨(R u49 Z2526 49),Z6652,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3593,Z7546,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z139,Z3873,Z7734,Z139⟩,⟨Z1154,Z5206,Z1154,Z1154⟩,⟨(R u45 Z2084 45),(R (R Z5786 u60 60) u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2774,(R (R Z6924 u40 40) u104 104),Z2774,Z2774⟩⟩,⟨⟨(R u1 Z408 1),Z4298,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1376,Z5321,Z1376,Z1376⟩,⟨Z2242,Z5992,Z2242,Z2242⟩,⟨Z2992,(R Z7115 u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4619 u127 127),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1510 29),Z5441,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2383 45),Z6442,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3341,(R (R Z7345 u40 40) u104 104),Z3341,Z3341⟩⟩,⟨⟨Z989,(R Z5087 u127 127),Z989,Z989⟩,⟨(R Z1813 u103 103),(R (R Z5581 u60 60) u124 124),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2575,Z6734,Z2575,Z2575⟩,⟨Z3652,Z7588,Z3652,Z3652⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3677,(R (R Z7605 u40 40) u104 104),(R u1 Z5 1)⟩,⟨Z994,Z5096,Z994,Z994⟩,⟨Z1820,Z5588,Z1820,Z1820⟩,⟨(R u49 Z2586 49),Z6745,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u76 Z175 76),Z3878,(R (R Z7743 u40 40) u104 104),(R u76 Z175 76)⟩,⟨Z1171,(R Z5214 u103 103),Z1171,Z1171⟩,⟨(R u109 Z2122 109),(R (R Z5799 u60 60) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2780,(R (R Z6951 u40 40) u104 104),Z2780,Z2780⟩⟩,⟨⟨Z455,Z4322,Z455,Z455⟩,⟨Z1383,Z5330,Z1383,Z1383⟩,⟨(R Z2264 u12 12),Z6004,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R Z2998 u124 124),Z7126,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u16 Z684 16),(R Z4635 u103 103),(R u16 Z684 16),(R u16 Z684 16)⟩,⟨(R u93 Z1531 93),Z5466,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2394 45),(R Z6472 u88 88),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3413,(R (R Z7362 u40 40) u104 104),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3726,(R Z7642 u88 88),(R u65 Z30 65)⟩,⟨Z1017,(R Z5119 u103 103),Z1017,Z1017⟩,⟨Z1854,(R (R Z5640 u60 60) u124 124),Z1854,Z1854⟩,⟨Z2626,Z6809,Z2626,Z2626⟩⟩,⟨⟨Z247,(R Z4159 u103 103),Z7784,Z247⟩,⟨Z1208,Z5241,Z1208,Z1208⟩,⟨Z2172,(R Z5828 u103 103),Z2172,Z2172⟩,⟨(R Z2835 u127 127),Z6989,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u76 Z501 76),Z4384,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R (R Z1437 u12 12) u60 60),Z5357,(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u45 Z2298 45),Z6148,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7150 u40 40) u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z776,Z4668,Z776,Z776⟩,⟨(R u93 Z1590 93),Z5495,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2484 u80 80),Z6546,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3493,Z7492,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3765,(R (R (R Z7663 u40 40) u88 88) u104 104),(R u65 Z65 65)⟩,⟨Z1042,Z5160,Z1042,Z1042⟩,⟨Z1930,Z5678,Z1930,Z1930⟩,⟨(R Z2678 u124 124),(R (R Z6840 u40 40) u104 104),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z298,Z4215,(R (R Z7810 u40 40) u104 104),Z298⟩,⟨Z1323,(R Z5284 u127 127),Z1323,Z1323⟩,⟨Z2198,(R (R (R Z5851 u60 60) u124 124) u127 127),Z2198,Z2198⟩,⟨Z2868,(R (R Z7015 u40 40) u104 104),Z2868,Z2868⟩⟩,⟨⟨(R u76 Z545 76),Z4451,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 Z1475 29),Z5399,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2323 109),Z6286,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3209,(R Z7235 u88 88),Z3209,Z3209⟩⟩,⟨⟨Z906,(R (R Z4711 u60 60) u124 124),Z906,Z906⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5544,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2514 113),(R (R Z6610 u40 40) u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3543,(R (R Z7531 u40 40) u104 104),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3830,Z7698,(R u1 Z104 1)⟩,⟨Z1119,(R (R Z5190 u60 60) u124 124),Z1119,Z1119⟩,⟨(R Z1972 u104 104),Z5756,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2756,Z6881,Z2756,Z2756⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),(R Z4251 u127 127),(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1354,(R (R Z5307 u60 60) u124 124),Z1354,Z1354⟩,⟨Z2225,(R (R (R Z5872 u60 60) u124 124) u127 127),Z2225,Z2225⟩,⟨Z2952,(R (R Z7087 u40 40) u104 104),Z2952,Z2952⟩⟩,⟨⟨(R u76 Z607 76),Z4584,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u93 Z1494 93),Z5421,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2356 109),Z6400,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u96 Z3310 96),Z7323,(R u96 Z3310 96),(R u96 Z3310 96)⟩⟩,⟨⟨Z960,(R (R Z5070 u60 60) u124 124),Z960,Z960⟩,⟨Z1762,(R (R Z5569 u60 60) u124 124),Z1762,Z1762⟩,⟨(R u49 Z2532 49),Z6708,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3620,Z7565,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3686,(R (R Z7609 u40 40) u104 104),(R u1 Z18 1)⟩,⟨Z998,(R Z5101 u127 127),Z998,Z998⟩,⟨Z1827,Z5612,Z1827,Z1827⟩,⟨(R u49 Z2590 49),Z6766,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u76 Z187 76),Z3883,(R (R Z7747 u40 40) u104 104),(R u76 Z187 76)⟩,⟨Z1190,(R (R Z5219 u60 60) u124 124),Z1190,Z1190⟩,⟨Z2150,(R (R Z5804 u60 60) u124 124),Z2150,Z2150⟩,⟨Z2784,Z6957,Z2784,Z2784⟩⟩,⟨⟨(R Z482 u12 12),(R Z4340 u103 103),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1395,(R (R Z5337 u60 60) u124 124),Z1395,Z1395⟩,⟨(R (R Z2268 u12 12) u60 60),Z6016,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨(R Z3021 u60 60),Z7131,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R Z718 u80 80),(R (R (R Z4640 u60 60) u103 103) u124 124),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1535 93),Z5475,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2398 45),(R (R Z6504 u40 40) u104 104),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3427,(R (R Z7370 u40 40) u104 104),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z35,Z3733,(R Z7646 u88 88),Z35⟩,⟨Z1024,(R Z5126 u127 127),Z1024,Z1024⟩,⟨Z1864,Z5648,Z1864,Z1864⟩,⟨(R Z2649 u60 60),(R Z6818 u88 88),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z267,Z4175,(R (R Z7798 u40 40) u104 104),Z267⟩,⟨(R u8 Z1217 8),Z5252,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2180,(R (R (R Z5832 u60 60) u103 103) u124 124),Z2180,Z2180⟩,⟨(R (R Z2839 u103 103) u127 127),Z6995,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z512,Z4396,Z512,Z512⟩,⟨(R u76 Z1442 76),Z5361,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 Z2306 45),Z6156,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3158,Z7159,Z3158,Z3158⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),(R (R Z4684 u60 60) u124 124),(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨(R u96 Z1645 96),Z5501,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u49 Z2490 49),(R (R Z6570 u40 40) u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3503,Z7500,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3794,(R Z7667 u88 88),(R u65 Z69 65)⟩,⟨(R u93 Z1076 93),(R Z5168 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1945 u40 40),(R (R Z5690 u60 60) u124 124),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u113 Z2708 113),Z6849,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u8 Z309 8),Z4227,Z7820,(R u8 Z309 8)⟩,⟨Z1330,(R (R (R Z5289 u60 60) u103 103) u124 124),Z1330,Z1330⟩,⟨Z2209,(R Z5859 u127 127),Z2209,Z2209⟩,⟨(R (R Z2889 u88 88) u104 104),Z7024,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z551,Z4475,Z551,Z551⟩,⟨(R u29 Z1481 29),(R (R Z5405 u60 60) u124 124),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u109 Z2328 109),(R Z6356 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3232,(R (R Z7257 u40 40) u104 104),Z3232,Z3232⟩⟩,⟨⟨Z927,(R Z4719 u127 127),Z927,Z927⟩,⟨Z1723,Z5552,Z1723,Z1723⟩,⟨(R u113 Z2518 113),(R (R Z6617 u40 40) u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3570,(R (R Z7539 u40 40) u104 104),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3850,(R (R Z7706 u40 40) u104 104),(R u65 Z118 65)⟩,⟨Z1141,Z5194,Z1141,Z1141⟩,⟨Z1989,(R (R Z5771 u60 60) u124 124),Z1989,Z1989⟩,⟨Z2764,Z6890,Z2764,Z2764⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z4266,(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1358,(R (R (R Z5311 u60 60) u124 124) u127 127),Z1358,Z1358⟩,⟨Z2235,Z5974,Z2235,Z2235⟩,⟨(R Z2970 u60 60),Z7096,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z4595,(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R u93 Z1498 93),Z5426,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2360 109),Z6414,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3324,(R Z7334 u88 88),Z3324,Z3324⟩⟩,⟨⟨Z972,Z5076,Z972,Z972⟩,⟨Z1788,Z5573,Z1788,Z1788⟩,⟨(R u113 Z2552 113),Z6718,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3639,(R Z7572 u88 88),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3710,Z7620,(R u65 Z22 65)⟩,⟨Z1002,Z5110,Z1002,Z1002⟩,⟨Z1834,(R (R Z5622 u60 60) u124 124),Z1834,Z1834⟩,⟨(R u113 Z2604 113),(R Z6794 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z207 1),Z4123,(R (R Z7770 u40 40) u104 104),(R u1 Z207 1)⟩,⟨(R Z1197 u88 88),(R Z5227 u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2157,(R (R Z5814 u60 60) u124 124),Z2157,Z2157⟩,⟨Z2795,(R Z6973 u88 88),Z2795,Z2795⟩⟩,⟨⟨(R u76 Z488 76),Z4356,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1407,Z5347,Z1407,Z1407⟩,⟨(R u76 Z2275 76),(R (R Z6070 u40 40) u104 104),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R (R Z3046 u124 124) u127 127),Z7139,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z722,(R (R Z4648 u103 103) u127 127),Z722,Z722⟩,⟨(R u29 Z1565 29),(R Z5483 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6534,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3458,(R (R Z7376 u40 40) u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3739,(R Z7654 u88 88),(R u1 Z41 1)⟩,⟨Z1031,Z5148,Z1031,Z1031⟩,⟨Z1868,Z5665,Z1868,Z1868⟩,⟨(R Z2653 u60 60),(R Z6824 u88 88),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z290,Z4182,(R (R Z7802 u40 40) u104 104),Z290⟩,⟨(R u93 Z1281 93),(R Z5269 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2185,(R (R Z5837 u103 103) u127 127),Z2185,Z2185⟩,⟨Z2845,Z7003,Z2845,Z2845⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z4410 u60 60) u124 124),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u96 Z1450 96),(R (R Z5379 u60 60) u124 124),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u109 Z2315 109),Z6230,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3182,Z7185,Z3182,Z3182⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4696,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u96 (R (R Z1656 u80 80) u88 88) 96),(R Z5508 u127 127),(R u96 (R (R Z1656 u80 80) u88 88) 96),(R u96 (R (R Z1656 u80 80) u88 88) 96)⟩,⟨(R u113 Z2506 113),Z6578,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3528,(R Z7508 u88 88),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3810,(R Z7672 u88 88),(R u1 Z90 1)⟩,⟨Z1091,(R (R Z5175 u60 60) u124 124),Z1091,Z1091⟩,⟨(R Z1950 u40 40),(R Z5697 u127 127),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2726 113),(R (R Z6858 u40 40) u104 104),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z343,Z4238,Z7841,Z343⟩,⟨Z1341,(R (R Z5295 u60 60) u124 124),Z1341,Z1341⟩,⟨Z2215,Z5864,Z2215,Z2215⟩,⟨(R u49 Z2895 49),Z7055,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4504 u60 60) u124 124),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1486 93),(R Z5411 u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2332 45),(R (R Z6371 u40 40) u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3264,(R (R Z7269 u40 40) u104 104),Z3264,Z3264⟩⟩,⟨⟨Z932,(R (R (R Z4726 u60 60) u124 124) u127 127),Z932,Z932⟩,⟨Z1737,(R Z5560 u103 103),Z1737,Z1737⟩,⟨(R u49 Z2523 49),Z6630,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3585,(R (R Z7543 u40 40) u104 104),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3861,(R (R Z7710 u40 40) u104 104),(R u65 Z128 65)⟩,⟨(R Z1145 u88 88),Z5203,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z2001 u40 40),Z5781,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2771,(R (R Z6909 u40 40) u104 104),Z2771,Z2771⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z4288,(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1369,Z5318,Z1369,Z1369⟩,⟨Z2239,(R Z5984 u88 88),Z2239,Z2239⟩,⟨Z2989,(R (R (R Z7110 u40 40) u88 88) u104 104),Z2989,Z2989⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4612 u60 60) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1507 29),Z5436,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2364 109),Z6428,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3333,(R Z7341 u88 88),Z3333,Z3333⟩⟩,⟨⟨Z985,Z5083,Z985,Z985⟩,⟨Z1800,(R (R Z5578 u60 60) u124 124),Z1800,Z1800⟩,⟨(R u113 Z2556 113),Z6724,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3647,(R Z7577 u88 88),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3718,(R (R (R Z7635 u40 40) u88 88) u104 104),(R u65 Z26 65)⟩,⟨Z1006,(R Z5114 u127 127),Z1006,Z1006⟩,⟨Z1847,(R Z5628 u103 103),Z1847,Z1847⟩,⟨(R u113 Z2614 113),Z6803,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4131,(R (R Z7774 u40 40) u104 104),(R u65 Z232 65)⟩,⟨Z1202,(R (R Z5232 u60 60) u124 124),Z1202,Z1202⟩,⟨Z2161,(R Z5821 u103 103),Z2161,Z2161⟩,⟨Z2807,(R Z6979 u88 88),Z2807,Z2807⟩⟩,⟨⟨(R u76 Z497 76),Z4363,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1411,Z5353,Z1411,Z1411⟩,⟨(R u76 Z2283 76),Z6118,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z7146 u40 40) u104 104),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4662 u60 60) u124 124),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1569 29),(R (R Z5491 u60 60) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2467,(R (R Z6539 u40 40) u104 104),Z2467,Z2467⟩,⟨Z3467,Z7386,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3759,(R Z7659 u88 88),(R u1 Z45 1)⟩,⟨(R Z1038 u88 88),(R (R Z5154 u60 60) u124 124),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u109 Z1905 109),(R Z5671 u127 127),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2670,(R Z6828 u88 88),Z2670,Z2670⟩⟩,⟨⟨(R Z294 u72 72),Z4196,(R (R Z7806 u40 40) u104 104),(R Z294 u72 72)⟩,⟨Z1304,Z5280,Z1304,Z1304⟩,⟨Z2189,Z5845,Z2189,Z2189⟩,⟨(R Z2864 u40 40),(R (R Z7011 u40 40) u104 104),(R Z2864 u40 40),(R Z2864 u40 40)⟩⟩,⟨⟨(R u76 Z541 76),Z4422,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1468 29),(R (R Z5387 u60 60) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2319 109),(R (R Z6264 u40 40) u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3205,(R Z7227 u88 88),Z3205,Z3205⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4703,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5524 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2510 113),Z6598,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3536,Z7516,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3823,(R Z7685 u88 88),(R u1 Z100 1)⟩,⟨Z1111,(R (R Z5184 u60 60) u124 124),Z1111,Z1111⟩,⟨Z1967,Z5703,Z1967,Z1967⟩,⟨Z2748,(R (R Z6862 u40 40) u104 104),Z2748,Z2748⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4244 u60 60) u124 124),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1348,Z5301,Z1348,Z1348⟩,⟨Z2220,(R Z5868 u127 127),Z2220,Z2220⟩,⟨(R u113 Z2933 113),Z7066,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u76 Z600 76),(R Z4560 u103 103),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u93 Z1490 93),(R (R Z5415 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2336 45),Z6380,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3278,(R (R Z7312 u40 40) u104 104),Z3278,Z3278⟩⟩,⟨⟨Z941,(R Z4732 u127 127),Z941,Z941⟩,⟨Z1756,(R Z5564 u103 103),Z1756,Z1756⟩,⟨(R u49 Z2528 49),Z6662,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3594,Z7550,Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z141,Z3874,Z7735,Z141⟩,⟨Z1155,(R Z5207 u127 127),Z1155,Z1155⟩,⟨(R u109 Z2110 109),(R (R (R Z5787 u60 60) u124 124) u127 127),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2775,Z6925,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4302 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1377,Z5322,Z1377,Z1377⟩,⟨Z2243,Z5994,Z2243,Z2243⟩,⟨(R Z2993 u124 124),(R Z7116 u88 88),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4620 u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u96 (R u93 Z1527 93) 96),(R Z5442 u127 127),(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u45 Z2384 45),(R Z6452 u88 88),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3351,Z7346,Z3351,Z3351⟩⟩,⟨⟨Z990,Z5088,Z990,Z990⟩,⟨(R Z1814 u103 103),Z5582,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2576 49),Z6735,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3671,(R (R Z7589 u40 40) u104 104),Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3680,(R (R Z7606 u40 40) u104 104),(R u1 Z6 1)⟩,⟨Z995,Z5097,Z995,Z995⟩,⟨Z1821,Z5593,Z1821,Z1821⟩,⟨(R u49 Z2587 49),Z6746,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u76 Z176 76),Z3880,(R (R Z7744 u40 40) u104 104),(R u76 Z176 76)⟩,⟨Z1172,Z5216,Z1172,Z1172⟩,⟨(R u109 Z2128 109),Z5800,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2781,Z6953,Z2781,Z2781⟩⟩,⟨⟨Z459,Z4330,Z459,Z459⟩,⟨Z1388,(R Z5332 u103 103),Z1388,Z1388⟩,⟨(R (R Z2265 u12 12) u60 60),Z6006,(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,⟨Z2999,Z7128,Z2999,Z2999⟩⟩,⟨⟨Z696,(R Z4636 u103 103),Z696,Z696⟩,⟨(R u93 Z1532 93),(R (R Z5470 u60 60) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2395 45),(R Z6484 u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3417,Z7363,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3729,(R Z7643 u88 88),(R u65 Z31 65)⟩,⟨Z1018,Z5122,Z1018,Z1018⟩,⟨Z1858,(R Z5642 u127 127),Z1858,Z1858⟩,⟨Z2628,(R (R Z6810 u40 40) u104 104),Z2628,Z2628⟩⟩,⟨⟨(R u8 Z261 8),Z4164,Z7785,(R u8 Z261 8)⟩,⟨(R u8 Z1211 8),Z5242,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2176,(R (R (R Z5829 u60 60) u103 103) u124 124),Z2176,Z2176⟩,⟨(R Z2836 u103 103),Z6992,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z502,Z4387,Z502,Z502⟩,⟨(R (R (R Z1438 u12 12) u32 32) u60 60),Z5358,(R (R (R Z1438 u12 12) u32 32) u60 60),(R (R (R Z1438 u12 12) u32 32) u60 60)⟩,⟨(R u45 Z2299 45),Z6153,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7151 u40 40) u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),(R Z4671 u127 127),(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨(R u93 Z1591 93),(R (R Z5496 u60 60) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6548,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3495,(R (R Z7493 u40 40) u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3767,(R (R (R Z7664 u40 40) u88 88) u104 104),(R u65 Z66 65)⟩,⟨(R u29 Z1044 29),Z5161,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1934,(R Z5681 u103 103),Z1934,Z1934⟩,⟨(R Z2679 u124 124),Z6841,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R Z299 u72 72),Z4219,(R (R Z7813 u40 40) u104 104),(R Z299 u72 72)⟩,⟨Z1327,(R Z5286 u103 103),Z1327,Z1327⟩,⟨Z2199,(R Z5852 u127 127),Z2199,Z2199⟩,⟨Z2871,Z7016,Z2871,Z2871⟩⟩,⟨⟨(R u76 Z546 76),(R (R Z4458 u60 60) u124 124),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1477 29),(R (R Z5400 u60 60) u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2324 109),Z6350,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3216,(R Z7236 u88 88),Z3216,Z3216⟩⟩,⟨⟨Z907,(R (R Z4712 u60 60) u124 124),Z907,Z907⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5546,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2515 113),(R (R Z6612 u40 40) u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3545,Z7532,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3843,Z7699,(R u65 Z115 65)⟩,⟨Z1121,(R (R (R Z5191 u60 60) u124 124) u127 127),Z1121,Z1121⟩,⟨(R Z1973 u104 104),(R (R Z5758 u60 60) u124 124),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2757,Z6887,Z2757,Z2757⟩⟩,⟨⟨(R u8 Z356 8),Z4253,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1355,Z5308,Z1355,Z1355⟩,⟨Z2230,(R (R Z5922 u40 40) u104 104),Z2230,Z2230⟩,⟨Z2953,Z7091,Z2953,Z2953⟩⟩,⟨⟨(R u76 Z611 76),(R Z4587 u127 127),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u93 Z1495 93),(R Z5423 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2357 109),(R Z6402 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R Z3311 u124 124) u127 127),(R (R Z7324 u40 40) u104 104),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨Z962,Z5071,Z962,Z962⟩,⟨Z1763,Z5570,Z1763,Z1763⟩,⟨(R u113 Z2549 113),Z6713,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3632,(R Z7567 u88 88),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3688,(R (R Z7610 u40 40) u104 104),(R u65 Z19 65)⟩,⟨Z999,Z5103,Z999,Z999⟩,⟨Z1828,Z5613,Z1828,Z1828⟩,⟨(R u49 Z2591 49),(R Z6767 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z190 u72 72),Z3884,Z7748,(R Z190 u72 72)⟩,⟨Z1193,Z5220,Z1193,Z1193⟩,⟨Z2151,(R (R Z5808 u60 60) u124 124),Z2151,Z2151⟩,⟨Z2785,(R Z6959 u88 88),Z2785,Z2785⟩⟩,⟨⟨(R Z483 u12 12),Z4343,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1396,(R Z5339 u127 127),Z1396,Z1396⟩,⟨Z2269,Z6020,Z2269,Z2269⟩,⟨(R Z3023 u60 60),Z7134,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z719 u80 80),(R Z4643 u103 103),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1536 93),Z5476,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2409 109),Z6508,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3430,(R (R Z7371 u40 40) u104 104),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3735,(R Z7651 u88 88),(R u1 Z37 1)⟩,⟨Z1025,Z5128,Z1025,Z1025⟩,⟨(R Z1865 u104 104),(R (R Z5650 u60 60) u124 124),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R Z2650 u60 60),(R (R (R Z6821 u40 40) u88 88) u104 104),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z281,(R (R Z4178 u60 60) u124 124),(R (R Z7799 u40 40) u104 104),Z281⟩,⟨(R u8 Z1220 8),Z5253,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2182,(R Z5833 u103 103),Z2182,Z2182⟩,⟨Z2840,Z6998,Z2840,Z2840⟩⟩,⟨⟨Z525,Z4399,Z525,Z525⟩,⟨(R u96 Z1444 96),(R Z5362 u127 127),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u45 Z2312 45),Z6162,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3169,Z7160,Z3169,Z3169⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4687,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 (R (R Z1653 u80 80) u88 88) 96),(R (R Z5503 u60 60) u124 124),(R u96 (R (R Z1653 u80 80) u88 88) 96),(R u96 (R (R Z1653 u80 80) u88 88) 96)⟩,⟨(R u49 Z2492 49),(R (R Z6572 u40 40) u104 104),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3505,(R Z7501 u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3797,(R Z7669 u88 88),(R u65 Z70 65)⟩,⟨(R u93 Z1077 93),(R (R (R Z5169 u60 60) u103 103) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1946 u40 40),Z5691,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u113 Z2713 113),Z6854,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u8 Z310 8),Z4228,Z7821,(R u8 Z310 8)⟩,⟨Z1332,(R Z5290 u103 103),Z1332,Z1332⟩,⟨Z2210,(R (R Z5860 u60 60) u124 124),Z2210,Z2210⟩,⟨(R (R Z2890 u88 88) u104 104),Z7028,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z555,Z4479,Z555,Z555⟩,⟨(R u29 Z1483 29),Z5408,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2329,Z6364,Z2329,Z2329⟩,⟨Z3234,Z7259,Z3234,Z3234⟩⟩,⟨⟨Z928,(R (R Z4722 u60 60) u124 124),Z928,Z928⟩,⟨Z1733,(R (R Z5556 u60 60) u124 124),Z1733,Z1733⟩,⟨(R u113 Z2519 113),(R (R Z6620 u40 40) u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3575,(R (R Z7540 u40 40) u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3854,(R (R Z7707 u40 40) u104 104),(R u65 Z125 65)⟩,⟨(R Z1142 u88 88),Z5196,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1996,(R (R Z5776 u60 60) u124 124),Z1996,Z1996⟩,⟨Z2768,(R (R Z6893 u40 40) u104 104),Z2768,Z2768⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z4273,(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1359,(R Z5312 u127 127),Z1359,Z1359⟩,⟨Z2236,Z5978,Z2236,Z2236⟩,⟨(R Z2972 u60 60),(R (R Z7099 u40 40) u104 104),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4603,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R u93 Z1499 93),Z5427,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2361 109),(R (R Z6418 u40 40) u104 104),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3325,(R (R (R Z7335 u40 40) u88 88) u104 104),Z3325,Z3325⟩⟩,⟨⟨Z979,Z5079,Z979,Z979⟩,⟨Z1789,(R (R Z5574 u60 60) u124 124),Z1789,Z1789⟩,⟨(R u113 Z2553 113),(R Z6719 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3641,(R Z7574 u88 88),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3712,Z7622,(R u65 Z23 65)⟩,⟨Z1003,Z5111,Z1003,Z1003⟩,⟨Z1838,Z5623,Z1838,Z1838⟩,⟨(R u113 Z2605 113),Z6795,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4124,(R (R Z7771 u40 40) u104 104),(R u65 Z221 65)⟩,⟨(R Z1198 u88 88),Z5229,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2158,(R (R (R Z5815 u60 60) u124 124) u127 127),Z2158,Z2158⟩,⟨Z2796,(R (R (R Z6974 u40 40) u88 88) u104 104),Z2796,Z2796⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4358 u60 60) u124 124),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1408,Z5348,Z1408,Z1408⟩,⟨(R u76 Z2277 76),(R (R Z6072 u40 40) u104 104),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R (R Z3047 u124 124) u127 127),Z7142,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z724,Z4655,Z724,Z724⟩,⟨(R u29 Z1566 29),(R (R (R Z5485 u60 60) u103 103) u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2435,Z6536,Z2435,Z2435⟩,⟨Z3462,Z7377,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3741,(R Z7656 u88 88),(R u1 Z42 1)⟩,⟨Z1035,(R Z5149 u103 103),Z1035,Z1035⟩,⟨(R Z1869 u104 104),Z5666,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R Z2654 u60 60),(R Z6825 u88 88),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z291,Z4183,(R (R Z7803 u40 40) u104 104),Z291⟩,⟨(R u93 Z1286 93),(R (R Z5274 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2186,(R (R Z5840 u60 60) u124 124),Z2186,Z2186⟩,⟨Z2847,Z7007,Z2847,Z2847⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4411 u60 60) u124 124),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u96 (R u76 Z1451 76) 96),Z5380,(R u96 (R u76 Z1451 76) 96),(R u96 (R u76 Z1451 76) 96)⟩,⟨(R u109 Z2316 109),Z6232,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3183,(R (R Z7207 u40 40) u104 104),Z3183,Z3183⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4698 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u96 (R (R Z1657 u80 80) u88 88) 96),Z5516,(R u96 (R (R Z1657 u80 80) u88 88) 96),(R u96 (R (R Z1657 u80 80) u88 88) 96)⟩,⟨(R u113 Z2507 113),Z6580,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3530,(R Z7509 u88 88),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3811,(R Z7677 u88 88),(R u1 Z91 1)⟩,⟨Z1095,Z5179,Z1095,Z1095⟩,⟨Z1956,(R (R Z5699 u60 60) u124 124),Z1956,Z1956⟩,⟨Z2734,(R (R Z6859 u40 40) u104 104),Z2734,Z2734⟩⟩,⟨⟨(R Z347 u72 72),Z4239,Z7847,(R Z347 u72 72)⟩,⟨Z1343,Z5296,Z1343,Z1343⟩,⟨Z2217,(R Z5865 u127 127),Z2217,Z2217⟩,⟨(R u113 Z2921 113),(R Z7056 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4511 u127 127),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1487 93),(R (R Z5412 u60 60) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2333 45),(R (R Z6372 u40 40) u104 104),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3266,(R (R Z7270 u40 40) u104 104),Z3266,Z3266⟩⟩,⟨⟨Z933,(R (R (R Z4727 u60 60) u124 124) u127 127),Z933,Z933⟩,⟨Z1749,(R Z5561 u103 103),Z1749,Z1749⟩,⟨(R u49 Z2524 49),Z6648,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3589,(R (R Z7544 u40 40) u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3866,Z7716,(R u65 Z129 65)⟩,⟨(R Z1147 u88 88),Z5204,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2002 u40 40),(R (R Z5783 u60 60) u124 124),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2772,Z6914,Z2772,Z2772⟩⟩,⟨⟨(R (R u8 Z376 8) u40 40),Z4294,(R (R u8 Z376 8) u40 40),(R (R u8 Z376 8) u40 40)⟩,⟨Z1370,(R Z5319 u103 103),Z1370,Z1370⟩,⟨Z2240,Z5988,Z2240,Z2240⟩,⟨Z2990,(R Z7111 u88 88),Z2990,Z2990⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4615,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1508 29),Z5439,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2365 109),Z6432,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3335,(R Z7342 u88 88),Z3335,Z3335⟩⟩,⟨⟨Z986,(R (R Z5085 u60 60) u124 124),Z986,Z986⟩,⟨Z1811,Z5579,Z1811,Z1811⟩,⟨(R u113 Z2557 113),Z6725,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3649,(R (R Z7580 u40 40) u104 104),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3719,(R Z7637 u88 88),(R u65 Z27 65)⟩,⟨Z1007,Z5115,Z1007,Z1007⟩,⟨Z1848,(R (R (R Z5629 u60 60) u103 103) u124 124),Z1848,Z1848⟩,⟨(R u113 Z2615 113),Z6805,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4134,(R (R Z7775 u40 40) u104 104),(R u65 Z233 65)⟩,⟨(R u8 Z1204 8),Z5233,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2162,(R Z5824 u103 103),Z2162,Z2162⟩,⟨Z2817,(R Z6980 u88 88),Z2817,Z2817⟩⟩,⟨⟨(R u76 Z498 76),Z4364,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1412,Z5354,Z1412,Z1412⟩,⟨(R u76 Z2286 76),Z6134,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R Z3051 u127 127),(R (R Z7147 u40 40) u104 104),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4663 u60 60) u124 124),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u96 (R u93 Z1580 93) 96),Z5492,(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨Z2473,(R (R Z6540 u40 40) u104 104),Z2473,Z2473⟩,⟨Z3488,Z7395,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3761,(R (R (R Z7660 u40 40) u88 88) u104 104),(R u65 Z62 65)⟩,⟨Z1039,Z5155,Z1039,Z1039⟩,⟨(R u109 Z1906 109),Z5673,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2673,(R (R Z6831 u40 40) u104 104),Z2673,Z2673⟩⟩,⟨⟨(R Z295 u72 72),Z4198,(R (R Z7807 u40 40) u104 104),(R Z295 u72 72)⟩,⟨Z1307,Z5281,Z1307,Z1307⟩,⟨Z2193,(R (R Z5847 u60 60) u124 124),Z2193,Z2193⟩,⟨(R Z2865 u40 40),(R (R Z7012 u40 40) u104 104),(R Z2865 u40 40),(R Z2865 u40 40)⟩⟩,⟨⟨(R u76 Z542 76),Z4435,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1470 29),Z5388,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2320 109),Z6266,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3206,(R Z7229 u88 88),Z3206,Z3206⟩⟩,⟨⟨Z883,(R Z4706 u127 127),Z883,Z883⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5526,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2511 113),(R (R Z6604 u40 40) u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3538,Z7522,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3826,Z7688,(R u1 Z101 1)⟩,⟨Z1114,(R (R Z5187 u60 60) u124 124),Z1114,Z1114⟩,⟨Z1968,(R (R Z5705 u60 60) u124 124),Z1968,Z1968⟩,⟨Z2749,Z6863,Z2749,Z2749⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4247,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1350,(R (R Z5304 u60 60) u124 124),Z1350,Z1350⟩,⟨Z2221,(R (R Z5869 u60 60) u124 124),Z2221,Z2221⟩,⟨(R u113 Z2934 113),Z7067,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z601 76),Z4576,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u93 Z1491 93),(R (R (R Z5416 u60 60) u124 124) u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2337 45),Z6388,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3304,Z7313,Z3304,Z3304⟩⟩,⟨⟨Z957,Z5064,Z957,Z957⟩,⟨Z1759,(R (R Z5565 u103 103) u127 127),Z1759,Z1759⟩,⟨(R u49 Z2529 49),Z6676,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3595,Z7554,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3875,Z7738,(R u8 Z154 8)⟩,⟨Z1158,Z5208,Z1158,Z1158⟩,⟨(R u109 Z2115 109),(R Z5788 u127 127),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2776,Z6930,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4304 u60 60) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1380,Z5323,Z1380,Z1380⟩,⟨Z2244,Z5996,Z2244,Z2244⟩,⟨(R Z2994 u124 124),(R Z7117 u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z671,(R Z4623 u103 103),Z671,Z671⟩,⟨(R u96 (R u93 Z1528 93) 96),(R (R Z5451 u60 60) u124 124),(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨(R u45 Z2385 45),(R (R (R Z6462 u40 40) u88 88) u104 104),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3352,Z7351,Z3352,Z3352⟩⟩,⟨⟨Z991,Z5089,Z991,Z991⟩,⟨Z1815,(R (R Z5584 u60 60) u124 124),Z1815,Z1815⟩,⟨(R u49 Z2577 49),(R Z6736 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3672,(R (R Z7597 u40 40) u104 104),Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3682,(R (R Z7607 u40 40) u104 104),(R u1 Z9 1)⟩,⟨Z996,Z5098,Z996,Z996⟩,⟨Z1822,(R (R Z5595 u60 60) u124 124),Z1822,Z1822⟩,⟨(R u49 Z2588 49),Z6747,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u76 Z181 76),Z3881,(R (R Z7745 u40 40) u104 104),(R u76 Z181 76)⟩,⟨Z1173,Z5217,Z1173,Z1173⟩,⟨Z2133,(R Z5801 u127 127),Z2133,Z2133⟩,⟨Z2782,Z6954,Z2782,Z2782⟩⟩,⟨⟨Z478,Z4332,Z478,Z478⟩,⟨Z1391,Z5334,Z1391,Z1391⟩,⟨(R (R Z2266 u12 12) u60 60),Z6008,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z3011,(R (R Z7129 u40 40) u104 104),Z3011,Z3011⟩⟩,⟨⟨Z714,(R (R (R Z4638 u60 60) u103 103) u124 124),Z714,Z714⟩,⟨(R u93 Z1533 93),(R Z5472 u127 127),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2396 45),Z6496,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3420,Z7364,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3730,(R (R (R Z7644 u40 40) u88 88) u104 104),(R u65 Z32 65)⟩,⟨Z1019,Z5123,Z1019,Z1019⟩,⟨Z1859,(R (R Z5644 u60 60) u124 124),Z1859,Z1859⟩,⟨Z2644,Z6812,Z2644,Z2644⟩⟩,⟨⟨(R u8 Z262 8),Z4167,Z7794,(R u8 Z262 8)⟩,⟨(R u8 Z1213 8),(R (R Z5244 u60 60) u124 124),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2177,(R Z5830 u103 103),Z2177,Z2177⟩,⟨(R (R Z2837 u103 103) u127 127),(R (R Z6993 u40 40) u104 104),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z504,(R Z4392 u103 103),Z504,Z504⟩,⟨(R (R (R Z1439 u12 12) u32 32) u60 60),Z5359,(R (R (R Z1439 u12 12) u32 32) u60 60),(R (R (R Z1439 u12 12) u32 32) u60 60)⟩,⟨(R u45 Z2302 45),Z6154,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7152,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u16 Z781 16),(R (R Z4682 u60 60) u124 124),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1593 93),Z5499,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6566,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3498,Z7495,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3774,(R (R (R Z7665 u40 40) u88 88) u104 104),(R u65 Z67 65)⟩,⟨(R u29 Z1056 29),(R (R Z5162 u60 60) u124 124),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1941,(R (R (R Z5684 u60 60) u103 103) u124 124),Z1941,Z1941⟩,⟨(R Z2680 u124 124),Z6842,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z300,Z4220,(R (R Z7815 u40 40) u104 104),Z300⟩,⟨Z1328,(R Z5287 u103 103),Z1328,Z1328⟩,⟨Z2203,(R (R Z5854 u60 60) u124 124),Z2203,Z2203⟩,⟨Z2877,Z7019,Z2877,Z2877⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z4459 u60 60) u124 124),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1478 29),Z5401,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 Z2325 109),Z6352,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3228,(R Z7237 u88 88),Z3228,Z3228⟩⟩,⟨⟨Z920,Z4716,Z920,Z920⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5548 u60 60) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2516 113),(R (R Z6614 u40 40) u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3564,Z7533,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3847,Z7703,(R u65 Z116 65)⟩,⟨Z1131,(R Z5192 u127 127),Z1131,Z1131⟩,⟨(R Z1974 u104 104),(R (R (R Z5765 u60 60) u103 103) u124 124),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2762,Z6888,Z2762,Z2762⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z4254,(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1356,(R Z5309 u127 127),Z1356,Z1356⟩,⟨Z2231,Z5960,Z2231,Z2231⟩,⟨Z2965,Z7094,Z2965,Z2965⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R Z4588 u127 127),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u93 Z1496 93),Z5424,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2358 109),(R Z6404 u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3317,Z7330,Z3317,Z3317⟩⟩,⟨⟨Z967,(R Z5072 u127 127),Z967,Z967⟩,⟨Z1765,(R Z5571 u127 127),Z1765,Z1765⟩,⟨(R u113 Z2550 113),Z6715,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3633,(R Z7568 u88 88),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3707,(R (R Z7611 u40 40) u104 104),(R u65 Z20 65)⟩,⟨Z1000,(R Z5107 u103 103),Z1000,Z1000⟩,⟨Z1832,(R (R Z5614 u60 60) u124 124),Z1832,Z1832⟩,⟨(R u113 Z2602 113),Z6770,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z194,Z3885,Z7756,Z194⟩,⟨(R Z1195 u88 88),(R Z5221 u127 127),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2152,Z5809,Z2152,Z2152⟩,⟨Z2786,(R (R Z6963 u40 40) u104 104),Z2786,Z2786⟩⟩,⟨⟨(R Z485 u12 12),Z4351,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1401,Z5343,Z1401,Z1401⟩,⟨(R u76 Z2272 76),Z6024,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3041,(R (R Z7137 u40 40) u104 104),Z3041,Z3041⟩⟩,⟨⟨(R Z720 u80 80),(R Z4644 u103 103),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1553,(R (R Z5478 u60 60) u124 124),Z1553,Z1553⟩,⟨(R u109 Z2412 109),Z6512,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3451,(R (R Z7374 u40 40) u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3737,(R (R (R Z7652 u40 40) u88 88) u104 104),(R u1 Z38 1)⟩,⟨Z1029,Z5133,Z1029,Z1029⟩,⟨(R Z1866 u104 104),(R (R (R Z5651 u60 60) u124 124) u127 127),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2651,(R Z6822 u88 88),Z2651,Z2651⟩⟩,⟨⟨Z282,(R (R Z4179 u60 60) u124 124),(R (R Z7800 u40 40) u104 104),Z282⟩,⟨(R Z1223 u32 32),(R (R Z5255 u60 60) u124 124),(R Z1223 u32 32),(R Z1223 u32 32)⟩,⟨Z2183,(R (R (R Z5835 u60 60) u103 103) u124 124),Z2183,Z2183⟩,⟨Z2841,(R (R Z7001 u40 40) u104 104),Z2841,Z2841⟩⟩,⟨⟨Z531,Z4402,Z531,Z531⟩,⟨(R u96 (R u76 Z1445 76) 96),Z5373,(R u96 (R u76 Z1445 76) 96),(R u96 (R u76 Z1445 76) 96)⟩,⟨(R u109 Z2313 109),Z6167,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3176,Z7164,Z3176,Z3176⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4691 u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 (R Z1654 u88 88) 96),(R (R Z5506 u60 60) u124 124),(R u96 (R Z1654 u88 88) 96),(R u96 (R Z1654 u88 88) 96)⟩,⟨(R u49 Z2496 49),Z6574,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3506,(R (R (R Z7504 u40 40) u88 88) u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3799,(R Z7670 u88 88),(R u65 Z71 65)⟩,⟨(R u93 Z1082 93),(R Z5170 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1947 u40 40),Z5694,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u113 Z2714 113),(R (R Z6856 u40 40) u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z320,Z4231,Z7830,Z320⟩,⟨Z1333,(R (R Z5291 u103 103) u127 127),Z1333,Z1333⟩,⟨Z2211,(R (R (R Z5861 u60 60) u124 124) u127 127),Z2211,Z2211⟩,⟨(R (R Z2891 u88 88) u104 104),Z7034,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z557,(R (R Z4502 u60 60) u124 124),Z557,Z557⟩,⟨(R u93 Z1484 93),(R (R Z5409 u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2330 45),(R (R Z6369 u40 40) u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3235,(R (R Z7265 u40 40) u104 104),Z3235,Z3235⟩⟩,⟨⟨Z930,(R (R Z4723 u60 60) u124 124),Z930,Z930⟩,⟨Z1735,Z5557,Z1735,Z1735⟩,⟨(R u113 Z2521 113),(R (R Z6624 u40 40) u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3581,(R (R Z7541 u40 40) u104 104),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3856,(R (R Z7708 u40 40) u104 104),(R u65 Z126 65)⟩,⟨(R Z1143 u88 88),(R Z5200 u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1998 u40 40),Z5779,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2769,Z6895,Z2769,Z2769⟩⟩,⟨⟨(R u8 Z365 8),Z4277,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1360,Z5314,Z1360,Z1360⟩,⟨Z2237,Z5980,Z2237,Z2237⟩,⟨Z2978,Z7101,Z2978,Z2978⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z4608,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R u29 Z1505 29),(R (R Z5428 u60 60) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2362 109),(R (R Z6420 u40 40) u104 104),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3326,(R Z7336 u88 88),Z3326,Z3326⟩⟩,⟨⟨Z983,Z5081,Z983,Z983⟩,⟨Z1791,(R Z5576 u127 127),Z1791,Z1791⟩,⟨(R u113 Z2554 113),Z6722,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3642,(R Z7575 u88 88),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3715,Z7630,(R u65 Z24 65)⟩,⟨Z1004,(R (R Z5112 u60 60) u124 124),Z1004,Z1004⟩,⟨(R Z1840 u40 40),(R Z5624 u127 127),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u113 Z2612 113),(R (R Z6798 u40 40) u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4126,(R (R Z7772 u40 40) u104 104),(R u65 Z226 65)⟩,⟨(R Z1199 u88 88),Z5230,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2159,(R Z5816 u127 127),Z2159,Z2159⟩,⟨Z2797,(R Z6976 u88 88),Z2797,Z2797⟩⟩,⟨⟨Z495,(R (R Z4359 u60 60) u124 124),Z495,Z495⟩,⟨Z1409,(R (R Z5349 u60 60) u124 124),Z1409,Z1409⟩,⟨Z2279,Z6088,Z2279,Z2279⟩,⟨(R (R Z3048 u124 124) u127 127),Z7143,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u16 Z729 16),Z4656,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1567 29),(R Z5486 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u16 Z2454 16),(R (R Z6537 u40 40) u104 104),(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3464,Z7380,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3756,(R Z7657 u88 88),(R u1 Z43 1)⟩,⟨(R Z1036 u88 88),Z5151,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1870 u104 104),(R (R Z5669 u60 60) u124 124),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2660,(R Z6826 u88 88),Z2660,Z2660⟩⟩,⟨⟨Z292,(R Z4187 u127 127),(R (R Z7804 u40 40) u104 104),Z292⟩,⟨(R u93 Z1292 93),Z5275,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2187,(R Z5842 u127 127),Z2187,Z2187⟩,⟨Z2853,(R (R Z7009 u40 40) u104 104),Z2853,Z2853⟩⟩,⟨⟨(R Z537 u12 12),(R (R Z4412 u60 60) u124 124),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u76 Z1453 76),Z5383,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u109 Z2317 109),Z6242,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3195,Z7218,Z3195,Z3195⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4699 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u96 (R (R Z1658 u80 80) u88 88) 96),(R (R Z5518 u60 60) u124 124),(R u96 (R (R Z1658 u80 80) u88 88) 96),(R u96 (R (R Z1658 u80 80) u88 88) 96)⟩,⟨(R u113 Z2508 113),Z6586,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3531,(R Z7511 u88 88),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3813,(R Z7679 u88 88),(R u1 Z92 1)⟩,⟨Z1107,(R (R Z5180 u60 60) u124 124),Z1107,Z1107⟩,⟨Z1957,Z5700,Z1957,Z1957⟩,⟨Z2742,(R (R Z6860 u40 40) u104 104),Z2742,Z2742⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4242 u60 60) u124 124),Z7849,(R (R Z348 u72 72) u103 103)⟩,⟨Z1344,Z5299,Z1344,Z1344⟩,⟨Z2218,(R (R Z5866 u60 60) u124 124),Z2218,Z2218⟩,⟨(R u113 Z2927 113),Z7057,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u76 Z595 76),Z4555,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u93 Z1488 93),Z5413,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2334 45),Z6376,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3267,Z7280,Z3267,Z3267⟩⟩,⟨⟨Z934,(R (R (R Z4728 u60 60) u124 124) u127 127),Z934,Z934⟩,⟨Z1751,(R Z5562 u103 103),Z1751,Z1751⟩,⟨(R u49 Z2525 49),Z6650,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3591,(R (R Z7545 u40 40) u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3868,(R (R Z7733 u40 40) u104 104),(R u65 Z130 65)⟩,⟨Z1148,(R (R Z5205 u60 60) u124 124),Z1148,Z1148⟩,⟨Z2003,(R Z5785 u127 127),Z2003,Z2003⟩,⟨Z2773,Z6923,Z2773,Z2773⟩⟩,⟨⟨Z406,Z4297,Z406,Z406⟩,⟨Z1374,Z5320,Z1374,Z1374⟩,⟨Z2241,Z5990,Z2241,Z2241⟩,⟨Z2991,(R Z7114 u88 88),Z2991,Z2991⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4616,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1509 29),(R (R Z5440 u60 60) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2382,Z6434,Z2382,Z2382⟩,⟨Z3339,Z7344,Z3339,Z3339⟩⟩,⟨⟨Z988,Z5086,Z988,Z988⟩,⟨(R Z1812 u103 103),(R Z5580 u127 127),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2558 113),Z6729,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3651,Z7582,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3721,(R Z7640 u88 88),(R u65 Z28 65)⟩,⟨Z1008,Z5117,Z1008,Z1008⟩,⟨Z1852,(R (R Z5631 u103 103) u127 127),Z1852,Z1852⟩,⟨(R u113 Z2616 113),(R Z6806 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4151,Z7776,(R u65 Z239 65)⟩,⟨Z1205,(R Z5234 u127 127),Z1205,Z1205⟩,⟨Z2170,(R (R (R Z5825 u60 60) u103 103) u124 124),Z2170,Z2170⟩,⟨Z2820,(R (R Z6984 u40 40) u104 104),Z2820,Z2820⟩⟩,⟨⟨(R u76 Z499 76),(R Z4368 u127 127),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1413,(R Z5355 u103 103),Z1413,Z1413⟩,⟨(R Z2289 u124 124),(R (R Z6140 u40 40) u104 104),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3105,(R (R Z7148 u40 40) u104 104),Z3105,Z3105⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4664 u60 60) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u96 (R u93 Z1581 93) 96),(R Z5493 u127 127),(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R Z2482 u104 104),Z6542,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3489,(R Z7489 u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3762,(R (R (R Z7661 u40 40) u88 88) u104 104),(R u65 Z63 65)⟩,⟨(R Z1040 u88 88),Z5158,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1920 u103 103),Z5675,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2675 u124 124),Z6833,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z296 u72 72),Z4203,(R (R Z7808 u40 40) u104 104),(R Z296 u72 72)⟩,⟨Z1321,(R (R Z5282 u60 60) u124 124),Z1321,Z1321⟩,⟨Z2196,Z5848,Z2196,Z2196⟩,⟨(R Z2866 u40 40),(R (R Z7013 u40 40) u104 104),(R Z2866 u40 40),(R Z2866 u40 40)⟩⟩,⟨⟨(R u76 Z543 76),(R Z4439 u103 103),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1471 29),(R Z5392 u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2321 109),Z6272,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3207,(R (R (R Z7230 u40 40) u88 88) u104 104),Z3207,Z3207⟩⟩,⟨⟨Z894,(R (R Z4709 u60 60) u124 124),Z894,Z894⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5527,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2512 113),(R (R Z6606 u40 40) u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3540,(R (R Z7523 u40 40) u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3827,(R (R Z7689 u40 40) u104 104),(R u1 Z102 1)⟩,⟨Z1116,Z5188,Z1116,Z1116⟩,⟨Z1969,(R (R (R Z5706 u60 60) u124 124) u127 127),Z1969,Z1969⟩,⟨Z2750,Z6866,Z2750,Z2750⟩⟩,⟨⟨(R Z352 u103 103),Z4248,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1352,Z5305,Z1352,Z1352⟩,⟨Z2223,(R (R (R Z5870 u60 60) u124 124) u127 127),Z2223,Z2223⟩,⟨(R u113 Z2939 113),Z7082,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z4579 u60 60) u124 124),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1492 93),(R Z5417 u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2338 45),Z6392,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u96 Z3305 96),Z7318,(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩,⟨⟨Z958,Z5066,Z958,Z958⟩,⟨Z1760,Z5567,Z1760,Z1760⟩,⟨(R u49 Z2530 49),Z6694,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3596,Z7556,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3876,(R (R Z7741 u40 40) u104 104),(R u8 Z160 8)⟩,⟨Z1167,Z5210,Z1167,Z1167⟩,⟨(R u109 Z2116 109),(R Z5789 u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2777,Z6946,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z441 65),Z4306,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1381,Z5325,Z1381,Z1381⟩,⟨Z2247,(R (R Z5998 u40 40) u104 104),Z2247,Z2247⟩,⟨(R Z2995 u124 124),(R (R Z7120 u40 40) u104 104),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u16 Z682 16),(R Z4627 u103 103),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u96 (R u93 Z1529 93) 96),(R Z5453 u127 127),(R u96 (R u93 Z1529 93) 96),(R u96 (R u93 Z1529 93) 96)⟩,⟨(R u45 Z2386 45),(R (R (R Z6464 u40 40) u88 88) u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3359,Z7353,Z3359,Z3359⟩⟩,⟨⟨Z992,Z5093,Z992,Z992⟩,⟨(R Z1817 u103 103),(R (R (R Z5585 u60 60) u124 124) u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2578 49),Z6739,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3674,Z7598,Z3674,Z3674⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29372 ok29372)
