import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s30162 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 57349) (lf 57349)) (node (lf 7046750245) (lf 116561118134336) (lf 7046750245) (lf 7046750245)) (node (lf 57729259987013) (lf 1130534362313244752) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258185) (lf 1153022670682914852) (lf 7047258185) (lf 7047258185))) (node (node (lf 1006739467) (lf 105563317338136) (lf 1006739467) (lf 1006739467)) (node (lf 12282388627) (lf 16845438984) (lf 12282388627) (lf 12282388627)) (node (lf 8707854109071898083468) (lf 9076545756577952743432) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 62129856946281)) (node (node (lf 46732801187861) (lf 9298113862040845713436) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653868811560468630) (lf 1130537656418992142) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5839167513) (lf 8781478919489890746382) (lf 5839167513) (lf 5839167513)) (lf 1112522164304265398)) (node (node (lf 3825410071) (lf 131952938975276) (lf 3825410071) (lf 3825410071)) (node (lf 4362592303) (lf 2097403) (lf 4362592303) (lf 4362592303)) (node (lf 1585320401457348688) (lf 130852890460196) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3457327))) (node (node (node (lf 2483134469) (lf 3375485) (lf 2483134469) (lf 2483134469)) (node (lf 1053937981860438154) (lf 138551887888456) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 7047028745) (lf 1130538762373087342) (lf 7047028745) (lf 7047028745)) (node (lf 15772246187) (lf 7305793449980110340134) (lf 15772246187) (lf 15772246187))) (node (node (lf 42334217805837) (lf 8265096191712208519192) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702591025331) (lf 1130534357481406472) (lf 134702591025331) (lf 134702591025331)) (node (lf 131956429430988) (lf 8560226073697495678984) (lf 131956429430988) (lf 131956429430988)) (lf 16175177937)) (node (node (lf 117110136316053) (lf 7527082316872943042590) (lf 117110136316053) (lf 117110136316053)) (node (lf 864792845495992472) (lf 1130531059751780372) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 12765570287955020955674) (lf 135249863294996) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 9335178535360133824700)) (node (node (lf 253979) (lf 109962840309806) (lf 253979) (lf 253979)) (node (lf 1441187619047702584) (lf 1130511269750145062) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990885) (lf 129754720993336) (lf 1990885) (lf 1990885)) (lf 3178821))) (node (node (node (lf 1105927) (lf 7526974227183351070744) (lf 1105927) (lf 1105927)) (node (lf 130303739076749) (lf 9298167931624653324364) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044949476249731208) (lf 8559955857719852957704) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 139104127639725) (lf 9076689898154307928120) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 2080497671) (lf 7527046286976412385308) (lf 2080497671) (lf 2080497671)) (node (lf 9002839869819446395028) (lf 882790748511567884) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 117112149942421) (lf 107761535320076) (lf 117112149942421) (lf 117112149942421)) (lf 2007157)) (node (node (lf 47830836371475) (lf 112160789856286) (lf 47830836371475) (lf 47830836371475)) (node (lf 1564843) (lf 1044920335768289302) (lf 1564843) (lf 1564843)) (node (lf 1810525) (lf 108861718052886) (lf 1810525) (lf 1810525)) (lf 3219847)) (node (node (lf 1302559) (lf 109963242962996) (lf 1302559) (lf 1302559)) (node (lf 11953940561512800755716) (lf 1130531062167699512) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 16443580645) (lf 134153707094086) (lf 16443580645) (lf 16443580645)) (lf 3391829))) (node (node (node (lf 11208417415) (lf 7895981166252251250712) (lf 11208417415) (lf 11208417415)) (node (lf 8781505959233624260750) (lf 131955623329876) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912724082829) (lf 114358336749576) (lf 114912724082829) (lf 114912724082829)) (node (lf 9298226494919463764140) (lf 9076843027138708570180) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 149538950201356) (lf 8855301932278463594524) (lf 149538950201356) (lf 149538950201356)) (node (lf 135802505339063) (lf 738675560569667598) (lf 135802505339063) (lf 135802505339063)) (node (lf 7986667543) (lf 9076473702282449567758) (lf 7986667543) (lf 7986667543)) (lf 1135041812513980596)) (node (node (lf 118209782145171) (lf 95669054717996) (lf 118209782145171) (lf 118209782145171)) (node (lf 8389107765) (lf 13154607172) (lf 8389107765) (lf 8389107765)) (node (lf 16980353237) (lf 9076626829067826954262) (lf 16980353237) (lf 16980353237)) (lf 3375389)) (node (node (lf 125356406571173) (lf 112162400469046) (lf 125356406571173) (lf 125356406571173)) (node (lf 1468220762355195910) (lf 1107993270875504708) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 7449927751) (lf 17181802604) (lf 7449927751) (lf 7449927751)) (lf 3195235)))) (node (node (node (node (lf 1106053) (lf 3178869) (lf 1106053) (lf 1106053)) (node (lf 3825508361) (lf 116561118134336) (lf 3825508361) (lf 3825508361)) (node (lf 7047028807) (lf 1130533264412213352) (lf 7047028807) (lf 7047028807)) (node (lf 1080992019110461640) (lf 8707908128071660404772) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 11476770955) (lf 109961363914776) (lf 11476770955) (lf 11476770955)) (node (lf 1482805) (lf 1130494775062216712) (lf 1482805) (lf 1482805)) (node (lf 6510223437) (lf 7674674271766769500168) (lf 6510223437) (lf 6510223437)) (lf 1657386792662171728)) (node (node (lf 83418980840616371656237060) (lf 138548935098396) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 31339772813337) (lf 10403086356) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510256201) (lf 8781541969884674048014) (lf 6510256201) (lf 6510256201)) (lf 2056435)) (node (node (lf 3825410057) (lf 116559775957036) (lf 3825410057) (lf 3825410057)) (node (lf 516151) (lf 1130504672546062372) (lf 516151) (lf 516151)) (node (lf 123709958095056) (lf 101166210285606) (lf 123709958095056) (lf 123709958095056)) (lf 3424567))) (node (node (node (lf 4630814725) (lf 3473789) (lf 4630814725) (lf 4630814725)) (node (lf 11068532857727317475340) (lf 117661166649416) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 128107132035271) (lf 6789032397843495747592) (lf 128107132035271) (lf 128107132035271)) (node (lf 68726792478765) (lf 8781695105466144456742) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 95118293049477) (lf 117657945423896) (lf 95118293049477) (lf 95118293049477)) (node (lf 103916265447589) (lf 1130538755527983112) (lf 103916265447589) (lf 103916265447589)) (node (lf 16309199059) (lf 9076842994153359736840) (lf 16309199059) (lf 16309199059)) (lf 17248952529)) (node (node (lf 117110136283269) (lf 7084369466302363254814) (lf 117110136283269) (lf 117110136283269)) (node (lf 105565532897432) (lf 1130537656821645332) (lf 105565532897432) (lf 105565532897432)) (node (lf 2056413) (lf 7305658332095684329492) (lf 2056413) (lf 2056413)) (lf 141304224686273)) (node (node (lf 1269899) (lf 131953073193006) (lf 1269899) (lf 1269899)) (node (lf 175926223028280) (lf 1044926383417786406) (lf 175926223028280) (lf 175926223028280)) (node (lf 133056612319460) (lf 108864805060676) (lf 133056612319460) (lf 133056612319460)) (lf 3293509))) (node (node (node (lf 2617368583) (lf 85772107743256) (lf 2617368583) (lf 2617368583)) (node (lf 11142328842320922066958) (lf 131955623329876) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 13758980235) (lf 6124994647185017716744) (lf 13758980235) (lf 13758980235)) (node (lf 132507057823917) (lf 9002947957855609290808) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 783713206178758790) (lf 9297933718055750565916) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 31339772698647) (lf 1130517865075179532) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098999269653364932) (lf 130851279847436) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 13724936101522781798484)) (node (node (lf 84023517546408279781031942) (lf 1294366) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1466523) (lf 1098963531296833558) (lf 1466523) (lf 1466523)) (node (lf 6510321693) (lf 134150485868566) (lf 6510321693) (lf 6510321693)) (lf 3326211)) (node (node (lf 86441664369572064459407374) (lf 112162266251316) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 125907840344261) (lf 1130537659237564472) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676933) (lf 129756331606096) (lf 15906676933) (lf 15906676933)) (lf 3293529))) (node (node (node (lf 1122313) (lf 95667712540696) (lf 1122313) (lf 1122313)) (node (lf 16174817453) (lf 138552827412566) (lf 16174817453) (lf 16174817453)) (node (lf 121510062301381) (lf 135249057988616) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449960495) (lf 1153035867104346182) (lf 7449960495) (lf 7449960495))) (node (node (lf 1543675923) (lf 9298059818845317169180) (lf 1543675923) (lf 1543675923)) (node (lf 100617327796375) (lf 882790748645785614) (lf 100617327796375) (lf 100617327796375)) (node (lf 118211661586583) (lf 127552879132686) (lf 118211661586583) (lf 118211661586583)) (lf 1135041811574325428)) (node (node (lf 118209782145159) (lf 9297969755648862617644) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953559221) (lf 13959913552) (lf 12953559221) (lf 12953559221)) (node (lf 16980353181) (lf 7674737329858134196246) (lf 16980353181) (lf 16980353181)) (lf 3522845)) (node (node (lf 1368103) (lf 116560447045686) (lf 1368103) (lf 1368103)) (node (lf 127008023060679) (lf 1044943975603830854) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040927463) (lf 17181868148) (lf 16040927463) (lf 16040927463)) (lf 3211625)))) (node (node (node (node (lf 1204359) (lf 3309941) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 138551351017536) (lf 1400875) (lf 1400875)) (node (lf 57729796874309) (lf 1130538761970434152) (lf 57729796874309) (lf 57729796874309)) (node (lf 131957033582792) (lf 9003074047650059616292) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 13624500363) (lf 112160387203096) (lf 13624500363) (lf 13624500363)) (node (lf 64325255864341) (lf 1130511267736879112) (lf 64325255864341) (lf 64325255864341)) (node (lf 7584096337) (lf 1153022668803866632) (lf 7584096337) (lf 7584096337)) (lf 16175194345)) (node (node (lf 99516339626131) (lf 7527046288075924013086) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362543157) (lf 747682760227078164) (lf 4362543157) (lf 4362543157)) (node (lf 1549291054145634376) (lf 82473304375316) (lf 1549291054145634376) (lf 1549291054145634376)) (lf 1711436585662906428)) (node (node (lf 101715094446217) (lf 138550008840236) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953575607) (lf 1044925283906158628) (lf 12953575607) (lf 12953575607)) (node (lf 140752589652176) (lf 127554489745446) (lf 140752589652176) (lf 140752589652176)) (lf 3522875))) (node (node (node (lf 13221568645) (lf 3383707) (lf 13221568645) (lf 13221568645)) (node (lf 11611234445) (lf 131955086458956) (lf 11611234445) (lf 11611234445)) (node (lf 114912455598217) (lf 6051171642093026263048) (lf 114912455598217) (lf 114912455598217)) (node (lf 68726792429645) (lf 7305793459875714990136) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 774704907278172292) (lf 138548666662936) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 134702591025317) (lf 1130481581190922252) (lf 134702591025317) (lf 134702591025317)) (node (lf 1089988771796639890) (lf 6789041407241773760524) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 7986896947)) (node (node (lf 7822230218758660702340) (lf 7527136360068471586846) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 516139) (lf 16845553686) (lf 516139) (lf 516139)) (node (lf 2056415) (lf 8707754996888236507156) (lf 2056415) (lf 2056415)) (lf 141304157569216)) (node (node (lf 10478164998020038606860) (lf 117659421818926) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 17248559295) (lf 1130534359494672422) (lf 17248559295) (lf 17248559295)) (node (lf 7047258149) (lf 130855037943876) (lf 7047258149) (lf 7047258149)) (lf 3227975))) (node (node (node (lf 4765048839) (lf 7895918115857467949080) (lf 4765048839) (lf 4765048839)) (node (lf 11745452175) (lf 1835104) (lf 11745452175) (lf 11745452175)) (node (lf 59928551710789) (lf 8559964864919107715080) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104127590605) (lf 1153049060304551992) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 95668115988614) (lf 98966515908636) (lf 95668115988614) (lf 95668115988614)) (node (lf 34638307581975) (lf 1098963530625744908) (lf 34638307581975) (lf 34638307581975)) (node (lf 9003002017000365523092) (lf 7674674273965792755724) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 139104664576213)) (node (node (lf 87421443301511) (lf 9298113863140357341214) (lf 87421443301511) (lf 87421443301511)) (node (lf 2056347) (lf 140754333909014) (lf 2056347) (lf 2056347)) (node (lf 8389369933) (lf 6789140491931134230550) (lf 8389369933) (lf 8389369933)) (lf 3408145)) (node (node (lf 999903581552459918) (lf 117659824472116) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 125908377247941) (lf 1130512371275055172) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369543845) (lf 17181573200) (lf 15369543845) (lf 15369543845)) (lf 3318163))) (node (node (node (lf 110511187370119) (lf 98966247473176) (lf 110511187370119) (lf 110511187370119)) (node (lf 131954281660588) (lf 138554572243056) (lf 131954281660588) (lf 131954281660588)) (node (lf 130306960629957) (lf 8560027915313891016712) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507192058031) (lf 9076897071433748742214) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12013723795) (lf 8855355975473992138780) (lf 12013723795) (lf 12013723795)) (node (lf 135802505322663) (lf 936833944174329870) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804116066455) (lf 17181032462) (lf 135804116066455) (lf 135804116066455)) (lf 7986798647)) (node (node (lf 7896026202252887867526) (lf 109962706092076) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12685058221) (lf 15838961772) (lf 12685058221) (lf 12685058221)) (node (lf 6510338079) (lf 9076897045045469675542) (lf 6510338079) (lf 6510338079)) (lf 3490079)) (node (node (lf 127005875364007) (lf 123157516910646) (lf 127005875364007) (lf 127005875364007)) (node (lf 126458200129735) (lf 1130534361642156102) (lf 126458200129735) (lf 126458200129735)) (node (lf 16577847527) (lf 8560036937906308562980) (lf 16577847527) (lf 16577847527)) (lf 3178861)))) (node (node (node (node (lf 872488965) (lf 3277175) (lf 872488965) (lf 872488965)) (node (lf 15772000427) (lf 9298077857433082495048) (lf 15772000427) (lf 15772000427)) (node (lf 57729259970569) (lf 140754334613612) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742795) (lf 8560118003799113007142) (lf 7315742795) (lf 7315742795))) (node (node (lf 1946263557) (lf 131951596797976) (lf 1946263557) (lf 1946263557)) (node (lf 93091568025198314593337364) (lf 1130517864806744072) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 132506252353741) (lf 9076680864566774104072) (lf 132506252353741) (lf 132506252353741)) (lf 132507057856721)) (node (node (lf 99516339658901) (lf 9297933719155262193694) (lf 99516339658901) (lf 99516339658901)) (node (lf 106115288719541) (lf 1130511268542185492) (lf 106115288719541) (lf 106115288719541)) (node (lf 1549291054011318296) (lf 107762072190996) (lf 1549291054011318296) (lf 1549291054011318296)) (lf 141304224653501)) (node (node (lf 828746454143238280) (lf 7896026214343152943150) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12819292319) (lf 1130537657895387172) (lf 12819292319) (lf 12819292319)) (node (lf 942187) (lf 107764488110136) (lf 942187) (lf 942187)) (lf 3473729))) (node (node (node (lf 11074183301) (lf 3506559) (lf 11074183301) (lf 11074183301)) (node (lf 15906218149) (lf 8855392030659290234956) (lf 15906218149) (lf 15906218149)) (node (lf 936859236700815496) (lf 8781289765007005958152) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 110016382146554406048989228) (lf 8560181064089500958776) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 918828892453707908) (lf 7526983236581629083676) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 134702322458773) (lf 1130493675819008012) (lf 134702322458773) (lf 134702322458773)) (node (lf 7852433429) (lf 8707538819708075819020) (lf 7852433429) (lf 7852433429)) (lf 16577880275)) (node (node (lf 30238650343447) (lf 109961766567966) (lf 30238650343447) (lf 30238650343447)) (node (lf 1548459) (lf 882790749182656534) (lf 1548459) (lf 1548459)) (node (lf 1728667) (lf 9076870022348193775636) (lf 1728667) (lf 1728667)) (lf 1157563658807279808)) (node (node (lf 990878240020267148) (lf 100067638165556) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 17248559289) (lf 1130511270958104632) (lf 17248559289) (lf 17248559289)) (node (lf 7852564549) (lf 114362497499206) (lf 7852564549) (lf 7852564549)) (lf 3293515))) (node (node (node (lf 13355786375) (lf 7084324427007554584600) (lf 13355786375) (lf 13355786375)) (node (lf 16040583343) (lf 117661971955796) (lf 16040583343) (lf 16040583343)) (node (lf 59928820162573) (lf 91268592222216) (lf 59928820162573) (lf 59928820162573)) (node (lf 9298240007368016167116) (lf 8560181070686570725444) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5435940873) (lf 100066027552796) (lf 5435940873) (lf 5435940873)) (node (lf 101717107957911) (lf 698139315632504846) (lf 101717107957911) (lf 101717107957911)) (node (lf 5839151127) (lf 9076842996352382992396) (lf 5839151127) (lf 5839151127)) (lf 139104664461493)) (node (node (lf 118207768879239) (lf 131951999451166) (lf 118207768879239) (lf 118207768879239)) (node (lf 4362575901) (lf 11141341222) (lf 4362575901) (lf 4362575901)) (node (lf 15101305037) (lf 8560036930209727168534) (lf 15101305037) (lf 15101305037)) (lf 3277077)) (node (node (lf 10773348927599370608644) (lf 105565330604086) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 1026932878649892996) (lf 1130533261996294212) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7986815079) (lf 135255500439656) (lf 7986815079) (lf 7986815079)) (lf 3490145))) (node (node (node (lf 109960357789828) (lf 100065759117336) (lf 109960357789828) (lf 109960357789828)) (node (lf 3691421747) (lf 698139315229851656) (lf 3691421747) (lf 3691421747)) (node (lf 8117504253868195217548) (lf 6789149491433807593480) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 131957436268718)) (node (node (lf 1220629) (lf 131951865233436) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 1130533258372415502) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108003719927611542) (lf 9002749776382260445198) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 135805189939383)) (node (node (lf 13745439023113) (lf 7896125292435443646508) (lf 13745439023113) (lf 13745439023113)) (node (lf 16980091053) (lf 16375832692) (lf 16980091053) (lf 16980091053)) (node (lf 15101321431) (lf 108862657576996) (lf 15101321431) (lf 15101321431)) (lf 3326247)) (node (node (lf 126456052375686) (lf 109964048269376) (lf 126456052375686) (lf 126456052375686)) (node (lf 126458200121478) (lf 140754334302278) (lf 126458200121478) (lf 126458200121478)) (node (lf 16577781927) (lf 7305739405685070168100) (lf 16577781927) (lf 16577781927)) (lf 3309933))))) (node (node (node (node (node (lf 155653) (lf 3375473) (lf 155653) (lf 155653)) (node (lf 3825524745) (lf 131954281152576) (lf 3825524745) (lf 3825524745)) (node (lf 40136939708425) (lf 1130537660848177232) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584161865) (lf 7305793448880598712356) (lf 7584161865) (lf 7584161865))) (node (node (lf 2885804043) (lf 9298023787849274884120) (lf 2885804043) (lf 2885804043)) (node (lf 16308953267) (lf 738675560167014408) (lf 16308953267) (lf 16308953267)) (node (lf 1712209) (lf 1153012773199069192) (lf 1712209) (lf 1712209)) (lf 62129856946257)) (node (node (lf 83418980732527781374738436) (lf 117658213859356) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1515577) (lf 1107970730014720014) (lf 1515577) (lf 1515577)) (node (lf 6510272585) (lf 7305793436785970806798) (lf 6510272585) (lf 6510272585)) (lf 135805122822326)) (node (node (lf 31337759285257) (lf 1409068) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362592287) (lf 747687708499165220) (lf 4362592287) (lf 4362592287)) (node (lf 141302345490641) (lf 134151425392676) (lf 141302345490641) (lf 141302345490641)) (lf 3375413))) (node (node (node (lf 4630618117) (lf 3391869) (lf 4630618117) (lf 4630618117)) (node (lf 1417261) (lf 8855392028460266979400) (lf 1417261) (lf 1417261)) (node (lf 114912455614661) (lf 1130538762775740532) (lf 114912455614661) (lf 114912455614661)) (node (lf 9224444023324234301610) (lf 8560181054193896308774) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 95118293049483) (lf 8855392002071987912728) (lf 95118293049483) (lf 95118293049483)) (node (lf 99517816152213) (lf 1098963530357309448) (lf 99517816152213) (lf 99517816152213)) (node (lf 131956429430984) (lf 1153035862943596552) (lf 131956429430984) (lf 131956429430984)) (lf 141303419314385)) (node (node (lf 99516339626117) (lf 98966650126366) (lf 99516339626117) (lf 99516339626117)) (node (lf 105565532897460) (lf 1071941933398343700) (lf 105565532897460) (lf 105565532897460)) (node (lf 1827037) (lf 17181081620) (lf 1827037) (lf 1827037)) (lf 210014640521278)) (node (node (lf 1286299) (lf 112161863598126) (lf 1286299) (lf 1286299)) (node (lf 1441187619047702584) (lf 891803996086911014) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925351) (lf 130854232637496) (lf 1925351) (lf 1925351)) (lf 3195205))) (node (node (node (lf 1006706695) (lf 85772107743256) (lf 1006706695) (lf 1006706695)) (node (lf 8707709974640019669132) (lf 131955086458956) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1663051) (lf 1153002877594271752) (lf 1663051) (lf 1663051)) (node (lf 130307900154029) (lf 8560226100085774745656) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3154370575) (lf 7895981168451274506268) (lf 3154370575) (lf 3154370575)) (node (lf 9002857884217955877012) (lf 1130511268005314572) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134705007206597) (lf 114358605185036) (lf 134705007206597) (lf 134705007206597)) (lf 68727329415253)) (node (node (lf 47832447049751) (lf 9298077834343338311710) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564827) (lf 1130533258909286422) (lf 1564827) (lf 1564827)) (node (lf 6510321749) (lf 114359276273686) (lf 6510321749) (lf 6510321749)) (lf 3260675)) (node (node (lf 10551816850382935736334) (lf 112162266251316) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 11953940565910847266820) (lf 1130533261190987832) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 15638241477) (lf 135253218738246) (lf 15638241477) (lf 15638241477)) (lf 3178841))) (node (node (node (lf 13355901063) (lf 8855211858086892765208) (lf 13355901063) (lf 13355901063)) (node (lf 12953444525) (lf 138552693194836) (lf 12953444525) (lf 12953444525)) (node (lf 130305886871749) (lf 127552476479496) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298240007367613317292) (lf 9076870048736472842308) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 149538950201352) (lf 105563585773596) (lf 149538950201352) (lf 149538950201352)) (node (lf 101717107859607) (lf 1130494775464869902) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426781003799) (lf 90169483231246) (lf 65426781003799) (lf 65426781003799)) (lf 1135041812513849524)) (node (node (lf 100615985488007) (lf 7527082324569524437036) (lf 100615985488007) (lf 100615985488007)) (node (lf 4094009373) (lf 16845930564) (lf 4094009373) (lf 4094009373)) (node (lf 14832803997) (lf 1153022669743390742) (lf 14832803997) (lf 14832803997)) (lf 3391773)) (node (node (lf 125355869642884) (lf 7822338321638029361206) (lf 125355869642884) (lf 125355869642884)) (node (lf 1468229558448218118) (lf 1130538759554515012) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 7986798663) (lf 135255903092846) (lf 7986798663) (lf 7986798663)) (lf 3228003)))) (node (node (node (node (lf 1138821) (lf 3195253) (lf 1138821) (lf 1138821)) (node (lf 7046897701) (lf 117660629778496) (lf 7046897701) (lf 7046897701)) (node (lf 4899528713) (lf 1130534363923857512) (lf 4899528713) (lf 4899528713)) (node (lf 131957033582820) (lf 9003056033251550101540) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 13624254603) (lf 112160387203096) (lf 13624254603) (lf 13624254603)) (node (lf 64324987412517) (lf 828747552714588168) (lf 64324987412517) (lf 64324987412517)) (node (lf 7583965261) (lf 8560117987306438590472) (lf 7583965261) (lf 7583965261)) (lf 1657386792662138960)) (node (node (lf 86321931657363) (lf 6420241643651337650206) (lf 86321931657363) (lf 86321931657363)) (node (lf 4362543159) (lf 16845537300) (lf 4362543159) (lf 4362543159)) (node (lf 6510256153) (lf 9076689875064563744782) (lf 6510256153) (lf 6510256153)) (lf 2056427)) (node (node (lf 84122774184073) (lf 117659287601196) (lf 84122774184073) (lf 84122774184073)) (node (lf 4228243487) (lf 882795697320525860) (lf 4228243487) (lf 4228243487)) (node (lf 140752589668572) (lf 107763280150566) (lf 140752589668572) (lf 140752589668572)) (lf 3359035))) (node (node (node (lf 9463472261) (lf 3506557) (lf 9463472261) (lf 9463472261)) (node (lf 11068532865973856059404) (lf 123158724870216) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 114912455614601) (lf 8559919828922833928200) (lf 114912455614601) (lf 114912455614601)) (node (lf 68727060930637) (lf 9003056034351061729318) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 112710479093893) (lf 9298122867041077215256) (lf 112710479093893) (lf 112710479093893)) (node (lf 103916265447573) (lf 140747891343368) (lf 103916265447573) (lf 103916265447573)) (node (lf 14295916691) (lf 1153049057083326472) (lf 14295916691) (lf 14295916691)) (lf 9445818464107210014928)) (node (node (lf 6641530511650192507012) (lf 7527091324072197799966) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 105565532881048) (lf 1107970730417373204) (lf 105565532881048) (lf 105565532881048)) (node (lf 1810587) (lf 7305739396888977145876) (lf 1810587) (lf 1810587)) (lf 141304224555201)) (node (node (lf 10478020865789331144716) (lf 1425454) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 175926223011896) (lf 1130531060959739942) (lf 175926223011896) (lf 175926223011896)) (node (lf 7315726437) (lf 114362363281476) (lf 7315726437) (lf 7315726437)) (lf 3342661))) (node (node (node (lf 4764852231) (lf 6346391613663047041048) (lf 4764852231) (lf 4764852231)) (node (lf 11142328850567594852366) (lf 1736788) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15772246155) (lf 6789077433839769534472) (lf 15772246155) (lf 15772246155)) (node (lf 139104396091597) (lf 8707908139066776682552) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 86871016292486) (lf 95667980976156) (lf 86871016292486) (lf 86871016292486)) (node (lf 65424767508519) (lf 1044920335097200652) (lf 65424767508519) (lf 65424767508519)) (node (lf 990909030104334484) (lf 135249326424076) (lf 990909030104334484) (lf 990909030104334484)) (lf 13724936101522781667380)) (node (node (lf 87421443301523) (lf 138549069316126) (lf 87421443301523) (lf 87421443301523)) (node (lf 2056371) (lf 1130537656955863062) (lf 2056371) (lf 2056371)) (node (lf 6241820749) (lf 135249997512726) (lf 6241820749) (lf 6241820749)) (lf 3514795)) (node (node (lf 855771350710796430) (lf 9298077846437966217268) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 112713432342661) (lf 1130538758749208632) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906676901) (lf 130855843250256) (lf 15906676901) (lf 15906676901)) (lf 3342681))) (node (node (node (lf 204809) (lf 95667712540696) (lf 204809) (lf 204809)) (node (lf 12886327468) (lf 131956428636256) (lf 12886327468) (lf 12886327468)) (node (lf 130306155323589) (lf 17180983304) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449927727) (lf 8781695123058330501190) (lf 7449927727) (lf 7449927727))) (node (node (lf 10134659219) (lf 112160655638556) (lf 10134659219) (lf 10134659219)) (node (lf 135801968418983) (lf 1130511268139532302) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116164759) (lf 130851414065166) (lf 135804116164759) (lf 135804116164759)) (lf 2023543)) (node (node (lf 6715326495144419672198) (lf 100067101294636) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953559213) (lf 16846028880) (lf 12953559213) (lf 12953559213)) (node (lf 1826911) (lf 8560181045397803286550) (lf 1826911) (lf 1826911)) (lf 3359007)) (node (node (lf 3691372583) (lf 117659958689846) (lf 3691372583) (lf 3691372583)) (node (lf 118210990497927) (lf 1130531063107223622) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577798375) (lf 17181884534) (lf 16577798375) (lf 16577798375)) (lf 3228009)))) (node (node (node (node (lf 1204363) (lf 3162487) (lf 1204363) (lf 1204363)) (node (lf 3154485291) (lf 112163608428616) (lf 3154485291) (lf 3154485291)) (node (lf 44535120437257) (lf 140754334580840) (lf 44535120437257) (lf 44535120437257)) (node (lf 131957033566408) (lf 1153051257985663012) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 7453250302387237781643) (lf 9298077831044803428376) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64324987297813) (lf 891797947497889800) (lf 64324987297813) (lf 64324987297813)) (node (lf 12396716473473078755400) (lf 7305793433487435923464) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 17248952559)) (node (node (lf 117108525670547) (lf 94568603549726) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737953542169) (lf 1130494775867523092) (lf 35737953542169) (lf 35737953542169)) (node (lf 12691792315561036808216) (lf 6789077440436839301140) (lf 12691792315561036808216) (lf 12691792315561036808216)) (lf 1711436585126035516)) (node (node (lf 828746454143238280) (lf 98967723868206) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953575599) (lf 1130531060825522212) (lf 12953575599) (lf 12953575599)) (node (lf 942181) (lf 129753513033766) (lf 942181) (lf 942181)) (lf 3350935))) (node (node (node (lf 10000375941) (lf 3408255) (lf 10000375941) (lf 10000375941)) (node (lf 15906218155) (lf 1671244) (lf 15906218155) (lf 15906218155)) (node (lf 128106595131529) (lf 6124958618387998687240) (lf 128106595131529) (lf 128106595131529)) (node (lf 68726792429613) (lf 7674728341350577111096) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 918820095354028164) (lf 6346391615862070296604) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 134702591025301) (lf 698139315498287116) (lf 134702591025301) (lf 134702591025301)) (node (lf 1744981) (lf 7305550241306580729868) (lf 1744981) (lf 1744981)) (lf 16577896691)) (node (node (lf 7822230220957683957892) (lf 7822284265248361283614) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11584834534455200006170) (lf 747682760361295894) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1826971) (lf 8781541973183208931348) (lf 1826971) (lf 1826971)) (lf 141304157438144)) (node (node (lf 103914386137229) (lf 123156980039726) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559225) (lf 1130537658029604902) (lf 12953559225) (lf 12953559225)) (node (lf 7852630117) (lf 134153572876356) (lf 7852630117) (lf 7852630117)) (lf 3260743))) (node (node (node (lf 9597689991) (lf 86871619387416) (lf 9597689991) (lf 9597689991)) (node (lf 12819226791) (lf 1966192) (lf 12819226791) (lf 12819226791)) (node (lf 59928551710733) (lf 8707538817509052563464) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104127590573) (lf 8781713129760258621496) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 783713206178758790) (lf 7084369465202851627036) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 65424633159703) (lf 1130537656284774412) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098999269653250196) (lf 8707754992490189996044) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 139104664576181)) (node (node (lf 100615985504407) (lf 117658348077086) (lf 100615985504407) (lf 100615985504407)) (node (lf 9224227824150015983770) (lf 11006148635) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6241755165) (lf 8560027923010472411158) (lf 6241755165) (lf 6241755165)) (lf 3457297)) (node (node (lf 8191210140077751713934) (lf 131953475846196) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 117111747289221) (lf 1130517868833275972) (lf 117111747289221) (lf 117111747289221)) (node (lf 9003074085041038983332) (lf 129757942218856) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3375457))) (node (node (node (lf 110511187370117) (lf 9297969744653746339864) (lf 110511187370117) (lf 110511187370117)) (node (lf 16107700398) (lf 698134917183275016) (lf 16107700398) (lf 16107700398)) (node (lf 121509793800333) (lf 8707601867903835865096) (lf 121509793800333) (lf 121509793800333)) (node (lf 131957436268774) (lf 9076870068527682142312) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 14161207443) (lf 112160655638556) (lf 14161207443) (lf 14161207443)) (node (lf 135802505322647) (lf 1130517865209397262) (lf 135802505322647) (lf 135802505322647)) (node (lf 1108007568553951430) (lf 6125057700878335901710) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 7986667575)) (node (node (lf 7896026205551489900678) (lf 7822320301741961707564) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12685058205) (lf 16846258284) (lf 12685058205) (lf 12685058205)) (node (lf 778327) (lf 91270471270436) (lf 778327) (lf 778327)) (lf 3522847)) (node (node (lf 100067236438150) (lf 131953610063926) (lf 100067236438150) (lf 100067236438150)) (node (lf 117661167575174) (lf 1130537660177088582) (lf 117661167575174) (lf 117661167575174)) (node (lf 16040911047) (lf 8707610890496253411364) (lf 16040911047) (lf 16040911047)) (lf 3195245)))) (node (node (node (node (lf 1409359877) (lf 3449251) (lf 1409359877) (lf 1409359877)) (node (lf 11745452171) (lf 117661166649416) (lf 11745452171) (lf 11745452171)) (node (lf 7047094345) (lf 1099009161364930670) (lf 7047094345) (lf 7047094345)) (node (lf 16040960235) (lf 8707691956389057855526) (lf 16040960235) (lf 16040960235))) (node (node (lf 3020136461) (lf 1245208) (lf 3020136461) (lf 3020136461)) (node (lf 93091568025198314593222676) (lf 1044920334828765192) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 132506252353737) (lf 7674737322161552801800) (lf 132506252353737) (lf 132506252353737)) (lf 16175177961)) (node (node (lf 117108525703317) (lf 6715398556030482104350) (lf 117108525703317) (lf 117108525703317)) (node (lf 101717107974297) (lf 1130512368053829652) (lf 101717107974297) (lf 101717107974297)) (node (lf 778333) (lf 114359142055956) (lf 778333) (lf 778333)) (lf 139104664527037)) (node (node (lf 101165338640520) (lf 100067235512366) (lf 101165338640520) (lf 101165338640520)) (node (lf 12819226783) (lf 828753601303609382) (lf 12819226783) (lf 12819226783)) (node (lf 1594336947366314084) (lf 108863999754296) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3506497))) (node (node (node (lf 13221666949) (lf 3539327) (lf 13221666949) (lf 13221666949)) (node (lf 12684992653) (lf 116561923440716) (lf 12684992653) (lf 12684992653)) (node (lf 8560226109437932765320) (lf 5534689829625983565832) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132507057873101) (lf 8707755016679445807160) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1171471) (lf 7822131141761518780444) (lf 1171471) (lf 1171471)) (node (lf 6936804533563976614036) (lf 1130494775330652172) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327135043605) (lf 9076473701182937939980) (lf 64327135043605) (lf 64327135043605)) (lf 16577880243)) (node (node (lf 47830836387863) (lf 112160789856286) (lf 47830836387863) (lf 47830836387863)) (node (lf 1548443) (lf 1130511268676403222) (lf 1548443) (lf 1548443)) (node (lf 2056395) (lf 90170020102166) (lf 2056395) (lf 2056395)) (lf 3162371)) (node (node (lf 990895282651873428) (lf 105565196386356) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1153027620231151800) (lf 1130512370469748792) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852564517) (lf 127556637229126) (lf 7852564517) (lf 7852564517)) (lf 3391821))) (node (node (node (lf 10134610055) (lf 7527046284777389129752) (lf 10134610055) (lf 10134610055)) (node (lf 16040452239) (lf 9298122900026426048596) (lf 16040452239) (lf 16040452239)) (node (lf 59928551661581) (lf 101164197019656) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298240007368016167084) (lf 9002902928456405270596) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5435924489) (lf 9297978754052024352796) (lf 5435924489) (lf 5435924489)) (node (lf 135802102669491) (lf 698140415144149006) (lf 135802102669491) (lf 135802102669491)) (node (lf 6376054807) (lf 82472901722126) (lf 6376054807) (lf 6376054807)) (lf 139104664330421)) (node (node (lf 118209782161559) (lf 9298239963929923944478) (lf 118209782161559) (lf 118209782161559)) (node (lf 8389140541) (lf 16845684774) (lf 8389140541) (lf 8389140541)) (node (lf 16980386013) (lf 7305739397988488773654) (lf 16980386013) (lf 16980386013)) (lf 3162391)) (node (node (lf 99517413499013) (lf 9298023804341949300790) (lf 99517413499013) (lf 99517413499013)) (node (lf 1026937276696404100) (lf 1071964473856475204) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7047274567) (lf 17181769832) (lf 7047274567) (lf 7047274567)) (lf 3514795))) (node (node (node (lf 900803497552822404) (lf 9297978751853001097240) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12282405043) (lf 1130484879457419272) (lf 12282405043) (lf 12282405043)) (node (lf 8707800064226900869260) (lf 7674593206973476683784) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 131957436235950)) (node (node (lf 29139004497941) (lf 1277980) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653869361651925142) (lf 1071941932995690510) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568553853078) (lf 8560036925811680657422) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 135805928259798)) (node (node (lf 1677910037) (lf 8855355984270085161004) (lf 1677910037) (lf 1677910037)) (node (lf 16980091037) (lf 16510050422) (lf 16980091037) (lf 16980091037)) (node (lf 15101321375) (lf 114360215797796) (lf 15101321375) (lf 15101321375)) (lf 3391789)) (node (node (lf 1035927981531652230) (lf 112163071557696) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1646665) (lf 1044949473161969744) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 8560118002699601379364) (lf 15503777959) (lf 15503777959)) (lf 3162479))))) (node (node (node (node (node (lf 155655) (lf 3408241) (lf 155655) (lf 155655)) (node (lf 7046897703) (lf 1572928) (lf 7046897703) (lf 7046897703)) (node (lf 5436416071) (lf 1130538760359821392) (lf 5436416071) (lf 5436416071)) (node (lf 13282160193960349040712) (lf 8560181053094384680996) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 5033287691) (lf 109961363914776) (lf 5033287691) (lf 5033287691)) (node (lf 16308920467) (lf 1130493675550572552) (lf 16308920467) (lf 16308920467)) (node (lf 5436448841) (lf 7231952413996934955016) (lf 5436448841) (lf 5436448841)) (lf 62129856913489)) (node (node (lf 83418980840616371656237074) (lf 131951865233436) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 35737953558581) (lf 698140415546802196) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510272537) (lf 8560172033800502018062) (lf 6510272537) (lf 6510272537)) (lf 1112522164304265398)) (node (node (lf 1677893641) (lf 138550008840236) (lf 1677893641) (lf 1677893641)) (node (lf 532543) (lf 1130494776941264932) (lf 532543) (lf 532543)) (node (lf 141302345474257) (lf 135250937036836) (lf 141302345474257) (lf 141302345474257)) (lf 3391797))) (node (node (node (lf 2483200005) (lf 3416479) (lf 2483200005) (lf 2483200005)) (node (lf 11068316684945203691532) (lf 116561655005256) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 128106595147973) (lf 140754334679156) (lf 128106595147973) (lf 128106595147973)) (node (lf 1941613) (lf 8560226090190170095654) (lf 1941613) (lf 1941613))) (node (node (lf 112710479093899) (lf 116558433779736) (lf 112710479093899) (lf 112710479093899)) (node (lf 134702322573477) (lf 1130537656016338952) (lf 134702322573477) (lf 134702322573477)) (node (lf 5839167571) (lf 8707908112678497615880) (lf 5839167571) (lf 5839167571)) (lf 17248952553)) (node (node (lf 117108525670533) (lf 98966650126366) (lf 117108525670533) (lf 117108525670533)) (node (lf 864792845495992472) (lf 1130534358286712852) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1810643) (lf 7305649324896429572116) (lf 1810643) (lf 1810643)) (lf 210014103650366)) (node (node (lf 1302683) (lf 116559910174766) (lf 1302683) (lf 1302683)) (node (lf 1441187619047702584) (lf 1130512369261789222) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990887) (lf 135252279214136) (lf 1990887) (lf 1990887)) (lf 3227973))) (node (node (node (lf 4764803079) (lf 7822122132363240767512) (lf 4764803079) (lf 4764803079)) (node (lf 1433647) (lf 138552156323916) (lf 1433647) (lf 1433647)) (node (lf 1486246156249423882) (lf 82472499068936) (lf 1486246156249423882) (lf 1486246156249423882)) (node (lf 139104396091621) (lf 8707800052675719594040) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 96217938911371) (lf 8855211860285916020764) (lf 96217938911371) (lf 96217938911371)) (node (lf 9002857885867424645268) (lf 1130512367516958732) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 121510330671253) (lf 127552744914956) (lf 121510330671253) (lf 121510330671253)) (lf 68727329300565)) (node (node (lf 84023517546404981246148614) (lf 117658348077086) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 2056383) (lf 1071941933532561430) (lf 2056383) (lf 2056383)) (node (lf 6510321741) (lf 127553416003606) (lf 6510321741) (lf 6510321741)) (lf 3293443)) (node (node (lf 10551960982613777399830) (lf 7822338320538517733428) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11953940565911115702276) (lf 1071957876786708536) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 15638241445) (lf 17181491270) (lf 15638241445) (lf 15638241445)) (lf 3211609))) (node (node (node (lf 13356032135) (lf 94568200896536) (lf 13356032135) (lf 13356032135)) (node (lf 16174669997) (lf 123159664394326) (lf 16174669997) (lf 16174669997)) (node (lf 112713566560397) (lf 129751499767816) (lf 112713566560397) (lf 112713566560397)) (node (lf 1957999) (lf 8560226107782356140102) (lf 1957999) (lf 1957999))) (node (node (lf 149538950184968) (lf 9298023790048298139676) (lf 149538950184968) (lf 149538950184968)) (node (lf 135802102669479) (lf 828747553117241358) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426780905495) (lf 108861181181966) (lf 65426780905495) (lf 65426780905495)) (lf 1103514964915290292)) (node (node (lf 118208171532423) (lf 8855247897879028072492) (lf 118208171532423) (lf 118208171532423)) (node (lf 8389107757) (lf 13288824902) (lf 8389107757) (lf 8389107757)) (node (lf 16980353229) (lf 7305793441184017317910) (lf 16980353229) (lf 16980353229)) (lf 3473693)) (node (node (lf 125356406513796) (lf 112162400469046) (lf 125356406513796) (lf 125356406513796)) (node (lf 12027736550504451858438) (lf 140754334285892) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 7986798631) (lf 17181818990) (lf 7986798631) (lf 7986798631)) (lf 3309923)))) (node (node (node (node (lf 1204357) (lf 3228021) (lf 1204357) (lf 1204357)) (node (lf 7046733833) (lf 131954281152576) (lf 7046733833) (lf 7046733833)) (node (lf 57729259986953) (lf 1130537662458789992) (lf 57729259986953) (lf 57729259986953)) (node (lf 1080992019110461640) (lf 9076843009546522525732) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 11476787339) (lf 7896125281440327368728) (lf 11476787339) (lf 11476787339)) (node (lf 31339638464533) (lf 1130504670667014152) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510223433) (lf 8707691939896383438856) (lf 6510223433) (lf 6510223433)) (lf 132507192107241)) (node (node (lf 99516071190675) (lf 6641602572536254922782) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737953558553) (lf 738675560972320788) (lf 35737953558553) (lf 35737953558553)) (node (lf 5704851481) (lf 1153035863346249742) (lf 5704851481) (lf 5704851481)) (lf 2072701)) (node (node (lf 101715094462613) (lf 123156845821996) (lf 101715094462613) (lf 101715094462613)) (node (lf 516143) (lf 891802896575283236) (lf 516143) (lf 516143)) (node (lf 1153045214564942032) (lf 108862791794726) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3391803))) (node (node (node (lf 10000343173) (lf 3539325) (lf 10000343173) (lf 10000343173)) (node (lf 11068532865973856010252) (lf 138551887888456) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 128106595147913) (lf 9076428662987640897544) (lf 128106595147913) (lf 128106595147913)) (node (lf 68727060930605) (lf 9076843010646034153510) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 112711552835717) (lf 131951596797976) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702859493557) (lf 140754333794312) (lf 134702859493557) (lf 134702859493557)) (node (lf 16309215443) (lf 5534662810227242549260) (lf 16309215443) (lf 16309215443)) (lf 7986913395)) (node (node (lf 7822122132367603810436) (lf 100066161770526) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 516157) (lf 140754333892628) (lf 516157) (lf 516157)) (node (lf 1827027) (lf 7674674278363839266836) (lf 1827027) (lf 1827027)) (lf 141303419248833)) (node (node (lf 10478164980977407000588) (lf 138550143057966) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953575609) (lf 1130533259983028262) (lf 12953575609) (lf 12953575609)) (node (lf 7852597349) (lf 127556503011396) (lf 7852597349) (lf 7852597349)) (lf 3162439))) (node (node (node (lf 2617434119) (lf 7526983234382605828120) (lf 2617434119) (lf 2617434119)) (node (lf 11142328850567594819598) (lf 138552693194836) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 128656552321162) (lf 7231799291609604079624) (lf 128656552321162) (lf 128656552321162)) (node (lf 139104396091565) (lf 8781695115361749106744) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 95667109314694) (lf 95667980976156) (lf 95667109314694) (lf 95667109314694)) (node (lf 65424767508503) (lf 1130531059214909452) (lf 65424767508503) (lf 65424767508503)) (node (lf 1098999269653364884) (lf 17181016076) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 13724904574675183108148)) (node (node (lf 100615582834835) (lf 7896161313535881281566) (lf 100615582834835) (lf 100615582834835)) (node (lf 1400987) (lf 1107970730551590934) (lf 1400987) (lf 1400987)) (node (lf 8389369941) (lf 17181098006) (lf 8389369941) (lf 8389369941)) (lf 3547567)) (node (node (lf 999886538786652302) (lf 1474612) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 125908377215173) (lf 140754334187576) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443547845) (lf 134154378182736) (lf 16443547845) (lf 16443547845)) (lf 3391835))) (node (node (node (lf 598025) (lf 7527082313574408159256) (lf 598025) (lf 598025)) (node (lf 131954281660588) (lf 9298240000213807661152) (lf 131954281660588) (lf 131954281660588)) (node (lf 114912724033677) (lf 6125057697579801018376) (lf 114912724033677) (lf 114912724033677)) (node (lf 13503521126143666995246) (lf 9003056051943247773766) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 12013707411) (lf 7822338307344378200092) (lf 12013707411) (lf 12013707411)) (node (lf 135801968418967) (lf 891797947900542990) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804653068487) (lf 134149948997646) (lf 135804653068487) (lf 135804653068487)) (lf 7986896983)) (node (node (lf 7895918115861830975622) (lf 9297978762848117375020) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953559197) (lf 15570526312) (lf 12953559197) (lf 12953559197)) (node (lf 6510338135) (lf 9076734915458884042774) (lf 6510338135) (lf 6510338135)) (lf 3408159)) (node (node (lf 10847144912193109417990) (lf 1490998) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 127007083520135) (lf 1130533262130511942) (lf 127007083520135) (lf 127007083520135)) (node (lf 15638257863) (lf 6789149506826970382372) (lf 15638257863) (lf 15638257863)) (lf 3260777)))) (node (node (node (node (lf 80273610948740) (lf 3211639) (lf 80273610948740) (lf 80273610948740)) (node (lf 11745468587) (lf 7822338331533634011208) (lf 11745468587) (lf 11745468587)) (node (lf 7047028805) (lf 1130534364192292972) (lf 7047028805) (lf 7047028805)) (node (lf 1925227) (lf 7305739406784581795878) (lf 1925227) (lf 1925227))) (node (node (lf 1155085) (lf 116558433779736) (lf 1155085) (lf 1155085)) (node (lf 93089501971846011145191444) (lf 1130512367248523272) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 123709085556937) (lf 7674728314962298044424) (lf 123709085556937) (lf 123709085556937)) (lf 16175194321)) (node (node (lf 117110136283283) (lf 8855211861385427648542) (lf 117110136283283) (lf 117110136283283)) (node (lf 3825639449) (lf 1130504671472320532) (lf 3825639449) (lf 3825639449)) (node (lf 1549285556453179416) (lf 90169885884436) (lf 1549285556453179416) (lf 1549285556453179416)) (lf 141304224719085)) (node (node (lf 84122707067016) (lf 7084369475098456277038) (lf 84122707067016) (lf 84122707067016)) (node (lf 12953575583) (lf 1130533259848810532) (lf 12953575583) (lf 12953575583)) (node (lf 876647) (lf 135251071254566) (lf 876647) (lf 876647)) (lf 3375425))) (node (node (node (lf 11074117765) (lf 3441023) (lf 11074117765) (lf 11074117765)) (node (lf 12684992677) (lf 138552156323916) (lf 12684992677) (lf 12684992677)) (node (lf 128107132035209) (lf 6789041405042750504968) (lf 128107132035209) (lf 128107132035209)) (node (lf 68726792233005) (lf 8560172056890246201400) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 918828891447050372) (lf 6715326497336932417564) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 103915996881045) (lf 10403020812) (lf 103915996881045) (lf 103915996881045)) (node (lf 7852433477) (lf 81373255860236) (lf 7852433477) (lf 7852433477)) (lf 16443662547)) (node (node (lf 7822230220957885309060) (lf 105563719991326) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1564861) (lf 1130494776001740822) (lf 1564861) (lf 1564861)) (node (lf 1728715) (lf 9002947938064399990804) (lf 1728715) (lf 1728715)) (lf 1157563658807279808)) (node (node (lf 121506572181645) (lf 9298167915131978907694) (lf 121506572181645) (lf 121506572181645)) (node (lf 141300197728441) (lf 1130538757541249062) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315693637) (lf 135253084520516) (lf 7315693637) (lf 7315693637)) (lf 3293511))) (node (node (node (lf 10134560903) (lf 9297870665461944008728) (lf 10134560903) (lf 10134560903)) (node (lf 11745419407) (lf 138554572243056) (lf 11745419407) (lf 11745419407)) (node (lf 59928820162629) (lf 1153003977105915912) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307497500845) (lf 9076870042139403075640) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1006739465) (lf 7527091322972686172188) (lf 1006739465) (lf 1006739465)) (node (lf 93696104730989123407855638) (lf 1107970729880502284) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761367) (lf 9076689873965052117004) (lf 1761367) (lf 1761367)) (lf 134706483601589)) (node (node (lf 118208171548823) (lf 123155906297886) (lf 118208171548823) (lf 118208171548823)) (node (lf 4362575925) (lf 11007123492) (lf 4362575925) (lf 4362575925)) (node (lf 8389369885) (lf 9076536757075279380502) (lf 8389369885) (lf 8389369885)) (lf 3490065)) (node (node (lf 1351717) (lf 9298239976024551850036) (lf 1351717) (lf 1351717)) (node (lf 1026937276964864197) (lf 1044942876092203076) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1892455) (lf 130857453863016) (lf 1892455) (lf 1892455)) (lf 3408225))) (node (node (node (lf 83572078723204) (lf 7527091320773662916632) (lf 83572078723204) (lf 83572078723204)) (node (lf 16107700396) (lf 1130480481410842632) (lf 16107700396) (lf 16107700396)) (node (lf 130305886822541) (lf 9076536749378697986056) (lf 130305886822541) (lf 130305886822541)) (node (lf 1080995317913796782) (lf 1153055660595642472) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 14161436819) (lf 9298077833243826683932) (lf 14161436819) (lf 14161436819)) (node (lf 135801968320663) (lf 1044920335231418382) (lf 135801968320663) (lf 135801968320663)) (node (lf 999917328870719638) (lf 8560027918612425900046) (lf 999917328870719638) (lf 999917328870719638)) (lf 13798700558169410289718)) (node (node (lf 7896026205551422750854) (lf 109962706092076) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16980091061) (lf 15973179502) (lf 16980091061) (lf 16980091061)) (node (lf 6376054815) (lf 101166076067876) (lf 6376054815) (lf 6376054815)) (lf 3309861)) (node (node (lf 126456052433063) (lf 138550679928886) (lf 126456052433063) (lf 126456052433063)) (node (lf 126457260597382) (lf 1107994370387132486) (lf 126457260597382) (lf 126457260597382)) (node (lf 16040911015) (lf 9002758795676143108132) (lf 16040911015) (lf 16040911015)) (lf 3244397)))) (node (node (node (node (lf 4630585349) (lf 3187075) (lf 4630585349) (lf 4630585349)) (node (lf 15772016811) (lf 131954818023496) (lf 15772016811) (lf 15772016811)) (node (lf 5436416009) (lf 1130537662861443182) (lf 5436416009) (lf 5436416009)) (node (lf 15906726091) (lf 9002839861568947552294) (lf 15906726091) (lf 15906726091))) (node (node (lf 5167620109) (lf 138548666662936) (lf 5167620109) (lf 5167620109)) (node (lf 101716973740197) (lf 1130531058946473992) (lf 101716973740197) (lf 101716973740197)) (node (lf 123159329734856) (lf 8560181037701221892104) (lf 123159329734856) (lf 123159329734856)) (lf 141303419347153)) (node (node (lf 99516071190661) (lf 95668115193886) (lf 99516071190661) (lf 99516071190661)) (node (lf 106115288719513) (lf 1130517865612050452) (lf 106115288719513) (lf 106115288719513)) (node (lf 761883) (lf 127553281785876) (lf 761883) (lf 761883)) (lf 9445872513900345000124)) (node (node (lf 101165338624136) (lf 105564793733166) (lf 101165338624136) (lf 101165338624136)) (node (lf 864796144030826654) (lf 1130504672680280102) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1892581) (lf 114361557975096) (lf 1892581) (lf 1892581)) (lf 3522881))) (node (node (node (lf 13221798021) (lf 6641530511643681980440) (lf 13221798021) (lf 13221798021)) (node (lf 15906349229) (lf 117661435084876) (lf 15906349229) (lf 15906349229)) (node (lf 1044945627757707400) (lf 81372987424776) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132507057873069) (lf 8781541992974418231352) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 2080497675) (lf 86871887822876) (lf 2080497675) (lf 2080497675)) (node (lf 9002857885867424759972) (lf 828747552983023628) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974726246480931749908) (lf 90169349013516) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 16309182643)) (node (node (lf 47832447000599) (lf 7822338308443889827870) (lf 47832447000599) (lf 47832447000599)) (node (lf 2056381) (lf 891797948437413910) (lf 2056381) (lf 2056381)) (node (lf 1663131) (lf 91269531746326) (lf 1663131) (lf 1663131)) (lf 3187075)) (node (node (lf 990895282651873420) (lf 8265006135112823734324) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 11953940565911115726917) (lf 1130517868027969592) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 6778560549) (lf 129755660517446) (lf 6778560549) (lf 6778560549)) (lf 3457357))) (node (node (node (lf 11208351879) (lf 94568200896536) (lf 11208351879) (lf 11208351879)) (node (lf 131403384971431) (lf 123159530176596) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344827939109294114947084) (lf 107761266884616) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8855504637150434525356) (lf 9076689904751377694788) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 149534520999944) (lf 7527136358968959959068) (lf 149534520999944) (lf 149534520999944)) (node (lf 105015777091751) (lf 1130485979371716622) (lf 105015777091751) (lf 105015777091751)) (node (lf 7986667591) (lf 7305586271203111387150) (lf 7986667591) (lf 7986667591)) (lf 134705544077493)) (node (node (lf 100615985488019) (lf 138549069316126) (lf 100615985488019) (lf 100615985488019)) (node (lf 4094074925) (lf 12349300792) (lf 4094074925) (lf 4094074925)) (node (lf 15101304989) (lf 7674674279463350894614) (lf 15101304989) (lf 15101304989)) (lf 3277079)) (node (node (lf 125905692565637) (lf 7896107283534492270646) (lf 125905692565637) (lf 125905692565637)) (node (lf 1026937276964839556) (lf 1130534361507938372) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7047274535) (lf 130857722298476) (lf 7047274535) (lf 7047274535)) (lf 3539297))) (node (node (node (lf 109961364447366) (lf 105563317338136) (lf 109961364447366) (lf 109961364447366)) (node (lf 12148170899) (lf 698140414741495816) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898132620) (lf 8560036922513145774088) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 131407344877742)) (node (node (lf 46731190542357) (lf 8855392004271011168284) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076626847213796245654) (lf 1130534357884059662) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798001593970114710) (lf 8781397854696597929998) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 135805928259766)) (node (node (lf 31337759301641) (lf 112161729380396) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564735) (lf 16846340214) (lf 1564735) (lf 1564735)) (node (lf 14967038111) (lf 127554355527716) (lf 14967038111) (lf 14967038111)) (lf 3440941)) (node (node (lf 3825524773) (lf 8855355995265201438784) (lf 3825524773) (lf 3825524773)) (node (lf 44535120453701) (lf 1130531063778312272) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870068535266164902) (lf 8707691955289546227748) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3211631))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3482023) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 7046750217) (lf 138551351017536) (lf 7046750217) (lf 7046750217)) (node (lf 57729796874311) (lf 140754334384208) (lf 57729796874311) (lf 57729796874311)) (node (lf 132506789404873) (lf 9002902910864219226148) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9597722763) (lf 7822320290746845429784) (lf 9597722763) (lf 9597722763)) (node (lf 1089971177462849682) (lf 747682759421771784) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 62128917192781) (lf 7305739390291907379208) (lf 62128917192781) (lf 62128917192781)) (lf 62129722695761)) (node (node (lf 83418980840614172431630340) (lf 9298239962830412316700) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3825655861) (lf 1130485979774369812) (lf 3825655861) (lf 3825655861)) (node (lf 5839069209) (lf 8560181040999756775438) (lf 5839069209) (lf 5839069209)) (lf 2072827)) (node (node (lf 3825410069) (lf 8855392013067104190508) (lf 3825410069) (lf 3825410069)) (node (lf 4228309023) (lf 828752501791981604) (lf 4228309023) (lf 4228309023)) (node (lf 1153045214564942032) (lf 17181212708) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3424565))) (node (node (node (lf 4630683653) (lf 3441021) (lf 4630683653) (lf 4630683653)) (node (lf 11068532865973856059428) (lf 9298113886230101524552) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 110514274869385) (lf 76974940848136) (lf 110514274869385) (lf 110514274869385)) (node (lf 68726792478797) (lf 8707908129171172032550) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 112711552835723) (lf 8855401009271242670104) (lf 112711552835723) (lf 112711552835723)) (node (lf 134702322573461) (lf 1107970729612066824) (lf 134702322573461) (lf 134702322573461)) (node (lf 14430150867) (lf 8781695088973470040072) (lf 14430150867) (lf 14430150867)) (lf 16175145169)) (node (node (lf 117110136348821) (lf 9297969747952281223198) (lf 117110136348821) (lf 117110136348821)) (node (lf 101717040857240) (lf 1098963531162615828) (lf 101717040857240) (lf 101717040857240)) (node (lf 1810635) (lf 8707601874500905631764) (lf 1810635) (lf 1810635)) (lf 141304224686305)) (node (node (lf 1269907) (lf 117659421818926) (lf 1269907) (lf 1269907)) (node (lf 175926223028284) (lf 1130517866820010022) (lf 175926223028284) (lf 175926223028284)) (node (lf 1990891) (lf 17181376568) (lf 1990891) (lf 1990891)) (lf 3260741))) (node (node (node (lf 1543626759) (lf 7895909108658213191704) (lf 1543626759) (lf 1543626759)) (node (lf 61026049777679) (lf 117661971955796) (lf 61026049777679) (lf 61026049777679)) (node (lf 15772262603) (lf 6051207670890045292552) (lf 15772262603) (lf 15772262603)) (node (lf 132507057823949) (lf 8781587028970692018232) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 96217938911367) (lf 94568469331996) (lf 96217938911367) (lf 96217938911367)) (node (lf 1499191) (lf 936833944040112140) (lf 1499191) (lf 1499191)) (node (lf 134704470204565) (lf 129751768203276) (lf 134704470204565) (lf 134704470204565)) (lf 68727329169461)) (node (node (lf 84023517546408279848181766) (lf 131951999451166) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1466539) (lf 1130534358420930582) (lf 1466539) (lf 1466539)) (node (lf 8389402717) (lf 130851950936086) (lf 8389402717) (lf 8389402717)) (lf 3318163)) (node (node (lf 10551960982613777399822) (lf 8855355988668131672116) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 117111747322053) (lf 1130534360702631992) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443613413) (lf 127557308317776) (lf 16443613413) (lf 16443613413)) (lf 3277145))) (node (node (node (lf 7305658333200028598407) (lf 9297933715856727310360) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16174817455) (lf 131955757547606) (lf 16174817455) (lf 16174817455)) (node (lf 130305886871693) (lf 130851011411976) (lf 130305886871693) (lf 130305886871693)) (node (lf 7584210991) (lf 9076734941847163109446) (lf 7584210991) (lf 7584210991))) (node (node (lf 1204243) (lf 109961632350236) (lf 1204243) (lf 1204243)) (node (lf 135802102669463) (lf 1130504671069667342) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116164807) (lf 114358739402766) (lf 135804116164807) (lf 135804116164807)) (lf 9298262528114529304756)) (node (node (lf 118209782210711) (lf 98967589650476) (lf 118209782210711) (lf 118209782210711)) (node (lf 8389107741) (lf 16845946950) (lf 8389107741) (lf 8389107741)) (node (lf 14832738461) (lf 9076680872263355498518) (lf 14832738461) (lf 14832738461)) (lf 3490077)) (node (node (lf 1026919682631049348) (lf 9298077847537477845046) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1468229559387742214) (lf 1130517868967493702) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 6912794663) (lf 135256305746036) (lf 6912794663) (lf 6912794663)) (lf 3178857)))) (node (node (node (node (lf 1138823) (lf 3277173) (lf 1138823) (lf 1138823)) (node (lf 7046897673) (lf 9298239982621621616704) (lf 7046897673) (lf 7046897673)) (node (lf 5436416069) (lf 1108013062084804712) (lf 5436416069) (lf 5436416069)) (node (lf 128108541542600) (lf 1153049058962374692) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 13624270987) (lf 8855355973274968883224) (lf 13624270987) (lf 13624270987)) (node (lf 64325255864357) (lf 882790748243132424) (lf 64325255864357) (lf 64325255864357)) (node (lf 7583965257) (lf 8781478916191355863048) (lf 7583965257) (lf 7583965257)) (lf 132507192074449)) (node (node (lf 117108257235091) (lf 7084324430306089467934) (lf 117108257235091) (lf 117108257235091)) (node (lf 3825655833) (lf 1130493676355878932) (lf 3825655833) (lf 3825655833)) (node (lf 6510157849) (lf 8781695092272004923406) (lf 6510157849) (lf 6510157849)) (lf 1711436585663037500)) (node (node (lf 101715094462601) (lf 9298239971626505338924) (lf 101715094462601) (lf 101715094462601)) (node (lf 516127) (lf 1130512369127571492) (lf 516127) (lf 516127)) (node (lf 140752589668560) (lf 114360350015526) (lf 140752589668560) (lf 140752589668560)) (lf 3506491))) (node (node (node (lf 11074084997) (lf 3359103) (lf 11074084997) (lf 11074084997)) (node (lf 11611234469) (lf 116561923440716) (lf 11611234469) (lf 11611234469)) (node (lf 128107132035269) (lf 78074452492296) (lf 128107132035269) (lf 128107132035269)) (node (lf 62129722466349) (lf 1153049059096592422) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 112711552966797) (lf 9298239960631389061144) (lf 112711552966797) (lf 112711552966797)) (node (lf 101716973625493) (lf 698136016963354636) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134419) (lf 78074720927756) (lf 14430134419) (lf 14430134419)) (lf 7852679219)) (node (node (lf 7822230220957885309074) (lf 9297978755151535980574) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 499755) (lf 10403102742) (lf 499755) (lf 499755)) (node (lf 1827019) (lf 1153022669609173012) (lf 1827019) (lf 1827019)) (lf 141304157569248)) (node (node (lf 10478164998020038606868) (lf 116559910174766) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 141300197744825) (lf 1071947981182058534) (lf 141300197744825) (lf 141300197744825)) (node (lf 7047258181) (lf 129755526299716) (lf 7047258181) (lf 7047258181)) (lf 3211591))) (node (node (node (lf 4764917767) (lf 86871619387416) (lf 4764917767) (lf 4764917767)) (node (lf 11745452199) (lf 1753174) (lf 11745452199) (lf 11745452199)) (node (lf 1679437) (lf 7674521149379438624776) (lf 1679437) (lf 1679437)) (node (lf 132507057627309) (lf 9003056044246666379320) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 95668115988618) (lf 98966515908636) (lf 95668115988618) (lf 95668115988618)) (node (lf 30239992635415) (lf 1130533258238197772) (lf 30239992635415) (lf 30239992635415)) (node (lf 1098995421161226388) (lf 9076545758776975998988) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 13724936101521842143284)) (node (node (lf 118207768879251) (lf 116558836432926) (lf 118207768879251) (lf 118207768879251)) (node (lf 2056363) (lf 1130538756467507222) (lf 2056363) (lf 2056363)) (node (lf 6241820701) (lf 6125057705276382412822) (lf 6241820701) (lf 6241820701)) (lf 3375377)) (node (node (lf 999903581552459926) (lf 116560312827956) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 117111478853765) (lf 891820488761327684) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547813) (lf 135253889826896) (lf 16443547813) (lf 16443547813)) (lf 3539291))) (node (node (node (lf 4899151881) (lf 98966247473176) (lf 4899151881) (lf 4899151881)) (node (lf 16107552940) (lf 138553498501216) (lf 16107552940) (lf 16107552940)) (node (lf 130306155323533) (lf 6789140484234552836104) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507192090799) (lf 9076843028238220197958) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14161191059) (lf 7896125283639350624284) (lf 14161191059) (lf 14161191059)) (node (lf 105015642742935) (lf 1130512367651176462) (lf 105015642742935) (lf 105015642742935)) (node (lf 122609976533143) (lf 135249460641806) (lf 122609976533143) (lf 122609976533143)) (lf 7986798679)) (node (node (lf 7896026205551489900690) (lf 105564659515436) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 16980123837) (lf 16846225512) (lf 16980123837) (lf 16980123837)) (node (lf 794719) (lf 9076843001849941131286) (lf 794719) (lf 794719)) (lf 3473695)) (node (node (lf 100617059360903) (lf 116560447045686) (lf 100617059360903) (lf 100617059360903)) (node (lf 127008023044231) (lf 1071965573368102982) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638257831) (lf 7305658340891777351716) (lf 15638257831) (lf 15638257831)) (lf 3309929)))) (node (node (node (node (lf 1089541) (lf 3252619) (lf 1089541) (lf 1089541)) (node (lf 11611234443) (lf 112163608428616) (lf 11611234443) (lf 11611234443)) (node (lf 4899512329) (lf 1130537662727225452) (lf 4899512329) (lf 4899512329)) (node (lf 7449976939) (lf 7674674288259443916838) (lf 7449976939) (lf 7449976939))) (node (node (lf 1946263563) (lf 117657945423896) (lf 1946263563) (lf 1946263563)) (node (lf 93091568025198314593337380) (lf 936833943771676680) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 132505178579145) (lf 8560172030501967134728) (lf 132505178579145) (lf 132505178579145)) (lf 141303419347177)) (node (node (lf 86321931657349) (lf 94568603549726) (lf 86321931657349) (lf 86321931657349)) (node (lf 4362543129) (lf 882790749048438804) (lf 4362543129) (lf 4362543129)) (node (lf 1549291054145536024) (lf 101165002326036) (lf 1549291054145536024) (lf 1549291054145536024)) (lf 141304224719037)) (node (node (lf 101165338640532) (lf 100067235512366) (lf 101165338640532) (lf 101165338640532)) (node (lf 12819292335) (lf 1071946881670430756) (lf 12819292335) (lf 12819292335)) (node (lf 942183) (lf 17181229094) (lf 942183) (lf 942183)) (lf 3408193))) (node (node (node (lf 13221601413) (lf 3473791) (lf 13221601413) (lf 13221601413)) (node (lf 11611185293) (lf 7896161338824648720460) (lf 11611185293) (lf 11611185293)) (node (lf 1044949476249747652) (lf 8559928836122088685576) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 110016824881924623630630988) (lf 7674737348549831868472) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 918828892453707914) (lf 7084261378811794538524) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 134702859460757) (lf 16845471756) (lf 134702859460757) (lf 134702859460757)) (node (lf 5704818709) (lf 7305586270103599759372) (lf 5704818709) (lf 5704818709)) (lf 16443662515)) (node (node (lf 1237015) (lf 9298023791147809767454) (lf 1237015) (lf 1237015)) (node (lf 1548467) (lf 1130504671606538262) (lf 1548467) (lf 1548467)) (node (lf 2056403) (lf 9003056024455457079316) (lf 2056403) (lf 2056403)) (lf 141303352131776)) (node (node (lf 846763051944411276) (lf 138550143057966) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 17248559293) (lf 140754334040102) (lf 17248559293) (lf 17248559293)) (node (lf 7315693605) (lf 17181474884) (lf 7315693605) (lf 7315693605)) (lf 3342663))) (node (node (node (lf 11208302727) (lf 6715389545532692463640) (lf 11208302727) (lf 11208302727)) (node (lf 16040452263) (lf 2064508) (lf 16040452263) (lf 16040452263)) (node (lf 44535388872717) (lf 90169080578056) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127393965) (lf 7674737355146901635140) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5435940877) (lf 100066027552796) (lf 5435940877) (lf 5435940877)) (node (lf 101717107957927) (lf 140754333827084) (lf 101717107957927) (lf 101717107957927)) (node (lf 7986667603) (lf 1153035863212032012) (lf 7986667603) (lf 7986667603)) (lf 139104664461525)) (node (node (lf 100615582834823) (lf 9298167906335885885470) (lf 100615582834823) (lf 100615582834823)) (node (lf 4362575917) (lf 16845668388) (lf 4362575917) (lf 4362575917)) (node (lf 15101305045) (lf 6789149499130388987926) (lf 15101305045) (lf 15101305045)) (lf 3195157)) (node (node (lf 3557138469) (lf 105565330604086) (lf 3557138469) (lf 3557138469)) (node (lf 954875284611965060) (lf 1130531062973005892) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 7449944167) (lf 134155988795496) (lf 7449944167) (lf 7449944167)) (lf 3473761))) (node (node (node (lf 900803497552822404) (lf 100065759117336) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1466419) (lf 698136016694919176) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898132676) (lf 1153011673687425032) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1080995317913796782)) (node (node (lf 7748434236364146507923) (lf 116558702215196) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 1130531059349127182) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568553951382) (lf 8781388847497343172622) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 135805995245751)) (node (node (lf 1253401) (lf 112161729380396) (lf 1253401) (lf 1253401)) (node (lf 12684992669) (lf 16846274670) (lf 12684992669) (lf 12684992669)) (node (lf 778271) (lf 107763145932836) (lf 778271) (lf 778271)) (lf 3162407)) (node (node (lf 126455515504774) (lf 7527172407557188288576) (lf 126455515504774) (lf 126455515504774)) (node (lf 1035945575462789254) (lf 1130538759688732742) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16577781959) (lf 1153012775078117412) (lf 16577781959) (lf 16577781959)) (lf 3260781)))) (node (node (node (node (lf 1409392645) (lf 3219847) (lf 1409392645) (lf 1409392645)) (node (lf 15771984011) (lf 1638472) (lf 15771984011) (lf 15771984011)) (node (lf 57729796874249) (lf 1108016360619688046) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726059) (lf 1153022670817132582) (lf 15906726059) (lf 15906726059))) (node (node (lf 5167751181) (lf 7896161310237346398232) (lf 5167751181) (lf 5167751181)) (node (lf 101716973740181) (lf 1130533257969762312) (lf 101716973740181) (lf 101716973740181)) (node (lf 131955422757064) (lf 1153030365385375752) (lf 131955422757064) (lf 131955422757064)) (lf 17248952557)) (node (node (lf 117108257235077) (lf 95668115193886) (lf 117108257235077) (lf 117108257235077)) (node (lf 106115288703129) (lf 1044920335634071572) (lf 106115288703129) (lf 106115288703129)) (node (lf 778315) (lf 134150351650836) (lf 778315) (lf 778315)) (lf 9445872513899808129212)) (node (node (lf 237595) (lf 7527172397661583638574) (lf 237595) (lf 237595)) (node (lf 1581121) (lf 882796796832153638) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 127555697705016) (lf 1925349) (lf 1925349)) (lf 3547567))) (node (node (node (lf 7231862348606289805445) (lf 7379400274593406222360) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15906218125) (lf 123158993305676) (lf 15906218125) (lf 15906218125)) (node (lf 1044949476249747592) (lf 7305577260705321746440) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 139104127639757) (lf 9002902921859335503928) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 3154239499) (lf 9297870667660967264284) (lf 3154239499) (lf 3154239499)) (node (lf 9002857885867424759956) (lf 1130504670935449612) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704470319301) (lf 101164465455116) (lf 134704470319301) (lf 134704470319301)) (lf 9224480056519836713138)) (node (node (lf 30238650327059) (lf 8855355976573503766558) (lf 30238650327059) (lf 30238650327059)) (node (lf 1564851) (lf 1130517865746268182) (lf 1564851) (lf 1564851)) (node (lf 9224371956932425629850) (lf 101165136543766) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3195139)) (node (node (lf 8117414155484147122316) (lf 105565196386356) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11953868503918762827780) (lf 1044936279022436408) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 15906709733) (lf 130855172161606) (lf 15906709733) (lf 15906709733)) (lf 3244369))) (node (node (node (lf 13355835527) (lf 7822194189957278826520) (lf 13355835527) (lf 13355835527)) (node (lf 131403384938639) (lf 9298167936022699835476) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724082885) (lf 108860778528776) (lf 114912724082885) (lf 114912724082885)) (node (lf 9298240007368015970476) (lf 8560226106682844512324) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1225023080049508360) (lf 105563585773596) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 105015777091735) (lf 10403037198) (lf 105015777091735) (lf 105015777091735)) (node (lf 5839052823) (lf 8781325797102559870990) (lf 5839052823) (lf 5839052823)) (lf 1135041812513980628)) (node (node (lf 118208171532435) (lf 95669054717996) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094074909) (lf 16845832248) (lf 4094074909) (lf 4094074909)) (node (lf 14832804045) (lf 8560117995003019984918) (lf 14832804045) (lf 14832804045)) (lf 3326231)) (node (node (lf 98967590576260) (lf 109963377180726) (lf 98967590576260) (lf 98967590576260)) (node (lf 1630279) (lf 1130537660042870852) (lf 1630279) (lf 1630279)) (node (lf 7986864231) (lf 135255768875116) (lf 7986864231) (lf 7986864231)) (lf 3162467))) (node (node (node (lf 109961364447364) (lf 8855301930079440338968) (lf 109961364447364) (lf 109961364447364)) (node (lf 16308936883) (lf 10402988040) (lf 16308936883) (lf 16308936883)) (node (lf 8707854107422429315212) (lf 8707610875103090622472) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1974385)) (node (node (lf 46732801155093) (lf 116558702215196) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653869361651826838) (lf 1098963530759962638) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510272597) (lf 7674674275065304383502) (lf 6510272597) (lf 6510272597)) (lf 135805928128694)) (node (node (lf 1677910025) (lf 116559775957036) (lf 1677910025) (lf 1677910025)) (node (lf 4362592311) (lf 2097307) (lf 4362592311) (lf 4362592311)) (node (lf 1843297) (lf 129753378816036) (lf 1843297) (lf 1843297)) (lf 3457325)) (node (node (lf 2617548809) (lf 112163071557696) (lf 2617548809) (lf 2617548809)) (node (lf 4899528773) (lf 1130533262801600592) (lf 4899528773) (lf 4899528773)) (node (lf 1908841) (lf 9002839860469435924516) (lf 1908841) (lf 1908841)) (lf 3244399))))))
set_option maxRecDepth 524288 in
private def p30162 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19d62d386749fe708fc23a80b49fe31f443f74fef8b4e1b7a27dc5b9096a0f0a27cc4f90a5a13ea797c0651e5d3fb625384f69fd71acc2e685a89fd312dc1e142ff8bee01641fb42fd85fa0cfc17f4fe780563eaa7f2c5c10c1d3f8e36f827f0cc53f86006800902d53f7e004816c8ebb20043ae42c580be0fd2160c2c5066e0b027eec5571fb715e42c44f0980ca3c227ecc1550afa13da7ebc4950dc53f5621785c30c113f4e0158075001e02d20b9c189030a345a0b7c173002205ba7e8c3111f953f3e7e78fd11afa08246cf4fd1841a083c6ba4fcf98c6316c1058c569f9b00d40ef4fcb90e20c5c4df4fc99f92345c0c08d109f93061c0bd8d3e9f8f03ac09546e98d8e23fa371c5570b11198e37485a10dc5197e331859f0cbd3f162ad849b1f871c9c2c64fc1892a15642404fbf8aa2027c7b7863504563ef6414877f900e1dfa7ddc7310b1d3ee62e881e69f6f130429f4fb5810e02c27d9c6b30b9a1b820e8c33b066a15ec0e842db85c20b6c1a94eb1872e0bda723c0eb02d939167218e470d023912125ceb104953b7e3598ede9f6303ac0984faf810e03327d6c08701913eae04380b4906b1c1c39947038d760a1a37fc6ff0b4a1c0a089c1131f5507ee2fc81fa8f13033410b8087048516462ab855907b9163e2c885230b1d0b5616a883510361e227d5c56307513ea617384f4837b068c0de4fa78af616227d2c08701653e8e3d7880b903e202a7d0c08701953e7e14f812a9f3b085c00a4f9b8bce0f8a7ccc05107c9203e400880e9f2f09ec1a94f9585860caa7c9c5f50b513e46008801301953e3e5e4828d16513e3601883da9f171af41a94f898b521c2435c853e9f0f17a43054f8587020e8a7c1c81d0f593e0602a80768e1f0d843874f7d8e123df27bfc5af08220f02119c23306a53df635a853e9ef71b6c38e4f7981d604b205cc1550afa074a05bc0b7001602e27bbc48901c11dde1cc87769eeb157c1e384789ee706841c3813903893cf61c08f3c9ee31b5c36885a89edf0d9431a87129edb0d6c2a3856d1ed716047b4c3a70fb21f6c3cd41cf834a073a7b3c19f097206ba38fc5650e3d04d6383871d0e3e1acc2e385a8825f04bc00681349ecb00bc7b1c5cf00ff0ac40f2407d80fe002403e4f6180aa01f23a0c03b07ad1cfe00387410e7d3d7e045846101693c6e0318f1a9ebb16043928f5b9d321f4a78dc4f11e353d662e183d49eaf0b8c0fc4f5580723d4e11c85cb03c53d4635484a29e9f1a9c261c4290c2112fe25f84c30a7d3d362f781f89e9717bc0fb4f498b82182a7a3c28306a53d162af847c9e8717b41fb4f4184f60be279fc03b02613cf61ad83a695fb0eac4798811813e231a3abc4a70a7d00162e4847107b9000600280010ead1fee40e87fa8e8f1d1c4084afb95fa2bec29f4f3b8ba200f41ec4f398fa21ea23abc1070eae145279bc4d50a293cd62f683f4910f12dc4434f3381da0d4a049c1a901253c06129824f06a51f1e40087c68ee7023c065476b9e021daa152c2a50b9e1adc373474d8ee616043a687dc9e4b3c943b54f31802605aa797c5fb07e93cb62fc81f89e5703ac0b54f29892a1622746c55d1d193c9e1bb81ba9e4b20c43e94f23824a044c00a4f21821e047c00a4f1f8b4e1b820ddc56303753c762af84ca9e3717dc1fc4f199e06160278bc5fb07f13bfe0d18efe9e2b17ec0fd4f138ab2125423c4efd83463bf2788c7a70eb320043ac47f5902e1fd2787c6b30dbd3bce2ac84788eaf3bcc3ab4f0d8e0e1c7a785c81f0f453c262fd81f89e0f1fd440b87a49e0b1d8c3ea477b904a1dea781c8230fa93c0641888209ddb068c7764eff8ace3bf61b681bc9df71ea43e887749df3159423f4ef78a2a3bd63d18ef3903e1f12747c5671d1d3a562cd8e950f413bb62b48eec9de31e8c40f87e89ddf06940d480ca9ddb0dec0de4eeb90061a22774c7871036209a773c5f10ce520be41788310f05184e2ce86fc8c2318442ce86129dcb16942d386729dc716742cf86729dc33a144154edf8be21bf2401c82f1062200a763c3631d8d3b7674c88209db70c0476cc34704c13b5e05581bc9dab112429f4ed38e0e0de432b87209da3014c03c800b01953b3e02d80ca9d9b1e5c3b1c8250ec51d5675f83a28e971d2c3aa4785904a1e12765c0ad03b6090a764c0f90d821332763c5550c5a1c4a762c27b1d8708541b883529d83067c2aa81ae9d7f208c3cb4ebd86e604641d44ebb837a06e41b981309d7315543884eb7824206723bbc1a502a6073a33dc5cd07b519e640e877681a319e42d1867a819f033c00780d09d6b20ec3efc3a30f3b1d343ce473d8e7a1f7c2cd4eb19d621c92759c15703353ac641b8781900e1e02757c3930e613ab607580149d5706940e84ea9892a287a753c4a709993a963448713100a208e41288229d4706841c183a7038e3a863ca8e9f90621daa74ec8390ee31f6c3b84e9b8e9e3a66418882e9d2f166c3f38e95903a1f7a749c3a71d2320bc41887949d1f068c0578e8d86ee06f2745c57112913a261c08e8786b2067c1d3809b0f3606c4742c74b0ecd3a0e0708e818ec620943a843ab813602744be41bb8346046c0dd43a9834606ea196c3ab065a0ea273fc19f0a920d640d74e7d834215c41c181c49cf7111c23b4e779cee294a73cc30d06fe0ea273bc4871465) (ReplayFast.packedGroup 6 0x42e629684caa16f3b8c7c3468d8bd216fc346860aa16b159c7e84b5389be353a041c4551efd01266718d73010601245a94d838d223e1a693c4b7077d01266bd8a1b07f63e6c3d987c71a4e01242168cbd00561f9400880551a76423c85a85170a2206040bd84b3096a35d468a81310566360a85ac4911b0e1a945334103847e3f4a024c3fb085a05dc7cd87b70ef21ecc3ae85e70092429c68a8191031635d469d908f0592040a853c7b30f8e1ebc7858027096e146424483be9fe716fc3054d27886635da5a9ca1b010610b46bc4945877209d233cc945027227aa041cd731436020c21b90a7216a35f433c8a1b07f635ec0188cbd00ea35e40078f9b1fe63e0c6bf87e701091cee25983dd0b92173469384b91c2119e60c78146859f16b43024147a11e293a081c14703d902162d586870c09020e6b98ce3216a01646bd90b70106021205fc2b3099102163f28cbc8107286c0c781911afa05dc1fd85dd009234ec5a98d15004e1e7c25b80e90f421e9c39d86790eb21f1c0428083017e410c08182cf03d942de50d84271aed42d66be82051ae91e8e3d1879ea167155c26550b18ab211da857c11501ed41160119044a15b16e41e150ab866a0c02854c5c307b1429e2ee85e71c09420e2f5860e9fa30db41d44a1ba1163f448418d3b143635e2847d08f1af1429613e80f6a147170c3ed50a1934e050c4cb509f80ae01e284ec5eb2081426e14080f69fa3422c7e88d7aa133159c0dc5097899614d423c50958a5e1622849c0571d75286e26f8a1aa12315ec0e6508f89be34ea846c4c70cf5422e02c83f2a11301647a150878892024a76dc3971db5421622b83c0a10735ec840802b197b338c06b8cbca103015403c507f9d3e071282dc5db07c5411622b8f7ea05f17241ec4fd1880a35e27dfc6a50c2109b6349826c9f3f3b948314f7b87323d9e2bd8eaa9daf15740dc4ebb84ae20962fa81f6800f1d64003481d8bf60fda119c5c70465206e0bd902e903315247b3481783463aea33ac5f10ce9201e2f0866c90030d947df47e5805601d23f1c05300e91f6e2f490448fb30e7c7e847d181da3e7a3e7c7071ef506be0cf81ae838706840e141c78342071a3e6c5671dad06c60cf81b08357067c0d541ad833e06b20e4c1a1039107160d081c48f3f105482d47698f3e1da23c9c7db0fb11d263c98748888b1f4422247458fa21d123e4c7d10f911ed63e887b48f7b201c3de4753900e1d4a3c3c81b0f0d1d0e41287428667209419947bb904a1eea3dfc80110311ee640b87be8e77207439d459b8fca166a3c6c7e30b3514863e785208e871f3429044458f721112199c78d0665001e3a180068e771cec00347458e8a001a3a4c749000d40f60d1903ca0fb17cc1f8503f809640fa80fc40b203d3e6e0288f9a8173069405c471f8e0e1c7a7abc0611ead3a360d18e8c81ef069c07b46bf8e121afa0dbc1a3036d06e60d181b8837f068c0df46238e16188a38ec7070e3907360d281cc83a706940e941cb834a072a390c7070e413ae61b38eb885eb018417a4ffd80c23ff2813c05d204d3c560328f149da71594769507b88da0f623c8c34706820be226dc4a709e513660a5801485a3015c12a81f6859f0d7c16782d106661e443cf87cf0a2a146426d84d90a92148283cc05907f141de3408604a0b7009c82d5075802602c2839c5f307e941c630d8658a04b1724812506f865641b61398ec304e93b1602a80748f1f0e5c76247678ece0ccc3ed878ea0d7015c80747798f261de2834c3b90655419e29284f2a0cb0b5c1a950638be21bea7aec56f1eb93cb603a800b01990bd617a8f2c8e7f1cfc3d7475f8ebe0512830c2e520bf17e40fa505d83f207dc16b8f008f8320943e0505b8b5e3fa282ccecd0741415e11f8274a0ab09547d74f1780ca3c5a7dbc0ef0a7d19d633a86fa898b13147db505386ea0d4a0fdc06105ea07ea803c5c7200d0f9626f83e4a0a30b8c784504f811614fa826c05f07f1403e2fc900ea047187429f481f83221f0a3fec4ed20451f86336859b0ffa207c3f0504b8abe1332824c5ed208f01641fa48158bbe185c37a871b10294116348860c8fe7207c3f948318b7212ec36647ff902e1ffa3c5c8310f160cca808c5ed2021410e074817b096e009c08350418d661bea81fc5e107c5051e06181468f8700b403b47ad8f5a20743e185148f9717b421683f489a7062c03d44cf899e1494269475f8ebe1e4c3e5503d8ac606e233bc59f0ced40ee2e090398bd6182a81bc535206b14bc2795033805601e2818c5ef202f10cc80b502f804e12dc07483c3028a1e843adc81d0eb5409601b9024a05b0acc195502b85560a7c1a947a38f4612dc40f87c50a3140a630b86389d2b185c74a502784aa3d2a812c47507b111ce23984650a7d40462e19010a047139c29f502182b6066a80fc0451ff5407635b8352a0371c54398500b85d60bc41a9471b903e1f842cd42338cb2197438d82328f5316fc2f5900a8e8f1d1c3d44813903a204a80cc5ed084a405e2e1860ea02b186c32e50139d5e0d4a808c4250c11403e17281f8a01b17bc2df900b8d36182a804cfef0cb1401e35987150dbd40163b1876ca007007427d50018bde3ffe352860a9ffb17bc7ab4ffb8bc613741f24ff9847608c41a94ff79e161eba7f8c7b51fe218127fac52f08ed)) (q (ReplayFast.packedGroup 6 0x13743d68ffaa1ab17ec03290d4a41b0ac40f040a1814206c2323c63b0c8e16a2905c5c90b8e13228c5c547231548262b1808f010e14fc19e81bca40f15248af52059dda00cc8e5520382be059400a5201892e192c2b284a7078e478c2648e7b1ee147fe2b7819f0a921d0a36cc4a709951b4e36986d90b5147f603580e4a3f70e642be8167039d47e62d2859d0dc947de22084390bda0fe28fac54923c147ce1cc8153039547c62be8155039947be2be8155039d47b61cc8163039547ae325847ea3d315248f091e79e0a16028f2c06d01c9478e30383e9086d0cbe05581be845b14d429784f6845308b41978228a3c30d8c04d81b0a3bf0dec38e41c9871e07228cdc5692335472e2b491caa3bb3f8c15d51db82320b028cec357233931ce6398e09040e37ca8ecc5cf03cd47362b491cca3af046c81e51af86e646ba8eac4b51449474e08d84caa3a305640cd51cf8aba3af28e6c11923970dec1d451c986f63bb4237871ea38f3a4439151ad8ab646b28e2c2131001470e25780f6a3830e4c13751bf805a01e28dec36f0e5644d28ddc36f1e1946e61b4831f077546de02e81f2a36b199c8d9c38f0aee1c928d8c11d002946be08c81b6a253171c894865ca35b1cac78651ab8aa21c4a8d4c0ef0d7212c28d3c6bb2255072674e81c8a34b01840f9477d86ba09e418381d7052a1df411651a38aae454a8d0c36d0775467e2e785cb0e414676109822aa3370dec7864f6f8aa23dba8b1c6451ebe458a8ccc37b03751df63c3877c9dd31b1c77451978af2163280ac5c7202946560f78eb08c93192431e85a8a3270e14391480586223e12344c3610d8e1c4222ec7bb0d12147c22e8804a2fb0de48be43a386220e8a8c8c6670e49463e2e483daa31b1d54388518b8746462675f8712a30f157474683a90066028c08580149dd30d847748710a2fb156c8be51858bea07d28c1c55d0751460638d87aea2ff12ac07b517d8e4e3baa8bdc5cb03c945e67768569047e3c328bbc119057d45d625384f4a2e7425423e517182420afa8b7c6670f7545b624f858e9dd7193478647bb9dd61c9222ec7bb08b945ae2bd8776a2d30e3c39191679d3a071a8b2c5f707e1458e7be86e4a2c31bcc533515f81f606ba774cee90531457609383a8a2b718d448351598aba3f428abc6f30e45455629684c8a2a715e42c551518bde07d28a7c5f7208d45362e781e0a297113429f47bd90521ef422e5149899a13248a3c03b205d45162e386e12287169c32c51418072077a89fc1370dd60bea89ec5c503c144ee2ae8efca27315740de513780c60fca89ac391063a0eea7bbc09f0186071c7bb876f8ea61dba899c39720ca0982898c18b1c8d44be2e2912d805e078a03dd089085a056c03d5089885a42220dac0330266068c0da853e9d5b016c75650538dca1b7c13d9052a25703b4143468f8d1e1832856c4bb2159097e02e825ea253169c372401b8036105c7f4512787620d4a892c4291e693fde7fb8f9aa21f174488751238b8a360a885c039221544862be8eaa8d6f1adc14350d58ba200f486a511f83ee1e3c0fc511d8072173c15c81e4a23700dc1eb51198ba200f41ee51178b4e167c372511587660d4a889c25504dd444607582af0261443e01e83daa21b170c217907aa11b00ec846507b806e41ea87ac5c321e9442e2e29109855e079279ac0631e69441e2de83c0a1f717b487d50858b7a4212882c6a7085e1832881c6a70c2144062238622a1ff17b430650fd84f60bea7f2c5ed084a3f9287dc429058943e687b905d0b3a07940f1829d045e3c041a982dd03e543de11a82a903bd43d621283d8a1e717ec0fb50f1845e0d4a877c05700f543b62e781e4a1d709ec1cb82faa1d3148c27b50e78b3a078a872c1211d4d438e0a780f6a1c301540c7807aa1bf00bc02b90d6a1bb17140f150db8aae132c86cc52d0b11435e2f785c521ab07e40fb81e50f1e078a869c5d103c94346018843100f1433e2e881e2a19b08dc0f150cb82f643261f284df0f591cfe0748081003e1cfa863c055031e01d239fc73f07c9431601781dea1871d243db83e6a183015c03a50bf80b21f2a693c031086601e2671c11906e6159c1d44481832201d223dc47b0a4e1202412c0271a4d097e12f88248093012467150bd8b5e3bc482243e5809e0f92853c6ad09f61bd43df87a69aa3137c6a84d7784f60aea69dc5f903ed345610e85a8997b0da415e4a1b8fd218123f6cff107c51cee7fb903e828f1c5c3314145898e0f72024c14507be286c39d80491af6015c1fd8cbd1d761f946c08177207e429c68a818b028d1cee39d8a1b1aee10cc6be473b828a012c6bd83df0092015c50d83fb0bfe176c21b83e300621ecc7c187c70fce02143f6906b197a01d46bf8d8508ea05dc0c884dd0e7614523f6c5db00960f8c7c187e7010a1ecc3e3803100ae32f403a8d7f08ea08fc05b81770b920f7408d84b3032e145417a84dd1b091d6e2d18658828b012402b8a1b07f635ec65e8b5516ae35e475d87e5085a109c2fd8f091b0205dc6be8d7703ee0b1c2eb86850b5e091412786050fd21f9c3f587ed1e161fec3dc87c70f3e19b468a8617031635fc69d823f008e05142498517089e138405b8d850366402a0a2c4890b5e1fa43f38f0b0eb63dfc1de800309fe0512778cef10c0942ee456850514cd) (ReplayFast.packedGroup 6 0x1bd480884dd152504fe2998539034a3cac0b7806309e5010e306869b067614ac1a4853914f2010c0648a8301a60b0c55184cd09720a4c4e740d38c1a16fc81c8aa70a6614e47f28a9309e6137452740c9807a3d4a021c60d0d3614ac29c84cb151e010c30685bf0c16169436f87151555010e021860d14f212dc0138a870d3616fc55185b909f61e843d3880f20722a9c2f286ad10621b2439e82930e1a18545848a82808718341fd83ff11462a4a003cb710c1a069c0d28a8b019207542e58f53047200e49068009002e078414480070086484454d8a79154616bc20a8fe9096e1e9c3ac87c7101e410c4188a7d0d5a2a9c173816b02ea05dc79b404396da081c5ac400796e203242e5823903c20a24545920d1ea600f401c8017001200d40ea860d0a6614e455e80d3201e13dc00387ab00862bd456c8aff15d2108409f90028f572d0459c8b05169a29cc5a44749901e1b32021c04309c2303c5f08b2b0b5e006c09fcf112085010e02180d515a9010e02184cf034a29dc58f8b27162e2acc21085d9200612d485380810f56253409f874894ef03545658ad1158229ce210900313331ab43a34007802e484453c8a7314fa29dc82180e90102011c00340c98192183453f40c98c1a2c0c55780c90012017457080d513322b2a064c60d16062abc0d180c915c2035406c8acb17f608fc23780b6957b069c2998539034a018417a82e320a213cc0ba4aaf841a2d52545c60d155e2a2c56d8b1095172a2c56f8a9a955f18345768f53047200d455786a1222629fc5728abd01aa2b2a55ec20f01aa2af2557caed01a62aba576caed15362a1c1028a8a95cb2bd41078ae4965f2cbc5418a8703fa2a2a4a2c69f128926660d181a913312c365d781ff172d2c0e5868b0315351d1e3a3883095c32bd41068ae0961308e432d4aed95da2c22597cb2f0412080c5c14b2f973607fc5c34b11977e08345c34adb841e2b6a586cb0d175207fc5c84b0d840e08345c14b09977e081c5cd4b03950e08045414aed841e080c5d44adf8416083c5414adb953608245c84ab582b6065a064c1a9034a095406449c5831601d24ccc23f016118f62e5824103c5183631e860d201a2d62306c60d16ba07f44cc49a78bd6405a31ec60d16ba2db410589988c1b14cc29c860d02ee06440c7863d134e403c91184f7201a271440e8bcf165e2d945848b6116f6013c90d49a78c7a18344d38b8d138b01cc90a463d8c1a063c038805300ae016431e89a7973e26663ba8b548c7b14cc29c84f5069a0d0c1a485bf0d1a420c13083010c7a2d644d38aed17ea2fbc12382d309c226624d3cb75034a228458184df05a627aa450c2472142247231ec533069a0d0c130853909ea2b6c5998b3d168a2d3426e8247134d18363ba860d034e0694597805502da05ac17382e316aa2e7c34d863c8eeb00bc7a9463d8c2214cc29c842d09e5183656f8017006200bc015802d1142167c2d189c5044618f43218641156a2d545b085bd16222da422b8b0d03b21dd479c9107208a0fec3068b6c961b2c241448293228a2de24e2cadf005600b401780311622489c29e852b08f2197c19d83490a722ad45aa8b6116122da422b8b7f0e2a0b0c26889c516f1228656f802b1142489c29e80310a5600ac0168b1108f200bc19d8349161a2e2a588cbd500f92c361dc865f06561c5416148a38d3616fc87f48a195be00b401885330a562c3445182690772162c450807c914701f4015802d005e00c49138b1111432c245b0852b0a72132c5d1842b096e05ec5b488a309222282588d2270a7a0cec1a48f1316212c3656f802d005600bc018800917d2489c5864be980fa06a40d2826301922e8c215842d21e60fa45cf8048961b2c341394bd588562e8e2998539026e13d429584cb16ca2d849208b08961b2b7c016802f006204dc1a18349065207c418085f70bd62c32588cba30b8e3e52586cb0d16212e8e19d83490cb23e54369832a95bf2b7c03a4b8b867614ac32f865d0b8e1c7256fc7e31716015c7a9834d06862e8c34d868d04c209bc11f8ade97472d545cfcb5904022db25c6c69b0c212e2e90b807d00ea10d42158057017e2c447a98b0d8a7214ac2658533026e13d45868b8b24822fa41008b8c97172e2c1008bd4961b2c7c1008b0c962314e429584cb0a6604dc27a8ba3173e2c44920c4df096e05ec44f523f8d4e127a91ec40307c548ee130826ea47300ac059523784b6033a91ac53d034614ac0d480b7016200dc23b52338bda182a069c25501a548860d381a92441271614984bb138901fe03f81e524630abc266522d8aee071a069c1a9034a01740695227a44e1a849168a7f245f014c777522d96d2036c55a522b8aaa0d9c38952299d420e92913c6a115bf2da456f80d715692bc603290f2958f1dfc3cc4aaf955e2b1c06a80d7152d2b1e53980d9158d2abe53b8aaf01b62bc2912c007020d2f3e5e7841524492f3e5e7840917a948961ff8be8a42f17240188431242d488e0d381a900620052910c02f0029487e5ed8b23178a42b49068c1a96472e5c5e2910b164548762f7860aa43712dc3d64f1f9e3e196a90cc5e90ce502fe0d381a30a5614e409680bf0255485e23583d8a42b069c0d48014a427116c20c83c0a423484401e803115054846547802f1715483e1c183a48f9f15841ba87ce8f5b))) (q (q (ReplayFast.packedGroup 6 0x153c07e525b8fca00ac92d529d8ad23bb411f87208fd71fd43f5529b8a9e0d6407ec0fd035d4a661008d88a52f055c8ca5295872a0eea949c33f07754a4600781f2a4db17ac93686fc835b02740d6528f8a5e028c049528d86ce2532945c3671d8148461c78577242246ca944c52916b94a1e13d82f6a4cb02549325285839e016c755528380ea1f9401681b6a503208493fce99155505ae02a816aa4a7494c6414b918ac62e4293ecbcd182649ee1078aac9fc317e402e81f69d8b3f847625279896214fa93bca731d02037293ac575071e2aac0a192109d3b0e2c74e5273a4e608241018d72a4e731640fe8c56a4e349c4102820318c549c66c8820f18b149be5568203176d49b62d0860aa4d70a8c1a94f2d80a63cb2934ce1f190608246fb5267841635ca932ce8514e5498e02a8170a4c300340b8525f80ae34ea92ec05703f1496e00780b29d3b199c7dc8e9d2365496625c8710975f2ebc41652578ae62d225f0c56317c1495600481f2a0bf417c78a81f300c213e2929cc77040232aa928c35b0e21493e41a8b80a49b1e5419641aba0b206aa925c3fb0c09492639b8da6a4770d6491d524782aa065a922c1210581490e18d8ab4a4832b1c8ce523da28a253291dd059129948d636d8bee977f2efc0704e83813a3a0a751c0c31d4548ce1a082428e3f192c38f522786b22532912c52509e9487e029805b0329486e10d8352821305641f584f8820b04240018104a4233a740e2513f955e44fc0e2520d8a4a14d423f520996fe2e043c751fd9dc229ca7dcc5771f7147ae3a580e289b3054426c51df80a601e2842c0af210946b68a28ec0a357052c8bf5191833a42040cb518b8716071a8c3c1a704fa3b0a8bcc55506ce45bc0d750cd818e43328bbc0c307162f128b7cee11d7145a63bf87649f5b3eb40048faaa2bf3aac0438f36a2bb01840fb51578dbe0afa783cf070c71451676683a6a263157c5fa51079d420e9a882c3c708f543fe1608ae9099d43ce75081c68cef167433b50cf868e0ce415e50cd818a00523a3c747161942b615e82bf214f00e40f14b978abe0f1c5cb84c8a1430d942aa8b8b1dc21c4a842c567037d41e6047808708f141de0908bee8e971d2c3cd50558a5614f491a847ca0930ea480481bca08734541a95017806a4372804c0330169400e0de83a900663eaa7f4cecd06593f9613f83529f73030c0e34f958286070a7bbcb79058508661a982190b513d569148f729e6f073c755805b01993c661b8829d21e13c4601b83dc9ddf004c0b84ec78d7216a260fc4a11ba1306e2209079086d303e02b81f297eb0f1c23b4bef878e133a5f4c29d06a52f8609381be957b158c55e4bdb895213225eac21922012f3e1bf8754978b15d40e34bbf81763aaa400c35b1ede20044168331175f1e741d34ba987320d4a5d1c03521992c161b98b04973f050c5cdc57503892e5e29a847697230dc409380af037d2e3631591aa971715548f04b879d8e155477091e097070c5c1964b79868e090a5bac243042a09ca5b8c11906e606fa5aec373075119c604f91fc8cdf19bc33885a896b30e2c7bb4107871a45ba012c025020d221e21088868c2b105c30a413f8d3e04fa5aac1a324112d361ad918a8f4710543d14b49871a4642409c5d710252d16022923c9683129c8e94b3d8aca47aa59cc57722d12cce1b99176965f0de48bc4b2b86be457a593c5c32209008601090849647009c7f440a186c60282557c577155d2aae1c48aaa94e70d9c5394b1f80ba4152418c05910612c5e01491068d1315343444b11882e400a586c02721592c2602a9130960b158c8ae4aff872a3d9a387c7550e1d1f360d187cc95eb0db40dd42418b96090235bc2a70d6d05162e6814495d300f48674ae586de46b2570c56923bd2076032881c95bf00f47dc4ad9871e3a7c74c8ad895b70e548f74ad98aee2abc0e286eb026e13da56ac545090e1602050c55301412b462bd858a9597154c1d28ecd01412b060de920501692af61d481bd010e3c8a559c125037d2abe1c78722955715cc8ab4aa786ae0e82551c5771d3e3a640e282cd0e4525362a9894c95270ddc8c34a8f86160cb2545c37303752a1e040801f24492a0e2ba813b038929f62bd872d0b1929e67ad872294ef054c1cc82f694e715540d849eb807613148c749998cae1c7a4a6c09d0361228e3798a28848300d412081e688e3118c238853e820f12e414981068d6f03b435b48878b5e3bc48014831885640ca0a2c03b0289204e2d590768f5710cc82447a980aa03ac0c58170827b04ec09e892c8d93171c804463d80120fd230ac185110d17962d783c08b77108c173433b9e321c4a173c46b1e75010e01a863c800f2dc40218006827f1c5405fc3b90e61010e021900d017e034e5aa81ff16b102fe3d480bf0cca403411c8f5300121a6c1a683431dde48ea05fc68d201a010c2df8baf161a307c0ff82031ea608e40648bc51646005c0f08bdb241a0a2420b8c1b1332487a021c69b0b7e4874306804314fa2a1c34d85bf0a660d0c1a48539207213dc1808aa705a613844f540438c1a2a1c02180bf1eaa2cba05fc69b0b7e069c2998539034a40e40c6813f01a602fc004816d246613ca069c2c70c1a16fc81c8aa70bca442c54181a7034600ec069812d02562a8c25982890b761ab436688091026) (ReplayFast.packedGroup 6 0xbd427953b9841a07fc712421f843e188a9dbc5dd110d3dde7bb83d6a76b0d647b553b386ea1c829b5d36b10714ec653c8580a75f0cfc19a82bca75b15bc1c28f6aa757004c00680b4a75315a439053a7870a3d7213ec00d04fa04549654be186e62f82857c4ab215d2ea60d28ba8a74b193497353a386b206c29d0c35b25554e7e2e58660a1c712bc871539d82b64a1a9cdcf3b07aa1d042e682c0958315a4776808715814e6678782bc9fdf171c7f78660a72f17042e282bca72b170c1ed53938de6282a9c8c35906ae231a9c7c385175d23b62a485450a8623b27bbc03d1eed4e364a784ff12a52b2e1b18acaa717159423b527984fa0d2c13f9278a713132c26686dd07b14e1e464920e9167027445950af84fa42ba871c27d21c54e161c183a6a707151c2a4854511e9222644485050a1e28a2532ca651ae90ae657484cb057213224fbc48913ed08661b88218a7031b5426649018a8e15242a18900a6ff27fc4b780a111c54df61ac835b12114dee3b180a0a6f3051415e53778b920f52788c5c91e2147761b891dc91930d641ab835b119132be657937719860354630537781ae0364613535f80b23c9601780789c333c940e24caf99ce32bc06d8c2e9bf7027c04d88b898e300bc8ef4be985522fa2637c18b039d31b66388ded18de08041068c6c9bdb31c4107820518d931be63782071bd931c66388dfb03fa08246364dfb9c3207fc6454c719bf637c41018c709eef0dc401b803b1eed22969af88a909fe22929bac34706720b0a9b0d36114154dc613e9370a6e7142c2878a24a6e3043407b536f82aa13d29b6c5470a8a250a50cc48d14314dae3c98580a3b716942ce86de9fc73f8c8ed4baf86b62ebc928536990a6142c4a75367941214244fc53659102142c5045363a452071a4cfc48d0912267a9b0c4ff1411222645485031111455e15f86b3256e455a9afc5050a16296250bc48d0912285a8f5d1eb06594d762828a0a9ddf003c777535b80220024099535981423b3495c501595c240548cd535782ae07bc17e53559f9a45040db535385d63c029a8c5cf0dc12d062b18b40a69f158c0de534d80b605b29a5c0a9022e06da381c2ed0e054b0602992c101954b0e00592c2a693002c00480caa68f00bc03a4ec79d8e14fa9a2c1fd1af51c0e0788702a68707cc607806103254d062e386e6a667159c08b93329f0b0d6c18286891d7e3e1299fc14305a94cf60ac8053033542161bb90849567158c1bb80a915654cee04e8e8112994ce61008ca09f730e347dc53378afa3fb299ad1c107754cce05581b89f130d6c38942998eda03e414c47858bee3e22199c76d04260d7419942998f0a0a62998c00b002604c2145d1cb240a04c2113c77b06660a2c11350719dc641c24ccc37913312cae1898fe916554c0e1bc83529d834c0c76053278abe11fc993847ca65f1734372532d8b961962995c0a704854ca6009801101994c9e1e384a2a64b3c747d984cc971b0d9c5c65323806604aa990c6bd095e0a1a14bc279052d4b361c292cca63f10ac03b531da3de1bfa98dc013001a02ca91ec35924794c669808ee10d114c5e189905916551f7e63e87dea62b0a0417d53119d3e3a6491691b301764c42989c4a119854c463328260a61f1acc37e530d816e033c657530b8bda16a20b3c39902cd4c1635991f90df93c7e7508b9e98fb0d9c98242d587121bcc16a8aaa94ef171c78f4331a3e6054c63e8a76849b17140f24249849a0cc412453098b82182c2d286e0a20b125c8825307a59e14d47ba53058ec6208c76082911d714c0e1498eb8a6030d7c2a78101035d4bfe2aa81011dd14bf6016812a971b4a347708b8c973f0e1c5cf52fb8b3a1b8297cc14b050d4bde0788286a1a700f486952f58b821b823c5c2110f154bce006801100e94ab621584f4a5334abc39b4a65a532367a4f8c9f10de62992367c46d1b311b2e95687948b271b3c2c986ca99ff05d40ca4cd199a2322406a8cfea5e30d5c1135261a5d6498405a52ef8bea19ca976c00902594ad61ba92b50e414bae007800901694ba62bb838f03894b9e1ba86db0ac21c82551c38f15454b96015909ea45b0e3c916412987a604a478e44d18abe11fc29a84d0a5c74b2c01782baa5c30fec58b52df8b4a182a96ec2670e5d320e1028c82a5b70fa421f52d98436029484352d786fe0e8296ac5c50b820b02969d12f05814b4625392cf878e3c72380c5f90e014b3675a8724a2cf46cc1c7857722cd4b2e15d92b703c53e860298fa0a593172c32d52c7894e157c1e384c8a58b168c32d416382c6057400a4fe58e123f9262cc5f503f11d5e2af875698af318c62c820118ad4b0e00480cca583002c03a52bf8fca00ac00780b0a483490495c52bd8d66184c36f52bb895e14fa95cc357074d44fe2bb838f1d3e3a6489f52b78576173c15f4ba984f62ea295ac2bd0b9642b2959c0951dfd1dbe29784f481bb1dbc06e52b1805a04b2957c5650c961c82956ce99155d45a68b4822aa5570e141d34fb5806e3ed2954c57d03a54a9e75f8eb8a54b115458b52a3872a3aaa93bc55f08ed059e2be816703a545be8b78b8a9fc3026c93b4c7d9fc20bea636cc7918da082c63e52a18a6e14a4265529f81b630d2938d27118b636241038d9e88bb122c1c6866708b937366e684b51b553a0674080e481fb)) (q (ReplayFast.packedGroup 6 0x40fc30b87e90fe614440c582bf03ca077c2ce8223046e0b4431c8ab108b62baa288c34506960bec56e8255181d05262ed840d0bf20bd40a483e521260b445a3903f15b905262fc925d058e14dc1ef853105ea13d483586eb0bb6120c20687070f5e1ecc3da8f0b0eba1f1c3f786050a22013c52d8601096a13ec001814894b7176c3408a5b096a424c5ee4a5ba86a2d7a288c2f516861a048498b468293137c2888a5b0292151c9f24b438d422d0aa1ac181219150ce38386a90e5d50c634a92eea85f50042ed8ff0a85b00bc157819125e604c2a15c40d0c0950a63f488128b77173c2dd5411974208145dc540d846e11fa3f6caf917b2012c2d787eca5df1c2c977510980724422a05cea90e5d4606356873c984b2f0c1078a9e9847081c5d94c158e161c242d446998b8a1a84353860b0bd616ec34c889e964b1374533489f8a6e14a4264853107be13cc60b8bd915e6377a34cc5370a5217142dd84c90d321a843538f870c1617ac59285d50c2e227c5ef8be30b66407c3569180913f1714353860b0bd6175490e8b451766227c885820317912d1658887a11f062d1244fc53107be14dc27980690e0e308c6128b2909ba1cc425b8185113e0ee40ce4b25881a2f7460a8c21003a16d480f87af1e1613ec5918c1d223a2c92918c66714391a6634c8b3f886a440a34cc5c507be14c4294853715221a9c34c8aa50c1617ac26484f315522bce25a88a189ba296234cc5c50b771c24383911d25421b7a206c8a107f6103479d85bb2821103620683fb15e62ba430882370d312bce579840c8d1f17a43474af388ee14ec29486a1202e11fa23bc53b0a5211e402184768d3314ec2948af315d211e434c847e95e714ec294864f0d4e11f2206cb6f0b7622845b3840d150122862dd802f114209348698af328162faa579c5bb1142434c017824d15e610045b74af3a8162f5a450c3452852014c298805503a6015c2dd83fb069e0d2c29b923128565084a0685c521061f6c18084fd04c250b41fe8af3174e2cfc4508c00a85b0d3c1a282610a62074c5d08aeb167622845ee5421a84e3ceaa06d40d284150ae91885bb285617142e8940d17d550ae2dd942900a62bbc9188be7005e078c11b80d7158948c62dd942d246250ac5f55231a85216ec02b8ba5040a48c2a16c409285948c62dd83fb0a5214dca05940f221e3d94918542d96de50ae1fd9102a85300bc1fd8078a8432f5c1fe8bfc8b770feca10935f0b75509e29d852901924fac23e542188424c2ca108bd70ba24ef45d583fb221e3cec869942728523032a13c2b1284d50a629b86c120960abca13c20317811fde366873d10111d263fb86ad0e91509630b86810c7118063508bd88b774c2c54e860128422a442e893bd151250142f98aa10a6214a4385853b06a21e1455485d507f600f49858a9d08362a642dd9425153e1fd430b878d0d5a2a947b1820515195096a0285f315423cec2278ae904464c2c54e85bb153e504c8145421882a5082a11c6a1153d1de63548aac83db1de40f65421a616105c54e83fb26bd4c2e2e2930aa83f1c2c2f986950ce5020e00e8082a77b1c2c38493bca83b2a9426491d4a8371c242fc86faa22300e488854178e121c1ca0b541980be0332a0bc2b126a107262bb81c8a6171c2c384930aa59300d411b8faa8d431a8496452138b5e16ac5f28bd90d3e4b2200cc0190b56484aa0ac45b07812ede3498bb6a5931c2c38392c8a8271c2c383867f0d022a7c964c23925915046a088a9108162f42a08c3ff082e2a52a07c40917755036a06840708222f42a06cbe708022f4aa05c409082a2f42a04cbbb00a22e7241ac5891069501e2ce86faa80b1c2c38485d10b51500e2d984b508aa0ef2a00c5af0b5a2f7a9ffd10f092a4462905c36f24154f5e2ab93d69e4b015c79246f58b9a3a9a19dc4870c560cea0dbc36d036d178e26e85e30de94ff6151912aa7f7171411c81e084db0ee413653f9855e3f326b9cc57041a081c6b94f5d8cce3d729fbc3830ae23daa9fac3650c5a0cea9f9c79710331d8c41188191d714fc62bd8395039d49a619582fa89a7015401684d2988706240c38c4298ef49a410181fd18ed3ce679c87f8a7df111c23e53ed80a601da9f5c23715d1405e11b90169f33179c7cc4e499af63924696c2931a5936266ba8d8903fe316a0ecc02903b14fa68a28e7ea38f0e142b991c727414dae9b59192a7cf07f463d53e58ae216047ad8aaea7c714d429384c8a7c315e48ba53df8a5a161a9eed3bf20653ce679c83c4a76315bc9d853db8abe1322976c01125d94f661b493af07754f5e264852d0b151c3e1aa862d0e1d482e395871c9d4f155c7535023a41619643859022a2e309ec18d9170a7ab0d6c316918925711c7e1b787290e3d4f4e2f683f0a20318fc88053d186be06ba94ec379253906b62a981aca46b048491a51d38ac6474a7cac3871f2946ae08791aaa79f155c56852898b824872903c35f240d1cfe025873e8677151c19d4be983460abc9448be8932b0e244ca53c986b24f224c5c8650a0a262a9e6c2bd211a0aea9e5c3650e2124a655589289147228c4ef53c9a0b206c2871c10d21c54f1e2e683dca78b3b847b753c387062a0a9e0c0611c8d462e061918a87ef018c1fb53bf801e00240584e199c3216029dec5fb0b513c4623a8f10a777) (ReplayFast.packedGroup 6 0x116e00c8be726162ff42e793bd282e2e9c1028bbc85a700645f3930b17fa11dc20682d31592165c22d8bfe8dcf083c1028a9921262e9a2cbc70b0e0e4e7a22dcbd30e0e116c5228bd30b5e0b3478587e91026300422d8c0712fa18b43498a4285a700645f3930b17fa2f4c23b840d008600d47e68bff03c60a242e78c0305a60abc58e84bb161a165c3d3880f0b261a66315862d12f90b4e00c8be726162ff423b82d28cb3189c39e45978b5e2c343a38f0b0b2e286a169c03503c63f3419e834b177a4adc1078a9905a605221dfcf0705990b4611b8ac880330b4400c8b6a85a31c2c16883bf0bd21a4433943bf85a21b9c1df845508ae196433f801908ee103430a8c09159e2e8c96485cf15f250bc3304659803211dc1e08acf1dc62e8a1dfc2d10dce006423b83bf0cb20f0460492ef175616d42068ee31f362e8c3d78acd1e160b3232cc019077e11dc51882d1077e4bbc00c847707821c1c3438bad1832081405f8bc2877f0b4434983bf0cfe0b44373801908ee0f7c206870b0876304c32c870525922aec103869914e91c161a7834515c62ac4102823715ce3f345f480b68cb316bc2ed8ff10cc10efe33f82d10d26304c373840d077d10ee12b85f50cf90efe2ed90bc85a32ddc00c86e708ee0efc168875d078230243428a31003211dc37383df077e0b44206875d078230243428a1d087614a422b8acf006a08dc0a481df1d7a02da1e0c70b0e0e4cb2168c01908ee185433f801908ee1b9c1ef83bf081a1c1c35582d10b3a2e8c1e08c09159e115c8228a130f4a10ec3dc802f0926078c2bf82690e650f06373801908ee0f7c20683c085a31b9c00c847707be103416883c188aa10dc50942d18dce006423b83df081a30241e08acf08ae411450987a108763e0c3308f9b15f20b445d643c18cfe178400c8477081a00d411b8fab0fd90efe38587090b8a16a42e2840d0e161c2438385ef0e0a19643ae8bad1f361ebc7858ba3159e008c22b83bf078212cc2dc86df182d1d7622a868314611c162068607143d1b9e00c84770e161c1c3738bd70b8a1c145ec86590d2e2f92382c6e717ae00645e9870b0e0a19fc341921917b91c163738bd70b8a00645e98477081a1c2c384851108b21c12288ca310a22284a382cba315851b9e00c8bd308ee10342ed86e715d619843da87ef0c2a02145ec46158e161c1c30a46e78bb617fc00c83df081a1a64548843b008a081c82d8ba10f6a097c12a87ef17ba268433392130c091a660178053086e01e2330c04b20b518562e582390cc116ee2f485a88a23181c2d442d3823202da166c0232829052611b8fd280331a641ef840d0e121c1c0a4843d00322f5c54e8045059a173c88e92a116421b9c30a8185096e0ac40cc87ad1782304410182f517550b3634c801917ae05241ef843d081a14a429b84c923aa303200cc5db0292103400c8a91040e2e84a1886a117ba2f6440987e71f06407c1f28be305ea2cea00cc2cd0bb61a641ef8149087a1c2438382d30032173c88e82b125421b9a00cc6a10bb6052400c8c17168a2a7a00cc5370a52132434c814907be10f42ed80190a22308c5524511881a14ec2948707096a289c288862d0c5625cca068a148a2312d44438510803314dc29484c90d320f7c21e840d286200645508aa5282612d4288c7791445006629b8529099210342888c1d10261fa43f38f0b1f06006481f8ad3163e2c02288c40d23a90b4e54686a1040e30945ce82d31792221c33f868125de2f1a169c40d0a7614a42e7911d17464a8458a847f05a62afa166c69907be052421e840d0a7614a41078a9128461a8416685cf223a2e8c9508a7b08fe29d4169c4b708b62852166ca9107be10f42948537283905262dd81488003061c26e80010f59052634c8b6f0a6e14a4264802f081a176ca00814917be0b341f28b4b218e052420685db0a6e14a4264940117be0b341f28b4b005e2f241028bb305ea1a848498c172182144460e42cd881a1ebc3da8f0b0fde2c8c594942d179208145d986a12126305c4098c1c829314dc29484c907be14c40a482cd05a604dc26f84f50eba10342ed83e50f6a1fbc29b83df0a6204dc27a8709068a0d2c17b87050be21ecc1028bc710261a845e147b3973a2e8425a943485a70b340a494010a6e14a426482d30c032d6c1028b5e8bc72cd41028b3685a7176c017840d0e160b4c2f18b43285a2c1c3cf8f0b0fd21814409867f1dce2d1a2f1c02f218d0b4e8638b3a859b052429b852909920b3416984b509722cec58c9411031e4442169c149059a14c41ef853709e614a4264802f05a622848638b4e85a714c41ef853709e614a42648a5b14b2081426e8bb4859b14dc2ed8529099210341f287b30f7e0b3425a889e859b2f8c5d086ad05a6178a0a4d4010bb614dc29484c9081a052430083e50f661efc44f84b509722f8c58c86ad0bc60b1c166925d17721674884489f89be14c41ef853709e62962300c53107be14dc29484c928020524279802f0c02431c5a784dd0ebb1c1c5348a590d8e12d425c89d1055e2c62300c53107be14dc29484c928020524279840d0d42424c3ae889f0f6a1fbc409860094b714c41ef853709e62f2c5798bb88ebb14c41ef853709e614a4264802f0d42424c44f90c10a2218066108af317b91446a00802f081a0cf41a588130d02)))) (q (q (q (ReplayFast.packedGroup 6 0x2eaa0eec0190106108c217843121a60cf41a582bf02420774298853709e62a745f58c110312137445441dd8032020c1e38423086212cc10785310a6e13cc00c94050baa434c144870728462a945548a950b561ab426e86cd147a29a432c880881070064869833d06960afc090840d0e0e3cec03e808324fa1aa4a0540838032434c19e834b057e0484173807d096650142ea840d261617a42f58083151a2eec5e18bc71796185c80f87af179216cc382408386960d142f585ef05f2020c298853709e62a245548a95059613744ee40838bde17ac3ae8203008a2ed40c487ac80ff020c03f8019280a0efc0ee85f90a21077623b801903ba120c29885372842109c2798a4e8bb30d9c3aa922a8a2303245d68205178511de26a85d90a210efe1df81dd0032174429485371eca11da2ecc1dd0032109c845451180fe00640648bed09ba377a1dfc483077e006222dcbf109ba308215cc6ad1ff63e8c366408383ba01fc00c808308660ae221dc019084e4d7a15cc0c91811077603f801927d6032454f80db159d01fe0ee8483003250142e8840d0e161c24a1093eb284e01fc21985e914ea2a8422c86830a2101fe24185310a52162403f87070e5e116c529407f80322ba413484830c4a1c2c298852900fe10ec15c45bb8a6214a441a407f8032120ca13911900fe4fac5198459159a2aec1028abe83bb18942418019280a2ba4298852900d20774a1082690c0e10fc2f982b9906a1aaa0eec06909060064a029421284e446403f81dd0d0616ec21f85f3057116ee2f485ef178e080c5d841dd8032120ca1393eb0a6214a42c481dc80ff00642e8803d0a5214dc03f4477a212133222dc68718250efea13911885731a1c3418c0a83bb1c1c3978ad708b228c2041c483284200660ee8483003201a4350930b01061104797408381061a84985801903ba120c23b80d901b62bdc9648acc8107006404182071741020e0ee82b90d0e00642418477081a11540418f0b0fd2081c1078b9d282e02142eb85d917610ef6342860482931a0c8144019829200649858a95225e088c5e885c503ba120c23b840d0e1618545d18bed158a16d422a82cd0f4a1fd41de867f0d06116a1dec70b0e1240a42dd8bf0829300645b381490573077424184770c2a2dca0a4c149077e2dbc5b181dd00b2120c23b85290a6e11541de93bd0b9e132475d82b918390ef65bb81dd08aa1a1c2d583bd16b517665d985290a6e132425a8bb714710ef62ee82050e121c2c2f985a90b9e077420683bd1de23dfa1dec40d004e3bc420683bd096612d4594942d0e8d0efe0a481dd081a1c2c3848a9d15422a442f985a90b9e2a941df8481810a1fa47859402877f2a742ee8a8905a7019475d4149829207745488455090611dc519414996c610340ee84810b9e0b4c2eb83bf081a07742ec85370a52132422a85ab005e1a0c241847706961fcc7859029208a1e7c1118ad31652077c0a4942d166602da2ecc5d928051206169802f03c608dc01781e3044616ac0ee840d09022b0c22c859790261faca124481805e078c11185d70b5607742068455284a1fcc1dfc7e901090b4e01781dd0d06185c2068bd70b6a115416981e31746088c1df8acc85a7173c60681dd17ae115424184770a5214dc26482b9896a28ea0eec01903ba0ae4169848117d60b4454e44818b8a4c2c54a84350d1e165c5f842d3857207741698019081a12045e88beb0b6a171438d910b282e2c6c5f98b0d0f421de45fc86a30c151de62ea85e90bd62fc45fb861723011c6e00c8bbb0e36171460a475d97761c6e2f782031749120615c84808b271c1c35480be89034c2c5b742b98572077424085928dcf01544e2459380322d9c168941f1541120615c81dd003212045f880192862081c5d2448185720774a0f8b768573077424082b90bae0b4c34085930dce3c2c38d820f0e8f2ee45e4879f223a2c5238dc1dd05a6120434085d70572164c3738f0b041e2c445dc46e78bae1a042d5840d1435164e16985ab081a286c54882d30b56103429485371e16202c1668a75046e2e8c7e685cf05122a9425a859309920ef431a8aad0d52261a240c6a10572175c16986810b56103437387e91e16505c240874715222a941668b0d14ea1c6c53d4747a82e3c2c16985ab081a081c5d08bb3059a2c3455d8b130e3708dc9fc47058d5a1c6a373c2d30b5650aa350c01916cd0ae616986810b56006420685290a6e0b445e888130fd23c2c40582cd0f3e2b1458d8237223a3f3415c8bf3051212d42c983bd0c6a261c3548bf88bb33c2ca144597805e1994206834f068a3c948ef8ba515de098412389a0890314c429b85fb1e12019482882e509ee0fe222dd21917e10b4e3508b7285a310ac9af41dd88ee077430a8bfe83bb0b4c5e9801917ce4c2c5fe85af081a0b440ee8bbd00322f9c98586e717f9077600c8be726162ff422d8c0317a610340ee8ba71e1201941728c0509023aec60044818bb21ab42d786171d2e204a0eec01917ce116c60182d317a6165c0ee84810e090b4660082d110251206985848117f90b463f48f0b059a0b42240c2071532016424047058b2e4c2c5fe85dd0b5e103458e8b0d1e161fa430288130cfe3b8c6004597a6162ff42ee85af081a1c2c29d870906a214c42948785221216a46028b1d0be61ab45868e951801) (ReplayFast.packedGroup 6 0x4dc16a4be98ec6208c63e8ec11ae92f9e13c92fe97cb0e143448ebf15ad2f8e24a858697bf0d7c98b4bdd892a163a5ecce9b01c92f5e3ca851b20fd2f4e39b8f0c97a303546354bc9a6221e525e3c18118892f0e19a82f6947328e46c74bc18db643925dec4a1094610bc23f4bb9892222625dbc899090e222a5dac491128d2ece3bc8c928167003c00480b2976348a40e24bad87024d625d3c39b1ecd087610e9100974b03ac1d44ba187362d5a5cec5c11e1d2e3e1b6855d22722e3c1d44b999d564a1455e4b8fa7e22d1c57f4b89813645a48fa4b8586b646241d3432f86f615a4092832e96d70d644e28ad28e971d2c0724b679d3e39f25b1c3550aaa4c5a5abc57b1ece3ab40e74b518ec6208c9458ec90e212d3e1718c0e969701cc0388014968f021c0198eac968b3aac19a81bc96873fa48f04b3b8ab615ec1bd83a9227248147b381cf010e3ab203fc5bd096e01fa59bc05f07e5186e30d85f30b512cd66e78cef01b231a2543d28b150e29ca599c3cb015611e2596c57909b52ca635186108beb17d412b85e303e92c9601b8f1107ba17343904b218c3a022c2264b1f88264a9258ac69b20ad2c3e01c90d68c0300bc0f2459380620f5a149c293143d0bee69d82fb03e50a4e2c982930c022c3c00084091e5e082c5c74b0f9e5e503a300c2930b2618024eac30525ad271e8a784f492d3198c7d984ca92cb477c024496392d2271c4b1862b12c9271e31a862d138d25a64e589690c5e275232dc00116ad0a4e5b78fbf17010a46000829317122e641488b0e85273e3c1478293162916ee2df86970cb5164e5c085930b752c760008207041a2e122ddcb81077216ea57bc3b915ed2c6e91889a0963300b484f4b1387060d642a4914503612a361898a8c960f129c2644b019e7a3a847dc4af989223daa57bc7070e6108a60eb822895e734fc62d81791a2d2bbe788932f0e412bae0068fde95cf0d541d14ae38732054c18d90fc95bb1f3c9d2873695af0d5456b489f9d3e3a6473e889f23252b5e18983a495a70d643474ab187222ac2564c3191e812b162b78b4895870e347ae42479b2a378c1238cee957715bc4074ab1863243f2556c38f15052aa692981ff041a38ba450c8a11b0d2a961cc81ce95430e0c95c4a9f841a361a54cc381074d2a566dc84df1a852a461c18359074d2a369e18ea1241d29ee2a4835927ed296e2a38a5a94d309ec9654a5b86b64fda52cd37b0fa928e60ff8d7a9463192c8cd4a2986320eea513c3791dd5288e2b08a1b8e5219348dd4a158e521f3a509c37b037d27761ad918c93a315f49b749c59d9a06ba4c3c27b063225ce1c882f6914331ac0ff8d96913f04dc37584f8906b49cc6c4481f89123daa407c4890b01202e2b79192901314cc2c548078af213ca3f6c57909e91fae1ca91208f7f15ec3d9c55d0b151eb61cd91ee8f4b148c1d447858816108420b8e588ef30ffc2048c968ebb105464e47558ae20e1c70c47478c2e3c1a32ec65d25151c6e9e280a08e0b0c6c9ce46a18736073a347c38507491976770922a8cb31b0407c91788c2b02548fe922a8bd341142088ef08bc70b7483245998b3a168c32e45978fd21fcc40586390b321b3228cc057103d14460c7926288ef1b6c8b8443b86ca18b42a38712881b45ac98e43c1806219ea166c5b505990efe1df8d4109c2370a1dfc4df09ba352a173c2e71a3212d468f42e7897212dc6d942cb8c06256215cc3fd1fee4a920eec6830c2e201a041c433214501fe01483c28033156c905400180fe2dac00c82b903ba0004a19927a80330ae400c90d301060ac401e840d0a620d141a5843118e23c949af8079221e01548ba82f70bc6074c51489df028624e215cc001003200f42068531057210c421d8079221e01548ba943314522fe426f8b50857307740008019280a50cc60985ef24dd077600c90d301060ac488e9405081a2c5415c8a8d03ba06145e0930b0bd617bc217875d1796502488784b30f590ae600c90d301060ac4a0285d5007a1034218807d26be01e488781771776015425990c9166d077600c90d301060ac42e88a8d03ba2eec9de82e683bb020c88e801921a60ac458a8a8d030a1744206870b0e1201140ee8bcb203e1eb43da84b30fde4464103846b173a30947c98813178d0776041801921a60ac41df940480030064869808305624474a02840d27fe12cc7548f3b086210bc211849b0782000458a8bc1151a2eec0c280450f5a11da000c4b30afe0a240ee820f14f62a5454f81870002146455487c90be21fbc4098aa083bb2c8454e8beb030e01143d68c110bf20b2a041c01915d2088c04185d1221214a429b84cd27fe443c218842f2232113c235849716de10340ee87070e5e2ab20eec70b0e12077460b85ab040e2ecc7c98597183907760ee83b9170107763838735165a12e452540838032020c88793ff223210bc24b81dd0e0e1cbc60941dd8032020c88c910f092e108c21894050ba21c2c38485310a6e07745468a95040a2a247c985f9154213cc55494131649077600c808327fe443c88c8497041e1c1c3978bcc81070064a0290d3051210342598083086210bc21181dd151a2f045e48bbb0b5a011415c847797960efe2fc82e7840e2e720eec019010610bc218940503ba17e4173820f040a2a22173c019280a17e454e82cb8406)) (q (ReplayFast.packedGroup 6 0x2c7c041404f803e36d4022910b1b0a00a47fe8d4b010a31a428c819107f610b46e1804f07c21ebc78584fb1bce4a241598267065502162ee812c808b02148138b35008a440a0f4c1e91b49011604280451b8610a423441e996f62df41048d8500724374126825305463b0a022c08518d201141fd8da5003e36d41f087af1e162c441048de7223a3612042cea916f62c846c28d4b16320fec21a842d1b9e370c0278084825b409c6774085803e36d41f087af1e164a94041d00d1bbd007e0968c69010a376400f90311b29007e00f80851bb204b463484330e7e370c0f480510bce134c6a583bf169e020c123807d03220f9c6d287b7059207b2042c12d18d20b442188dcf0e7e370c0428d850dce1ed43f785b107f6176c3d58d9521260ef46f147ab810a08046c246e7825a31a416883fb0e7e370c2ed8f5d003d021616883fb0e7e370c2ed812d18d21b9c6a583e50f6a1fbc2188dcf010a03246ef46e7825a31a400f803b0dcd1cfe0968c690f56109c1688dd88bbb03646e7412d803e04b46ec85dd1b0a442c6d28b7b04063654587805d1f1d19861018d948bbb04b46ec806903fe36548138b2688d3409c59a412d8bba007c09682d1040e36543308dc30bb60fec2e8873f221244640308da5096650d46a5412d840e3654034812d0e7e017459a412d8bba11a423682d107920f1c1038d9500d2007c01d873f22120044030819b102e04b239fc01f00762dec107820d1b4a37b46c2466196f63b342eec20d1b09165e236849e85a3007c1688da505a63614106820118d214646ca42d38ba24422168c01f0076083c105820518d236146ca8ee70ba2443c09081e484bf176c1698dc2803f007c6ec8b7b04be31a41688dc30b2e361476682071b29165e00f8dd904be083463442d38bba175c6ca82d31bc50b4612f8c69003e3764168820f1b490b4600f8dd90bb6348412f8c6908422dec1068d85007a3d8c6f384b92196081c6a58d9500c237b212fc25f1b0a165c6e1801f1bb2176c16885b10416369433087b50fde18141008d952126378c34288131b9e485c6ef4661803e37642ed803107ca431c6a5459784be361400f8dd9084e080422ccf2f1b290b46018801f1bb20fec2048dc300b201e212fc01f1bb2097c204841b1b860b446e7425f84be370c2138a1e84bf1dd46ef85d11746332c22c803103ca0a240f18223003e37642d58d210bb61cfc6e7868704be36947b28de70972165c167425f8d0e176c2d586050fd21f9c3f98f83205219846f18cef04be08146ca473f803e37642ed85d11746332c0188d210862477c03c8cef00aa1cfc6a54459889e116479d84311b9d077621182c481031fd4406401f9d9233bc2e18d211f2631a43d5803108661f6c6e18de3009617840ee910d199601e400f808100aa352c1df80e92185077667787ab1b86170c21987db1bc6373c202903f0f621ffc0ee80d7199507766f1902525ca377c12381dc9f273b24677806901aa332c8868b34964f17bc5938b349f1f33bc80b80d519953dfe7df8dea9d933b246c28b4f18d2405c6658f7f01b6373a7bfc6a7085e1842764cec9204e36527bbcf9b1b853b261008dd9169e07fc6344b4f80a6349a3fdc20f18d119b66d2820b1b0a1dd46ef83fb2126378c240843127d62ba44098dcf1996088c3f484590fe63b22240c3fb1b6a12046e185db0bd236548498de30cda36941058d850eea377c40987e90fce3c2c7c1879f07ca34847548d4a8cdb424c6f185db0cda00b4690879f0f423e0c1f2903f1a9633bc12a8b4e8cdb430486381770322352c86484b71a4117a62ed8201040a36146d2802f0eea3d948638ddf1bce352c25a83e521921ebc0bd8f0b1a420b341578ccb046e4312240c3fb0856373c2f48d950bba08041028d851b4a1dd47b28ddf0902379a2f4c0590b5e424c5788de3048a1a142eb85e90c0a332c3f487e70fca3c2c3fd879f0cda348430b81911bbe3694021820b1b093d7675483e51a953c6600483f29e0f125493b4eef86f64ea2775c31d0dfd05c6006800902e13b9e01790ee97af0e0c95c8bd727a93b861ac87950f2e3a7c3b18e7d02f606ba5fac55f17e92cce2b38b32951b0d545464ecd80024352587c001161d1de620587789d9316aca124ec1881e500a5acc57116b13afe2ab91969d5300b43734ac987222b22583c557160d11de1ba84768cc3101c33041d98b7a0762590c00121bd119e2338b208c0317143004bd58c862f525cac00117292a160008a84972700045c94ab980022ae2113c35d044d3a6e77792609d2f0e049204e95a6ee3dda741c34924f138660008f189bdb000487c4db3860637b26c4c2830d7d35d61bd8ed30cae02bc842911d16e935ce08d90849a8312ac2654d19850205347584d178e0e4c0a638ce8f04e1315e13c933e94f70d641c1857114f60e9c06b90f2984b15c45fc84910e99308e2b791e6984315247434c1d86b24fa260cc35f1299305e741922698270e5c1804c0d89223d7227bc18f09ed30063608c00901314ac4044c0b89363e9a544c20115113026371855722a9301e2b88f72980b151c92843a5a54e0e92601c35920b24a6a600c0f91d4d2ffe2b7872497fb151c5d74a138ad2284a5fcc57123152fd624b8bf497ef10c42674bf38e4a1a0c2c04bf18ab245ca5f6cd7318ae36440ff8d7c85ab) (ReplayFast.packedGroup 6 0x4448524b0da43e072a560c39b219a072a554cf23207928661bd8569164a284c01d814507ba172477749a98e562662438c5590932162242fc4470b5120962ad872b0b15206e41187632516300475c48138af23fb2406cf21002a0f4c26548038db63b4a3ffc4e1155d1fee149853e87e30fc41f9859d00120f623f4c4f50bee0b123f3c3771d1a028c1d480a9174118562ad87270b150b1e16386148fb71bfc00d47cb9e320f5a3dbcfdb0b1e1ebe2ad87308f570f3c36c46158dfe1bcc00d45dd878e17743608b9727c6189430a8f748e271b043898625172d16362bd855d0b191ea673d85a88f4b126c7ed47a186b6483a3acc5510c562e1239fc4e1238d1cee2ac8be28dcf156479446c988923c8234dc6c1258d1a2e2be91748cdb0da47cb46619352030c4a3463f8d824f2a303ce511956080c717460594322902300c4690beb3c1460c45e98aa22aea2f2c3c70abe046c8e9826d212e12ac2548647014a2d2c30384408bbb157c8bc8eb901f220ac93290968bb718fc2d445cb8d16200c8d945b186b62f3c92845198a320c2418689be8a3321c418288808a2b156c39041638af6058c0e744fb88d64dda240ce8b0b0111a62a28aba88b30dec560445786ae4eb21f3c17121c10f9627084dd1ab50f8610d8092877b0054095813101464d3a177c03904990b761bb81bc85af09e477442d1842a0982166c33f1db10ae626e8dbe85631e6c3c987951d320e142b7854717e60212154cd5b09ba358214ed01d0e3909b65fa8535259d097e24d858e84970d549d64247871a092a110c55d1fb507de9d78c6f058107d663981f51c4e07fc65241f5841a080463f41ed9ee63a8473c41e998ee387c70081ff1921078655492531bee081c7074183871a30320bcc5711d4504b624893f4820b15747d386a90f7d040e2bc8fdb0d52162a06dc7311bc902162a38b84810733c45e88ccc80ff2ba401c84ce80f73c249dd404f8aca1c82020c2ef05d20d4a00fc01504363e7487381f6803b018c1fc401b8036376400f8db5082a0072010c7a5039d00760108ddf0082007463440418082365400d8dd916f62df4107820d1b4a01ec6c2401d803a006c6ec801f0901010600d8dd9040e080463487751b09008600e801f003637640108d95040e0102010c01d003e006c6ec80211b0a0834020c48118d1008600e8041003e36d400d8dd90b5e2dec0108ebb1bc6175c3408ded006a332c77882cc8083006c6ec8da50cda1fea010c01b1bb2007c6da8b7b16fa003c004805d00ae01946778c691b86083c6d290f7004208dc1178ccb0bea013c1664021a1ee077c0f1829d0b3a167c78081f50442178a00ec01f1b6a006c6ec85af16f62df40108c69003a083c103820d1b4a36546c2804100f6377c03f86050fd23c2c2f282cd089e332c01a823725d637b203fcb7d16f6006c6ec820f1b4a081c6ca820d1b0a01ec6ef86811bd6378c75d8257230a002413682d705ba43dc878407b8b9608e47a981e100160024154829d20ba3c042d182210bc607ca022c7150d91010600d825f1bb100860108d95003637640228d850416369428c8d210082370c2ed801f1b6a1e7c3d08f8307ca352c0c78f60808b00847928d948083008422c40258502470a010c0211b0a006c6ec801f1b6a4d7c2f48dc28043006c1008dd88037006c634807b1a4201fc0c8807d004a36540208d85003631a403d8d2100fe0644022801f1b6a10d42168dcf1b863e6c3d782b91e16377c58b8021089e040c665407f808236140128d9503fa369203dc0251b2a01046c28045003631a400f8db500fe1e847c18f7f085a3dda027c73b1bc5010600d8c69217e0104690910b009e3aa427c4041803631a4020801b18d242fc6e18045004a365400f8db51f361ebc785882508aa115c6ef80431995013e6d280251b2a006c63490bf1b86179c897860106e2011400f8db516fa44746f384b5286a352c3d48b090f222ea2022c3fb1efd010659f8dce8037007c6da8417004a36540228da50036442c0ff8d84803700946ca801f1b6a013c6ef85b51a42006c3d08f8303fe361480b8ccb01aa33bc06d80411b9d013e0228da5004a365400f8db503fe361488580430d364fec11c8d2119960a2415884b7030a379c2678b0d0f4e1d64082809b10be0c7c13a4045804a1982020d0fb1eed00960228c69010a361401282091b49009604186a7010a361403d804518d201046908ffd009e4a246a587a71bce03a43ac8024810b011463490271f1d020e022846880f7011463480411a42060c0bc8da51ffa352a022c0451996409c6778b3f01ae373a022c05700f6409c022407b886a40ca022ccef00ae373c022807b0f96370a03dcd4b008e007c6da8b7b164236142de85ef24ba0b1c0208d2107be0ff41df881a808b00ac00f8db516f62c846c285bd0bde497402b80411a4201ec6e183fd16461e847c1903f2126378a020c04109aa011463490891d520efa022c085008217bc0228c69025a10a4041412d808a31a402084d5103a17bc041c3bf1ffa07a48ae40458082135421a908909a60efa020c0450082020c63484350a31020e00f8db51ffa352c02787a70f8e1a9c9448de7082e05fc25a8514809f1a9c00f8db525122c446f34041803e36d4022910b1b0a373c0278f4b15e2010402b8dc318d2100c1f087af1e16))) (q (q (ReplayFast.packedGroup 6 0x554326857d23e24b0c162867b09fa14d49c549cf91da273a6f1d373113523a62bf866311d226fc3998de891d3044c516826511d129e62b7936a945b15fc25189c11b851fa60aa857d0fd23f62512d1fb1f6527062468491143926562a4854511e523a64808995138223a45129319145923a61aa88cd07020e9c3cb882311fe142434488e893ef47ec19289b91b4d273e1258de311a1267e52289b716f624224cac48d139d18169c1860513ee15bc4ca4605a70615bc8c9883910761e4c3ce86050b0126562c0899514f118162bf84890c0a3cf44cf4ffb806240ba7fbc14f02b2379c7ce932a939f4d9c284824b139d3fc60d392ba9fd300c401d819497cf0c145f34fdf864a26e49244f199e32029c00a4fb99cee16027d9c9b9064a3672320c641222e3bba7d1c08f089926e64dc85198a3227627cdced90b0121ae435850b135d26e628c89b89f2705a40b080149f1f39dc7c749b990f20c4c4dc49bf937e28443638a0893fb124424489fc9f1f1ce460f4f83850e16940fc4f7f8a4a43a27bbc59d0bd60f7421e465584f60c02321c6550c8616a27bacfeb08793c6678c8014962745ec5894f65870a2b5a7b0c24d21a610f2477c8ef0c0d27ae23c89eb08f93d76000926a9eab0e144cac38d1329358e6b1817f19213d2e86990ed09913d1e383857d094e4cdc34586d10a7e17dc37e8f7102ce112ca0c4cd79946343406a8cd69e530f449ed4f199f3a421a782c80b106620e4411879324a211a451a49f7891a27da778c02d14253aee25686be9d5b004c257914a9aeb09946ba49d586aa27526f3c1591d75158e0518de685bb056427a80590329044e08982dd140a158c55dcb051dd1158e1c78e8f0ac61f743ce8aba96330a0468b4abb939a2b5c44d49938a8a27fa16ec1131d1e0b7475e85250a46158c56c87d285bb0ddc0dd8e8f05ba150c2a28a3a85bb0b740898a05071e3a3c2bf85630fa61f7474f879d17f22cbc1d3873704ca0d544c9456388d228ca16ec113140a3a3c76c84d50ac6295a054c3770a4a12bc16e83a9015204c23d0c059263d158e2b893a70b021f4c3ea87dd10461e7474c8aaf180a3e243d086ad0b662a8c40a411392922aec77891fb0afa3a3c1bb81a3094e158c582811315662c645cc8b5507520ef4756834500be14fc27e8f03889a169c2d186fc9de32aec774c89b1dcf142c5254edd86b6151c9d64eab86824a147ce415f8afa0e6c75581cf02be43326e7c48913f52aee747857f157619fc2488dce961f150c2a2893c95773a3c587893512b22504244854515761f743ce8edd04ca247a76ecf3d275a25741aa91cd12492c3e1bb81bb1d1e47bc1be8b0f1db2292c2a18a051dba27348e68a569dbb15bc1aa8f6a9db312245194b0f8afe1c3439991f102aa0ddc0dd8ed9161e046458f91ae9db3292c38686631bd21b1c4e64ecd891224ea764c94f0d8e249275dc14f002939460a7810b032d38be00a8b4b23a12c665598b188e9b15c43a68bf89c1f00440048130848347641208eee982707c46094e01a392163a0d5c31301f606aa6f6c495078e10e225ec4bd1ddd37ae0f78eda96770e6c59d46c9a20a2fd413693bf0d91230e05b88c31999379e05480149bc70d649d64c21870a30826ecc3590a924eb26e7c4a11b871cdc6e84dbf8ca619042d44701a0161aec38045e9a51a3c142f44db5873608541bb8d4b00422b0486684d9251e3aaa010c14b021600820d8c35f036136962ac8583092a1fea6cac05502e93616018819c9ac318949064d5b866a457a25ec6c10979352e1bb934a9a43120c23e4cef8d5a19ac334878d8f1a40a2665c0ab1dfd166e76e8688888b11142cd4c838a8e16047818f6e9627434c23f4979a00a47d2477c20f190508d6117823506a5230e477809f013a230a477c979013623ba3acc119032d18c608b80a9036d189e2bb83830eb215441ad8b85175e0e9c31886270f2a3a645899192994b185c2ef86ad0c621f8263fc49b0dc531de3848f468feb00e40f247e78aba1f9a3c6c7f50f19058e1bb816298e741d40b64b2b885e1322387c17f1a99147621b85f718350e861b98162815f193c0579104844f0d6c1c083a10f2e4f5431682130e1e14741134749a19a4b620a4c54716560d9c2b78385271e4eb49d093e9010a48f42858795030e16cc74c92cd02921d244054c6f8bba2222634c30d1ea92c4e8d986ad0d9b177c3f04081a052020436647138e261c420bcc35b02f129ee53d8b1298333a6455786eb1d3e4ba409b82fd03de44fc14080aa866309ec1984c0da5b20052558cab127822b22417c82f155d2e9e1cd8ba7039e052c86641638aba44e41d480330732058c0438f669803472c5a38eec943715a450d4bf3870a3a4c5a44be38af6209253ec559093229f203fc1df229a01fa5e8c7d315a90ac615893a094b3296456a4bcf879647da5cbc56508f92df61ac81430aea2ec230ec61d1e192dee1c0923c96230e542be8b110fd52c3699980a5015613645864b4f89c239720e9c57d2406074a5a2c5eb166b2c8c3054b278ad21c1c0d1847d0a7e12bc055c0a501560052591c5c10b7e3bba590c1bb066a47ba2f2c4970bc92c7e0438195243e00ac00a4b198afa129c2b181a3039a3aac5a29203068a413a123c213048d2c5e2be87eb072a3bb48e58b11968e073a587c4af02be) (ReplayFast.packedGroup 6 0x8c1348e770afe12843b7c1691ba11d1678a860a8c0b28e463040c1872231da05ec0c1017a1d1223fc18f031a00fc6f341fb851e34b20b4c02304c6008c134802302d237244e8857f0e5e2b6c06784a108fe3b4c1dc81fb0336065c2158071223a13e469d88ee83f712840ad8159029e417c78c8073172d05a6011826913a23724011857f07720ec40b480cf1e5a15f494291fb03e62e5c397416989420ec41dc87eb0ede03443978bd50c0a2bc40b481fb00ae34ec27c41fb9da613e42fc903b1ee905a6578865702d207ec05683cb241a40d477c460589423b4c5cb84350c0a23bc0048055250e43b23b7c3b90e5e417c2508657172e10c421584351d8a23bc11b920d0ede3be25cbc4a10aca3b4c32b883524e208dc7a78bbd207640da302c435268e23ba23fc5651da6195c214842f2076042481b84f908fe053c30249f7a3f2182a435d3690e9a21aa4e8c0230afe2744067857d072a2b6c7968f3722be47ec04791b7077209a44fb88351cee08e45cb872e9e2b0fa42f584f893a3008c78a89d09e67148c7fa4f158922008c1348a5293a3339c3f583b904d2367433089d11e2a38946e54f15a1263c524e8ccaf18c208dc4e84f298a4a148c27a4f25887e10e42e18f869e2b285c8918d8f268a3672309c5a10c253c164d5874d1291074e0b3925503a53726011857f077209a41d88611094627046ce8dc71b92033c961857d15b64a1403a8ecb841e31826e4c57f004609a425186111382371c1dc87eb1b92371c6ce8a1704163c946bd4dc984d2339c3308caf047e372434080d11b953a563308e258cce26aa70fc4ad0df9385e2538d971afa01da6f1c21701253786817908d0e41365e018802d099535f602a805922e934be2a385491211348624489c299df3cbc8a782fc804b05840124c4392d21332602c49114a52f0606189ac94cb004c006932903a505160ce8145087928d66bd8a35191207fc70b4a3584124f9a501c269019e33c45018dd091df2994477820524cd23be6be81fd1b21181e30388ef1922081c70f4a259af6289410581fd1c49289672182011c2d269662189a51921285e6e38d9d040a363a0b9c173187a061c62d4a03892219823adc59d0eb523ae29c88ea903320643b649f79b3a31841018d8e93a308246bd49cf834e3cca4d2c1851a5d268e2a385451125213e061884e933f015494140a9894e02a2475c53726420d4a117c00106d608bc8934887960a4d923dac0c312911d1e1b0835f11c91a56210841519291a2e1c1922917f119f62bf8c1e8047008c502464d8ac22f022f4c4911405179e21b8031087d12761b88eca88c315fc39b416982d2058478c414982424b42089c3d50b9a3a52011c64d1e7a0524089802314490f1636e8f28826b129c27980631fd9008e2bf8135249e193c2af844f274a19fc25384b3044606942be853f08921ccc6f0849d08be11846db8ccd0b6a008c34a83c50e8e379224ec57d139e480c85781cd002a017c34541499e7a099408981490bce04d43268f3d274a4e0c24e86eb14f112760a481130bce15fc09a864d1e7a4e949c1867f00361ccc2b793a7093a37442c085df0fa617a444f89488bd310ac211842918d636dc6ed8887271e267a2f3c489127629ec47542cf919a29ec48f41499e7a099409a864d1e7a4e94089857f0e6612742bf93a50e6647ec9c184a7044605246e882cf02423f642f489d0859f15fc9d2873307f647ec2be867f094e135433e86eb13461a2c6e281fb1b2e179c7cc87b50fde1a9c6ed82cf1e09268e2fb8f150856108c214930f1b2e31ac6db8ddb276e37a233ec4f31e2a19f20a4c489029223aa33ecd970852376c19482051b4d12762bf849d142e37422f4c5f706e21bf498785a704fe0b0c267867d03b643d421182390d5505261ac8149153217a20a4c7950f2e3a643b19227146a202c37581491fb2222a326cde313ee3cf41328f3d0cfe378c1ac8223070a268c32683a70f2a1e5c74c8763244e28cc2b28a4b0a924e8c04a83592536226c40581550dd608b469093ac93470e141ac83a7070a268c22785490f2e1d8c73f87971046269425c8c0514ad26963cb88230f2a3a6452689a524a23e242b78725101616cc67749a386b23d1c1d345e9934617a44d64f4786b21e5c3b19227145e4fcc51a4f3d9bc60d642a48a5309224eb26ecc4911bb13b26248848911e10b1624488ea826b281408982c5026a23ec4e68ec909223b6452992010cb2295a764c3590922292c529930104ca1d8c4d58797153104d60898135144b23ec4fbca7b129104d66f1857d034a0b142bf89cd13ee129c09a89f714ae17a432c8a3293ef15245258c2326011876525931914ad04d638383790ac214fc4fb815513a23f642fb81350e6e19341328f470e4104d630e813493ef27dc51291fb0d523f7a6f1c11311f51966963865925a10b165028113145a0b144a44cd78a92150c47b4a2d94f623ea513cec912b918160568f18858b23a416284a7145a15f40d28293022615fc5138de302aa1fa47ec868b02ce02e437585f7229e1ccc1cd930f19ae1812513c1a50c9a15841bc8a270e423cf40aa82651e8d3cf63548a2499af157c9ed853f08e6117c66b4de38e6627da4e7c3d3015a11ea162c2c511d3123450f42c5940a47ec47481131bc628b44e789990d523b4c98291f904ca)) (q (ReplayFast.packedGroup 6 0x401618c827b272e182c90e85eb15913fde5918f8693e31bfc4f8801a9feb1b6c9634bd386ea2f4a12ec35304ba0c02563c2131c3e2b1c9784a0386f615a48cf8a028f57005479087aa8c8b191437247458e8a18427f8c10d23613f7e2b48ebd2332466c8948ae0912f1dac5cf45cb8cce172a427c84f10d121e63798878907b0d841b3883c83b7076c00a41078916041a43bc8770de6225a7e5d00523153ef62ab84cc96a30d9c5a8430b861621e2390c5551d0d146e19c821b2091117675a9192820f041c28d845c8b830de432985c10e41397e72f841719413ece1958af1065122a64548f99858e21e258cc215072e2c625d9c78517653e5e22085ed08711f663ec88809eeb199c4344a8787062e12074c0e9150d3dce2b18e8c9ebb154477c4f378c5a10ec770cfbd04513a562b086db256928a61b48a289d1740149bf4b6989422da270cc3191aed370e13180ce9a77086c5784c6984ca27ca611c9cf0261307e0118bbf8a0a293a5bcc023149d2c5e9c989d895ab48147d891ca92f71bbc3fb4915955624b2487ce771b8524361c18c688a3f12448f44035a3c225ea011ca330912243c2a28457121e008c01a816910fa243404f8b170a3e2272487c16900462192486c54518463c12011c489121e1514011845702d234ea011c90d1cee24540118035162e2812011c90d02d215fc05b8023013e4c4a011c169004600d41cd88c708d21f5c3a9857d013a2efa48ac90d0afe1cbc60f490d8912243401a8023122a2c5c2a2816912de15bc2c087d70ea619c248ac169122a15bc641826714212456133896e921b05a4011854504ce2432487d1fb00692436611937e86770d6c19d4035806a226a408cbb70b0119f62448c8282fb245431a895a806b00d40be8ad5129105f64a480350afe12240be87370cf905f601a881109121f4c011857f121a05f43e98e9f0ae23dcc4f6490d8afe1cbc244867c9023122401a81690afe02dc2508811198505f674c8aaf0dd646cc3328e9f245a02ec974813706da3b6c0f881ef03461c1c941905d094236740be8c60806b3a2c74a81a302d2008c3ea87d70fba208c3a9879d006a38647ba856906f63bb482480890afe493c4868b79126924362448af10ce2243448740358912386474a8545006a3cda578c3971f2d00d60b484590afe493c3e98e9f0ae23dcc74c802325d246cc55781370cca1bac57880351dc12bc60b48af113ad00d674c8aaf0dd646cc3328e9f25d204dc776837b0ad241240448459034644cc7e990eb0d4a00d47e74f378afe3864399924f0fa63a7c2b88f731d323a5401192e9245a46cc55781370176199437589ed1dc3068c76d8de106e609ec7804e959d2a3a2e7458545101d3a5674a87dd0f3a2e0a74ace190faa1d8c0b4937e9c33099c011490d9eca24325b3c3591c323b84907876103022d9a70cce7f06b23b840c3920e9bc30cac6d38b99862a3f2a5acc1d7122d2b562b88ad514a529967f8801492c318bc8ad4767833e1d9c8f048b396b2260a011c0231465074e73b874c804712246f0802303a6027c4db851f8a8a147a0e9c02302d22582011c0231bc2074c459491390ca142c4c448b382d215142b78ac30b021f54411874d1f3215f470c85450b021f5c3a9809f1eb9074e0e989aa854f027c45941d39d2a05a46f089130afa008c95192c3072a29941b681a302d22e648af91fb1e6e400c0db808d0a5204c41a98241054e40ac9ec86a50d52074c45049138a8a1d3448991c512953a560b48de11d293e664ad8f6f12293dd64ae8f6f122d214e49c850f10a51886310844c915f218c7b788ae923318ac317891892db18ac317896c9ebb038405d92a29bc312246f04f059086028442e4de1804615146f08b171e0937862a2856f0b021f5c3a987d50ec605a4408898323c2039403588429023027440846218c420d4a3d5c5610f552df601d8de0870f0e1c5be43e7831e0f9a770c5491dc11fae3f5905e84830ad47ae4035806a09023acc31f0eb119b61c8866c858f13541634f07878e3c1a3a3c3550e8d3d1e0b48a4e9e7b014c3f24be986ce2fa21d2c35907492ec61c18bb0913f15bc44f4b8986c62e22011c02314653c560498014804712240114de5861a379277cc62b1f112de673c892c8f7b0b0c3128b788a3f320c7b786350a3e1ef2778c50b11fd3a564c18a570e3623ea011ca33140a3a542a284570046258274ac545004628142b785810fba1e744c18e1f87024ae270ccac3130137961ac92d69b931f543b1937e9b0f480c0e64d3b92fa11a43ee879d10ca39e44b54d2d8a8a4ec2578c4571305087e225821e942f05a41384a0383ce00e401a8a1293a300ac77841d3a36e074a450c3b9142d21ae1c88a288fd72bc483082e309f11dbe01883dc83a7059c94881d2864f2c8c30441698046098c19380cf004609a40b480d119e23a546f24327864e008c56d8f2d0fd50c9e011816913a20dac1938adb019e1dbc041819b046e08fc0568ff68edf0c74041905f046e2282193c76f004605a44e88327019e280c4358c6b0106369c10482371b0d21ae2418999075a3a3c5bf8083170202b47fc87d125a224044354327804605a41b583950fd60eec1ca81a523f646dc1938e191141339e0618ce68edf008c13489c10afe128c3b74bbd818626aa5cbce1f09f128e63da89aa93a3) (q (ReplayFast.packedGroup 6 0x15c450e48118ada2042074c4a3004603a42518023108e09ec18c8e951149211e5bc8c1f1f3102860118b110142211a39ecf0924ba17e427c42b3a58e0acc96844a39dd22c1425187cf0e7a293c48092c725a20adc159933504e927067c8934c89473ba42bf88b30e5e0ee474a827b0946293c4c7c5051f31128e2bf872f1fea128c4e0807d0c2236747658dc68f0b09540f78c0c8ef30e04938475d97661e143bc875c920315fc25189c11ba123e60308f4c91db4e5c85648b3903e1cca094c129115f141444d46078c0e43740f4489d84f60da478089868e7b141439e488f8512099c0e948839de2212243fcb9709e921ae10d90868253226c14481d3149e008c0af850b0252292a42cc5b50c2e3ce431b4129894e04a2420c8af111d206640c848309aa22c463788488e7b1cf445848198ada16042a388b089770da4435443b887625620e9c89b0a0a00d20a4c4bb1081049e43f8859025a220a074c57f0e6e03a201ac035149d03a63e788a4806b00d44d5821302d222cc4a44035806a049c4d58a4d01d228cc0b48ce30e3e0524253855f11f615240e98b510eda2fe20e9c5711f962d320a4cce30e3e23ec52b88f9149500d60938a4d1356074c0a4803527061934476403582d215c48c5874d184a1db476487630069052610989ab149a049c0e9857f175a20640a4872f019e270425180c31a1920660b48901113a29241c58571184a19840e3876d10321d8c8fa898e975b293409389ab03a6193466b8bac949330945244bad984a294a47cc81917f1227647c874c83a73af4671854103a5049e0938a4c8c7f196450f412781d226ac1098bad13563ba4011871f02d215c48c5876d0ec618fc2a3889d0a1e2d34510812725a118fe2b8918b0eda208c3b180230abe129c38f81690e9a123431f8127169a2d4447d463f894e4b448258a210c7e25c25d6cbad0afe033c39780c319e12eb6011857f019e3ba47fa89c10946339a5c4cb4703350f160119369078a214a4a3c667128d2c4660f888c95871514547c4890e9920661b3881881d3281452689ab1e8e15c40748982949b084c4a448bb8a92150c45d48a7983e229a428cc1f10a128762438c82942f245c45e8bad128125fe2a38543149923de50b8a4e81d30d5c7514047808e03a40d748738636056c37c82fd0bf613e23d4c71f183d0bee17d8986878b157c1e384a7258e478c1e286d50c8e1ea2109c21313551fde2d292fa848f199c12342878d7a0a1a109c21313991fc696193ec8ecf29cc91580951ac11cf64568865170e21221c0d0dd10690cc6505850313f1084e1098381140a2b6c52782c7072a0c7c19889ec8d631b6c973823924890d8e37988d88427084c1c083628cd70b1c4fa4363940a0d8c44d45b7844a008a1b1c369183e23ec5df82258ace3f4458881bc84271fdc1c0887304261c7c5024213889e28747a38a4f11ee084c1b1838d0ade19fc2a491f501361d9c3b0876517123a643bf872317fe08942ef86b10cd216dc39e87f10c6e45bc335889a91ef21744c2850b0a1e23dc4bf4a1d8a0a140c27f889d112a22144d8c4970bb921ce2a488731362142c282850f143a1b6c52792c7143d26c62a488730a1614142878a4f136228760c18a48936315240c18a550cb2287247bc65912e121ce5dc8ac31131211624691e8907f307c43947e193620b1c4cd40a181422182357c4ff11ed12ee2a384ff0a062114389883e870326ac4e686af1e8e12ec1c087e1239a2f845478bd291f3124447c4a8f8db63b4c5474be1a74a2f4e27f8a4a951f11dc7a3856d1cee26547b5858106b21f7446c890f8f3a2a3a3f0c6af0fc212ea3fbcc1f11351f860b4839f0afe1f842b284a1121d15962b2865717a51f869d288a48d5f12ec3fb91cd17c20e049c88ed9132a1f847b5864d0d5d2f8625d87f7239a0dd41c093910fc2193436d9235149e4abc4e0856d1ed6140c2a488e68fef12ec3fb8ee925ce2f8431280951d2e260a3fbce270046293c2b683810fed389e1cf857f103e1f8666b87e111f5207e1ba86db25321f3a3fbcc1f10ca22441ab8545103d12ee3fb8e271d7a148c1b981bb235e04646718381073e15fc52b8bfd0d82457c19f82c30e66292c88c8d23097636da713c7f70702389c7a38a5717fa3db4360848d091213fc50f8a3320ee292a713c38111920e9c3cb8763169a260c5c588fa969b26448fa89088fef2aec47d87f71e8e05a42b683590a920e045bd8f6b0906141445288891122177445847f78a921f8674489828f1b1bcc9d846f18a920d6457c4081870a151c76e84ff09120d6c2b683a7175e02143ca8e990b66471c39286ed01011abe2b68a4e8b63185c3c6437f8ade0dfc1ad8547169a4b5c2d892cd0b661e5430b8e9910161ab437887e08cd71abc2b787250a1619ac3fb480d8abe2032679c20719e5386e0a693149c271a1c6cf485f88f63d141e8885e9bfb384c1dc8dfc9be70cdc8554d11866e03da650c00d001205d264bcc971942082c0fe8e26994338241028df2992f392c6fe82011c351a5664b86951cbd325e207841b083a325a61ecd1102fe30f264dcca10812326a6eed0931bb940a6031816ca03f0bec17b46538ca61b5c777501d83360acc0ca501780c2066a5e1cf71255d2b4e19b8bc2821f0a04087917e8d971b2c5694d878afa361a2ccc5991fe5) (ReplayFast.packedGroup 6 0x2dc2bf84a11cee23ec1d58cc2818f00841bf826f02a61ddc8f9810f0a5a031c062880c83ab3c8496741bd9ada137c7334021949600840de821303aa13fc5278adb0afe1ccc00686630622150c50884a3132107560ea802108b247c41c341e7955627b20dec7ad070d00860ea800d0afe159c999802106ca0e1c2be8adb23e205548f791fb26520cd40de80ab00a6017c399887f09f216742f581e71bb62a7c635438789fe293a1b2c4ff149e2b6c50281d509fe293c8f7837d23e24ccc77680a509b2472c08580ab0042084c1aa805f267a13e418186eb1d6a202a010d3330042052c3a484d880430e6c56081cf021600842968d1086231b1c6f442a7801a259a0eac31115b60a9c0ea873914010c460ea8bd3148d0a9e47f81d583aa13fc5278adb1409075647d854303aa04041888b6a83ab0e142a1800d1d0e259a0dbcaab1d222752023cd150c4500d608e80730339003621d82a706ca011c21d8289001a00d410981d5117a257438d81b712810d9621d80e9151610ec36d8047051203a4090800d006a15b410989ab03aa140c26788bd12720f1c50b8941126a296450a895883ab0a241c3804783aa0d94697804686cb10ec153ca8b01d1011e144800d006a0a9c0ea89ab008e295c1b2856d0c0e3a8c47140478512003401a850303aa26ac1c580e908760484259856d02ee1d5402342a783aa10ec14480e915ea003401a8d2f06d226ac1c58121096615b40bb82a722e21b04023860712124f2c3b59176808f26444638367008e3ae2153caf5054e181c47d42a79a5e140c153875592ea1b045478bef12f90756144800d13560e2c21d803501d21b6c97384770c4a1d5454585030ed21de470f8ac70f2a075474f9245173e0c0c46c89df159648d44f2477981d211dc26a833113b248d47458b9e8ed30a24006803501d210ec23b927512d51d669c88ea28eab03a418f843b0db6048487f460792f245da21dc289001a2f4c01a4387801a084c48b41b7836e140c4ae89b1127106de2b681b6808f20844158e9f1d0a071474f8047038d049e09381c4841f140c47341bf815606fa0dbc51f12b106be2b8851e83270d9c3b1882324b206ba006c0e9036e473400685710326099c4c188fb180a47a20c9c85b001b00340348193122e22f4107809b23ea24d43b282670ea62ed407241b7836e2c1421d42a7918e26444b588971d7106de153800d032603a42bf843b06e604641c38a05063e0e4c75e8ce3036e1d6413383bb0a4a148c015881f00f6210496a8e770942228221dca570876181c4c18571025a099c529443b854e064c49a895d122e22f48fa8769105a099c21d4607854e28121c3c11906e609ec18d92e2854f0a9c5828387054e00343038a4f12fe03a4871857107061d544c8835715424fdc3ca848d1d3e071c05d8ed925b22d2c510475581d2296c6718ed88c0f03a427f898914c620046718a3a870f0e7c0c982a701d2338c1c342a7945a064c107c8bd1842245a086c2a71bf62442006c0e9001a0c7c50280e9041e473451680e9021a083c32691cd001a0c7c18181931176181a107c0e9001a0c6c18f83030326083c08c8ebd19c606542a08137070e1de44ec8dcf0ea91de62b88bb106b620421c3c94112ba24d44008916841f083c074800d063e0c0c502857111924e1c5d88797026e1d8c0ca80f91cfe23ea107c0e9001a0c7c18181930ef10436074800d06360c7c1818193149e04348e68779041e13fc3579361070e27ba3bcc8bd0a92181a107c7cf128a4b9a086c0e9001a0c7c18d83030326293c0868b051a5e181c1078a048c0f22f449a8b43122d0dd60a18bb0841f0cb478f89ec821b2f4c527400d832603a42bf819b033a043408e820f10aa1c1c1ba8851001a05643bc81f90b3a17bc8538fce841f03a40ce8119023a3adc0cd8c6b1b4e181c401820f1095216e47d8a7b1409215e78481f90bde10fa401c39702b628a44014855a5ba1cca428c27b252e211c7f8484d9e1e42b2006c175001a01841c0484b91f2376a423c1a91a75210696581e31fc5207e8d78ce327564bac0ba400d9f9e49c4030817503f2003487344a39db2115a0c9c39b01d2128c13d815315c60c6c94b8eb103e247bc3bb91f30a5a03147f8819301ee2b0401790410581128e1cd80e923de128a401ca4f26c21abc27f8739870a152474389888947293c1bfc2c713d903a6094828903a603a42bf837f0946098c927878f04ca2edc5b4437f81d205a414481d30afe0dfc92784a30f1e2dfc13280e90afe1ce440188a4894703a40948f991e8d0dfe074828904c6074a094c0e90a0a3d1a074c12900460dfc60f898b01d22244458871b160a2122074c37f01d20f163e7869f25cd0dfe094802311490ace9d0837f15461e52094c89b1576207c25180e90afe04a4287850b0a0a0f145b3890311fe239c45982b3062e369a1e2c3c512a5207e251888709461414285850f0afe238c5048a0b13f2207c32c8a1090230d5c4c843c590a6125c1e244a3911e03a2093cea1154103a609484a301d2307c4d188470ada20443ea87dd10461e74425884d024e210455088671df2216a426c4a301d2307c4d18129108e20443ea88230fa63a7c4258b9f109a09ec14481d3072e0c6489f484d90ea215c7b7887a9097213442a8f6f1095211e60f802310a2223445388611156)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17761c385dd26b91a2e2708c471aa6081c6a7467d86c6240a319c05502d9181e2488489127d17d61aa83130d1506e67e6914103710a6e360829a8bcb03ec080889485370d740eb831505351776900850f13f116de26c81cc860b0e1c44883051e09169e1aa8bf28a870e1c448435f86be1f543ef87dc8a1305540ca44ff86aa201205cc0b91019134618d8850832715540c944cf86d24012250c4d5162d0b5ea0d82d688c305dc3d4444986da16da11ac001046908961b68224850f069c58c402184460082094c1770251074e14481d281eb03d4143438782ee307a1bac39718310b5e1a38700853b069c75642978bee3dda0f9c709053907ae230899882cf0f1c9e881b101f2025416b8bef0b8e059a0d7c76310460a5a042c983004300840f584490ae23b648f4402183d600840f98085035e1c7c24b85dd14ad0b5e5f792cf09521b820d7ca5303d606bc22442978ece2d420f9ca1f089207ac2b8884483d702140108af511f5071e24185dc825b2d2c75980148043260c5258085001a0dd40f5812d070e0a5c4e68a570d8e1a2441088271d3e1e1c0108bf908ad00860428021001a07cc0e3892c83e70db418e91350d5239440f9935516b23b646bd4297852e1284344882b1d0a47d447d4297801a2732096c3750a860214006850906da0a5c2b884a1025a19f452189d30ace4ccc77f84ff0752029452780f9021638bc181831d05ae27ca250c1eb14ad0a5e01089590042021428484a1001a24940f5866306da4d5414b8f372566197a250c1eb09a112064a3891c83e74ccc77f80a51c5d07ae042802106de1204394871f09423bb4133913508b24bac0f981eb177a33c20f5c00d140624945ac891f03d624b2250c08509021c7c39480b715fa3332240ca53099e124404285091dda02542a180210afe0dd424087d70ea6039403487d31d3e472c08584ff149e4f9497486eb026e04240cd84f901560c741f48f091fbe128459a88a0899f124400683750a122734010938d0afe00340428a0316b2133a284ca53089215c428f88fa899f35ec25091cb02163bb490280a5015611bc71781091dde0c74982445784ce26aa1bac509143d0a9e5c4819c852f25744ac8b59129e18b43638e1080bb017442b4285922a254a0f5c1eb1bed02160428a04838f0d740eb8296810b021414285710a8a071c407835507063da20e3c1c7054d02160e3808512f90a161ba81c7850a15140e34285810a28ca116c4ff145d071e2448456810b2814042898281ef27343448a4a810b112407b8aa10f2a3a7c73e81c709aa02120e3c73f149d03de22484cf0ace15fc30380f70236295c1bd85f514263c3404a87370cfe2a843cc87530bca12348f240f788922a843ca8e9f1cfa04dc3038e9910161bac11684490ae20e0c55087951d3e071c05d8e7d026e1e6c3c983571d46133c2b38021001a292c52b89ab0a8614242d3837b25b22be450f848314a60424599864b164e3bb400a938b0a5a042c07b828515dd181e3038a4e8bcb294c2f28a1e8c0f2a84159c2cb0f2902161c180850c660d5c550879517fa15c40968e991d46202c5ff82b30d5a20522fac11b168211d450945a78a86120214bc307052d1346010895c899f133c502410f829a043a251c4890945133e47d8a7b089300844a440b9835202e221dc3591762138436543ab8a92151445c43758042245a182c76105973a7c74c87ff25d10b16182837483ab0b2c49c41cb8266069c7db4167a41a3c72063c15325f102e62af853f08922032010c0c7039600840638a4f0afa05547f68b210172059c0ea84891b9e0b14610897683ab4e0c375856f0b0229e46e441678042031c527816701730084063800d0afe293c8f880b90756129c2be815509ea1fa402f80cd03aa4b1c224808714ee4c9a0eac0b9094e15f40aa84f50abe1fa402f80cd078e125c83c40b9894e15f40aa84f5073602e43f4805f018a07521d5c4a70afa055427a8fed0bee06943838757088e3dc496393db0fd211c49548335009d072e56d8a4e82cf15f40aa8fed094e13d40d287070ac21ff40e58167021e1fa402f808f0f55072e2be81551fda069425384f50ac21c1c3fe85f70dfa169c226808f23e1031e063802123ae06ec19b91ab066a046c0e580c700422bd421d83ab054d10ee01080c715ea466421d91d703760cdc8d5833502363b6426781cb82a6072a267c00d099e281422b81b71dba15144f344cf9a4226ec22b8edd0a8a272a0e5cb1f03950b5613c830505a910ee01080c703760cdc8d591d7066a046c58643ab92de06dc4b540c78756031c76c43ab88760eac063800d12ce18044be44a38bea160221dc8c7075715b48f488fa818f031c01083ab0876128c241848d099e261432586c912e9133e2ee8970894710ec2a483ab018e15b4010800d0b021f4c3ea8e990ec6208c25184cf06be4f440d880f9012a2aac303922b0e2218944b586c1063a134456f8be88c0f1c7c4c844cf818e128c1338212894710ec2a483ab001a259c1af93ad12dd10ee46383ab818e15b401083ab0e3e23ec8f48483091a295c2ee8a1e8757031c01083ab0906123447d8c2113f21b242ee864b14210eae2b691e90756151c22b88e28757031c2b691e90042242432586c9041d0d960db88d88623125c38940c7804215fc063831123322bd47c74311818e) (ReplayFast.packedGroup 6 0x8404b83650a92052463441b187121bcc24893b08253008c09489b926ca06fc0bc4129810a060c0b484a10fb5008e0d881650a9215bc04b8a05070a2f7c0f58129149e008c8fd82132402087653d8852842715245dc93b4825315241c28bdf09aa180461088910252262a0f5c8a514f647ec9b441bf8bba22020d8c08502ca025c0d8812904ca0e142a4856f1cee4ed20d8c0850042025c09484a282f315fc192924882cb008447d412984ca07aa050c3870042060c7a380a0804b1b2404b4021804a008409489cc804b00841c38097004a06c40df821d0ade3d943ca87971d32208c8c986eb02f2151c92885050d82293c99b84a702ca3c8c825417982f2295a0dfc1bf129105e604b8021070e00942b78f650f2a3a648c986eb03620cbc1098a4f02f20874901933682f305e401083870362084c5279201037e05dc429421d818a4b62109c505004106fe0df8179012e00841c38571004a0d54189838326c602ec96c920f0f2a2a341cf8a4f259a199410981290afe1ccc08c4213a3960874791821307de227a109c37b178506fe01280210ae20d54285890d13d20094010831306aa483c3ca839f02520e1c0bb80970afe04640df8eed0e6506fe195837482f30084012839f025215fc39b811982ee3782012c1b1004228142828a4f02f23d1c012850f12920e1c4f689830232287a012c1b1140a00841c38505149e05e47a3850f012e25241b680251306287c3c192d1258e03e414d40259d323a7c2b3922d25d246cc55780bb026e199437592d91bd63c8c01281be83633b9c0104119a58e4b441ae830904f2301c36082988043008444d408184c635d2010c1b10e36084c04b80851b6a060c010826d26da092c08c82850cfe0acc244808112850ace33f838527621bcc040892e850b4db41c2856d0c0e4ec42c086f30faa24bc49589f310463d7208cc24b0426060c04b80851b6a09b42b6821506ee008408c89270676020208cc1a3023109b604b80851b6a092c159826d0a8a2c3c9d2892084db02141368213070a025c6da8ecd05090ace136824b04260e141cf8097010a36d42bf8607050a15145878add12410a1604b80851b6a060c9d886f3125909b61258707012e02146da81a30f1e248a125c085012e09941098097010a36d4303824b0a8a24ea08cc119063635dc0008af0845b0b1c4964225926224a47ad84688427021404b8db504c624d2107ce99050906c638d820f0362151c2a28a4503620e3c2a28183239a0acc57389c2841f025c0428263132606c6042809704ca060c2a186e083073d1c0424097812e26aa0a4c56f070a1d2204bc1490362060c230809703a71414527850f070e05dc77488fb0c7e295a0c1c183012f052404b81b1070e08945df41b1836205241c380970426074c282850f149e083c50283551eca1e5c4118a57143e151c188420fa402287a0e9cee7029106c60a4850511ed052644d8149010a09a40e9818391f615240c18a528293074c1c6856f012e084c14481b110fa210c0a485490c023a1c9da8c1d1116217424680f90bca193c1368884836328140428f47012e084c27f879b0f26140c234856f071a1e5474c87230e4a1e5c3b1876b146623ec2a493b5183a06c426b848301f202548ff930708862c6c3278f4483a708b4107889b012e05e452782130512021457a81d30fa61f5474c8823158a03dc5298a1b14ad083e107822d8e36226a107c89b0e26293c04b82130e72074c3ee879d09fe28120e9c469045905e656d8448829322642d3886e815f22e445a84890f19025e4a485710eee0b3c0578179012e26b40a48f47149e1c4c465895f0cb221144d041498a0a21a204bc305015e05e45fc8771107215c41c587250cd2030c59c85df0eda208c56181d303421bb410785470e9a141426b8483107a1d0c04b8148841f1ddc16780af02f22fe474f87d31586083c2828818841f0e1c4494179935602147a380af059e1ddc2b881a10ed20e2c5fc8ac301861db43b8883916721c9437786ed0cd2295c2a384d70e86110c04b81790c9e2fd4107409790461d8c04b417982f202141348700815f02bc4d5454385961f4a057c0af060b3d1c5278bf90eda208c3898085059e1ddc44d850f14ae151c4c193cb0d36287a057c0af010a22ba057c777060a2bd43b48ac30a06150c0578a1e860b0b3c7478ac313fe2c0452242cf8eee1da42fa8759060a3d1c3d482cf13390c163bc8a230e3e02141824779919a29ec4ce47598bea1da43bc87870eb21ea6394871f0e26230a3c3c779010a17d43b487870e3e0c123c3c5f50ef21d662b8875914091de62fa87770ae21da451193a5140a3a8c53d875586aa23422fac9ab0ed21ddc3aa8ac30bea118438f88908beb1da43bb875503a6226c50285f513991d565618571010a1d5457a93a50e022724222c3551d45025e5398eb92456025c2d984448eef1dac0428ee88ed72f4c7a34769929226ac3b3ce9d14a51d566b980848e930d5457c41db86e20c6c42384d104f635dc94b81da86770e1c3a48db5107e0cec436474992420cec493473f917e1bc44ad41af8faa0f1c0d747399e4e021238dce8f0109128e3898a4f0ada265447184a313fd1c4e01181690109071e2b685470a0616040e38a1e8e0327fc56189348dc315b47dc46c984c6021216bc2d70599125e323849708f9)) (q (ReplayFast.packedGroup 6 0x46c2ae8871015e14b499240a18aba068c1bd919922fa0284393851b03e62b84322919a81d3021408380e90e1a1cc450287bf02ae0d8409440e9820e02140a480e9004a2cec0a98157836e24b20a9c355025315d40944149820e02140128a1113b22cec13c8935060e4cfa094c2c513d9041e042916b12922814042827506aa00941cb8215152607bc1c18bc9074d037e344862d1dc1009604291cf004a273204bd2810e21009604b80df010a0094083811b135d025e06f8085004a45ac04b8689104249fc4cd40df804a021406f812882870cd48014129971e041413841078aba15ec76b8d5b0751037e0128097010a2e3c8b5857b0e1a0a245498f271a96003c0a885b700be037c08381b713dd041e7c289ec81bf135437f8663137e12846b884df1ce1025e012808522d6037c04b80e9836e27d204bc025171e0a24074809681bf02140128b8f0512037c50380e98aba15ec0d191991dda4814393917d0b1a2b848b1919a81bf00940428b8f1422025e6388025171e09c48e5810b1dda46642ae870709aa15ec14481a30c82028c226853f09621ad494e40259292025c0128b011355025e5028af501be253c0128a0515ea037c1b6809705121c3433180cf0d8e09a49aa8a3916b233e206fca0515ea292c0128a0515ea0a2438686630d8e033c5de8cec815f475c0dd811b021e02ac0ab819500ae37ca04bc9ab0ece02bc4ac8af5004a15cc04b894e815f1d9c49a40978b362d22012c9ab14ae02bc2ae8097004a0a240d1872723323bb4570919b08ce171c3728f7d0ad611144a440979356009404b895924ae20ec3ce84fe815f00340128955012f0d542ba8ea2804b281404b80af136e281404b80af004a252c1b6872d226a0e340d08bc104d227d413c8f9506662612057c36d0512135438f8eed239648143948a1b012a03e4085919b226a077c975862502ea02bc06f891b0efa242a06fc4d50dfe257c4cb81430de6075c6aa40afa3960db439491351dda1c7c50d92eb021613540ba894906da1ca489a84d50dfe15a438f8a1b2006030c4f681430de6338204bca05015e037c4db8a05015e037c4ae80af140a025c06f8e8f0ae6030c53882471321037e8de837e815f025c00689b3001a3a3c4aa800d0ae6030c53582471319025e502809714ae1cac5978fde812f00345028af50ae6025c5208a6d12ae26d452f854b0cce122c0d0838f018612948d985cb0f7620cc41b87430ea61e0422980df040e092204bc00d15ea26cc0068955001a28fc00681a1239603e477680950ae602bc252854b14d646d408388330c4a1f0404b8742815f003452e40a18e4e28c204bc451097902160068a50804b0034537402380e6066a010c30718ad005e13d836b226a0c746bb8197033a08bc0ab9220801b025c00b800d04ca02141c2801701d2060c0108359014200840428dd9002e00340748097042a05a4011839b004a27ca050ce9315550086042801701d2060c0108aab121e20ea010c017001a03a404b821502d2008c1cd80250042235a042c017001a03a40c1809704c602142a380a107121bcc2f493b08143005c00680e9012e098c10a816900460e6c01289d6810b005c00680e9012e08540b48023073600940c18263010a15240508a0f0362276a050c0850a92005c00680e9012e08540b48023073600940c1856d04c615fc2b289fd0b021f4c74c8aab13ad021600b800d01d2025c10a816900460e6c012818304c600842bf88e511a623842b283890de6124469688dc804b0dc45d4815306362b8ca0d92868047005c006809704ca005c0748183004a08b40118017001a03a404b8263004a060c93a89f305622762011c017001a025c1328023002e0034074809704c600842bf81830ada009404280a10aca24bc49b83890e7d028600b80e9004a15240c1856d01420e14378860713e61bcc53c40a1802e03a40c1800d012e098c1124085802e03a40c19275004a27cc0118dd9002e03a40c19275001a025c13189d9004b025c00b800d042a03a413183710afe009439a8b7f17022bc2011c085002e008c0064085802e03a40c1800d012e098c010857f010a22fc45b80250aca0e141d580ae810b005c00680e9012e098c010857f030649d404285650e6a482446d40858042005c074818324ea021446a89f30a8a121c1b193e4810b005c07481830ada00340108097072e09ec18d8025227e241c5e888f4804b1c1c14381da802f005c4e6402384ca025a00bc017004605942a4856f010a00945278ee90abe129c52b865916a21f544748580804b152401084d50a0a229444488b10abe06bc40c4023804a005c010802303a6226a042c3870c022242011c1650a92008c00b80210e8e02140c181690142295c0e387d50fba1d8c63e879d02ce1a3c19840a1830615b42a4802109460e143008a4506be3e6a011c02301424d944528c2102d2244a050cbd30305008e01088830d5e060a00bc017012e099c01180a11e8e05942a4856f0252481c3b187d5180a1602094c56f0252218c5dc91e8825315bc28f885c814315bc01180170042025c26a85052176212428f826310c9008e0128017804604a40a483550ade1c3404b89b9064a1a3c96681790f2e19fc3b1898f149e02843258da11dd2480400b815f043a059200bc4b3089e005c1e988591b3105260428183036e) (ReplayFast.packedGroup 6 0x294a316c6d117b5119e23384408c2f062430b44418d2a110450f4627943e184434a46178302313a1aed02f06ba0f62303c55b0109180629a84af1bc600522fac0011e76443c22f87568bd33e9c04245e590e202122efc57b01091776042855909323e9a2edc39b1ece0212185c30f06162202224c0d901ae30a2037c06f143d10fe21f84488bb30d1c35f44498892287a2e5c75d143d16de77e80e883b7461c0ed45a78c26420a2cdd31b2645161e42393308ae30e1456b87951d320c4c2bb8a8d155e15c45d845818a9e3a1a2bfc2730fce09d2222c6250d0211122b8c1370dd6204c527456f8a4a4f7a2b6cc8109c231222b2c3751135157e65984df1959152e297858a838f0c5c18a81c68a23137c6e043e7a21e4f3206fd1cf01bd041e1f385111ffa0b8c030905110ae11240838579075601ea2a4c3d90dea0f5a2a3c587010914460c7807d031e41447fe85e721810f9e78b8ffd0a2210fc1f382e30dfe228c00d451185c6063c979851087cf3ff417183fb07ce11222a2c07500fa016421b45438cf617347f584bf088e0f6217dc27b07220bea28fc3691c31145628a8a4a8a2f2dec51d4515939a1b1c52b45138e5a097a287c9d314e21b1c53041ed8aee07b20c1c15b0dee0a0c7f68182812302441a9450b87322ea40e7815d1d55141609e88788a0727cc4b689e489ff45844f944d78dd2242225ec5a1280d12ce3fb9040894b305482144a38c5e291207fc0fb01fe23fa197c9d301f60cba0bdcc5102f63102249d0670b1512460448014843b12dc10e448d8ca2176a244c74107ae00c40cc448786b2271454c446981f20dc45d78b850d821ef2233c60b1f2e1842230ce4508c2394c3438e4c88c3391423086851c9511863418e4488bb35740bf8c8888a7114c61b8cfb03fe33d2229c453186608046184453841a33ca228cd7b27724ce463d44498892107420d84051939112664d842108163992222cdc70d06374a221c6771b0508f611e835287df319c0bf8d4687cb351c0c08da28757149486c42c3858609ec19443a387ca39021c6c4dd09be35ba1c5ce1d040206da1c4c33524650e1e2ad85c0861f0c5c18789d886ff28dc37989e286bf0e0c1af4375987a06140bd8c4486cb406403191f686bf0d6c8d6435d8b9a1452027d18f07ae19ec027433b8a4e4252199cf7f1fb50cc602091a483570d640d5432f93a603fc47e4311870a1172184c4a7095e04c2183c57910490c16215904685ab163c3d78588859f13ac781853e85970e0c8838bc483e70d6c1c28573062e300c2ec92cd074a07cc8e342c58aae162a15dc26313050ace92e901703f10ac63428d46853703d41a9429989a235da14ac48b26750a162ce92c4830f0a140c4818718750a1662581851a2509de0c8902c84db230431688f484972464488862d128505f60be893e849323144b088f0848f0d2c00082ba83730abc0dc4245971e0212116c435247d08a62198f8c844b061c0f5421d882a3bdc3cf421389be36ea0f9c6170d5a16cc4bd400d801a27c20f5c00d0f45075e006851283a7003428b41c7801a26f20dfc00d092506c609086db099906be0d781b10402357c26f8e388377082c1028df4836f38ac70581fd1c9d06c670a84df1aad06be6a88df88307198c75d41798e1e31aa0b4c0872471059e059903282cb157475e80e882af15e437341538af63d9c5aa8b568293023c26241438aba2d72094d13707e6422c9ad819482370f1c8988715099103de0108a4f23e2050c8f740e98042293c042857901ee21c408d855d01d103de0428021149e15740818085025202142ae811b004203dc52741298042293c2ae849f1fb5046e0428021149e15e4033861504e90426236911a820f0034515406781be098c06f86311d1e00845278adb010a15e42ae8fdb1526162c396849f0042293c0ac8011001e04241f580711c5e033c830806681ef15e42c587a50e61037e042855d0042293c081808501be15740108a4f0af203a6398858a81bf0084527808515260ddc2ae8d4b1d1e06ec7468fdb0af245f459286410e0e003c0108a4f0346127c226810907d601c414b843d16463b1a010c0210183473c042402180422732057c54d27a902862bd8ba6812f062c17b402586a644ac7c18ee5059900860508af5004a02140608b8f015e00848ac80f92276025413380df1306025c53089ef0c5a1df204bc3610d8e15343448097105227cc3bf862d0451037e13180248043257401089f48183028457a8025010a02bc89d809504ce2e3c2ae8263037203040748959129e037c48b40e994961a24165882081830db489a831d004a098c8ac810b022e03e41c98af504ce2e3c26a895d1322075c07480c119961e1494b9357068e0a0c37d90630bd609840298db2818326441338a7122760db42ae81a3148a146c32f9049091618bc0608b95011635ec25885830a7d03a6131899103ae0d7418e80e919964a5c9ab82770dd620bc14a40e9932229c4522865f0c5e37f2057caf504ce1cac572801904c6380489440a1810a00940508a0502a6055c2bd839b039e0b544f640a1804a0214074916b072e02845028a5701ee041c344894f1e4e02bc48b8f6f1281041e1c28355105a1e741d140f7810a00941cb80a114ae099407b80af020e20045194107848a189c4be40f7a7421e5c41180f6815f))) (q (q (ReplayFast.packedGroup 6 0x163c24c93f104d2099c57e8a390abd04fe107808503220a8409f82e10af221c42a442e1854204fc018807900b2083c042818f0322293c1df86db10e2126429686e105c104fe0c88085041e0a841ce867705fe04fa1cec557216614b41d584a70b16422c35186ca85ff18548be87270a5e15e49ee858f167a422c11686ca827f0a841e0820f027e02140c781910a220c6c17f810305c10bfe0c8813f0782144418d82a1010a063c35f82e1949e422c156c6ff077d0a861e0820f027e19dc042818f03220c0c0d3825f09361c9c1d5868f16960b8417f821b2166144418d839d0a5215644a782e70d824af415082ad00360ccc1a98b170cfa0df491d83a512850e760c88677027e0f04042820f04be1c9c170849b075642cc288831b067601c40c787a5149e1bfc00d83bf162e19f41fc838523b648f434f82e7216224f2170c085041e126c1d5825f0e4e01c403983c1027e063c0c884270d2a293c1df84bd0dfe164418d89691f7a0b8217fc13f078206440c78085041e126c1d5868f04be1c9c0d3807100e619dc181839d05fe0c6c28b8c7f0b12289c331854105ce24cc4a8838513b9145e29184cb0a23198c301439d8936097c373869f1e650bfe24d83ab073a148c2bc84cb05fd0e7624d8c7f0b1214a44a782e7073a3e7413543c1841e19dc042818f032215ec8b59091039e21c430a8053073618848ef8c0b18fe149417f8fd90d2a4af41738a01135e145c47d42ff949e1bfc3f0801b077e2c5c33e842707f22dec8ed82e706fd083e042818f041e0bfc848862123bd0bfe1078511027e02140c78191052607545b68d1d0782150c4a982130d5e0bfc00d43c183aa253c25c84b71bae0f046d6451d9efe454a0f5c58f1bb6348c21881eb1b6d083e0398085041e0284139420f841e02142bc818f032219dc09f851102ae01c416a842b09ea12bc5a5853509061a5426a8073060605dc034851d1f3a1c0404a89350e960cb2380c4d502ae1bc404980bb23d622dc04e89308a3b043405b86f0841f144409f8085031e0644527851d077e10ac21383ab00360c0c16a85230af6132c60d820f063647e4301c2e7129d083e58b832d041e1e5228ec51d0c061bfa0d3c1a9034e2d2a301c5110636063c527821320d601cc25e81e5211e180c26f82011a79180e1008d8c8a2302140c78611085a10d41d587ed0a0f293c1df843b897a40e2170ca270a22352209fc701006210ec84f818f087604fc8458507149e0efc0e08ed104e604fc2838f9f0dfe0b84301470f86e22dd2386c2751da61cc2380c7010a0e10ec3084701827e10ec27bd08b0d9504fe283843b010a15e40c781910a961afc8a9813f0062152423690d11afa0b741ed93ff095a167413a86e50e6104fe04285790876141c30886cb229e13dc0c7854b10621afc8a9849f241a1cc409f8ed304e91b2e3658dbb07fe36b237ac415069236aa378ccb5198a087466046e586f236fc5ba46b5881e371a34dcdb7082a376a283c6e508761ad40c7869b2116141c1df46e588761ad48458085031e064434d8213077e1b2c01886db10e2126429686ff0dc312f42c7831b07b61c9c259904a8db712f41ec469b8d6a1a6c505454980621522365c409082a36a235ac43b010a063c35a469b887602140c7869b0d6b1ad4364d1530d7f14947bf914f0fd91ad6354854a8d37293c21d8677060615d40c7908b077e1bac37f86cb06220c6c3aa443b8cee23ec502869b149e0c0c21d451d8856109c216851c8d5f13846a2469b8cee02140c783030d3623ec0ab80690d5e1edc241842b09f21bac4fd809d17b22aba357c157070648ec51946ad8af2163c2c5842b24491a6e0ab857906061e947e285251efe1bac34d86cb15b21d844fd928d140d1a6e46f8ad924991a562bc90d1084e0eac27a469189c232da2a5c5790756271c19945278a4e152a1cec323073a0a8415683528d1f4dc484d83228a8715e42a191748cef05940424621831e02142bd81cf07364b0c848421384263512301c261042a09d2283c4bd21050fee8a784f683af0fec0eb41d387f6074a1e1c3fb07850f8e1fd83e2837f0fec0df4417882e287a247c603143d106620c8a1e882b105450f406d80da287a242c485143d110e2478a1e8827104c50f44118822287a20ec41d143d10862838a1e8817102c50f44098812287a203c407143d10162028a1e8807100c50f44018802287a1ffc3ff143d0ff61fe8a1e883f108450f441b883e287a1a4c41b143d0b5e1a482d6871b0e3431042fb86320bea14cc6910885054e18d8298824b04940a9451b842a146a2dbcb710b6d15860bb8b98836315840d8462d8ac218b2123c33d048d08a62e182288cd3181c9d9443b8ae610ea12ec39704b9199e0048bce8433305410c4665a1164f4c220461787564b3a2a1c5570af2204c2538ea70bee132c1fa80090a85103e2078a1e88bb185c22e46599b3a384c6d0450d8a1a287a0a7c4a7026a3fb40a780b8839307248d946219ad6138473744a38c4214fa249c5790925092e34c84a282fb092c0be46518b223f6a277c4e909de11c2327c5fb00ca15e41fc444999a2112494f8cb082db01549318f7b02d9192e786858b242e42e2322c19d02e6226a0c3caf30302061a2b2c1950ac90c0629c85350ffa13a4180450b8656142c194463f86161e3c5cc46319c4a) (ReplayFast.packedGroup 6 0x12bc0e7920d005604cc2a241d182e2056c0ca901d165242349ad91f907ea172a087c08502e21c9c2bc855b0b12127c149815b021e129c40991750da21b5c05c86f9229e16a430482dd088e131c3748756839f0214149815b02074074081924282e302148d181cf063605c433141cfa042056c36441138226454c0ad831b19de044c7ed84f90dee21cc0e7849f03a2101c39841d1891a19a20e7c1130636056c67785791fb621c435184890d95040e0ad8579063633bc27a853509f2044c3648873056e401c26881030636034492f9287130e0d0439886230da5049e1c1812682e3156c8a941439fba15e40ad831d27c23fb40cd85f7060903160628aa8824b28e4676407780aa01da091d1cf00cd04462b983851d26464a07bc38b1bfd037e13d831906d24de428f40878122128a029c1a306d20e4413d866d1ff20224824400d810a0034122805319c603a2029c00d1d1e09142b3805307521f3489c80a5174209aa029c00d0af60cd40e8928500a6021c2be4053801a014c24c857c80a70dcc0069099066a15ec0e780eb024a3a3c12281710b190036122800d010a037c2ae80f6801b02140068143024604441d08373227215ec122857d0bba09ac05187290a1600341b99139028604441228123074215f42ee826b046e014c13c451980de316a006c89b001a01ac28c457d848a15fa28cc053048a14640b187228a330c8462d81c7862e1462006c2450e6a226c0e38739064201ac62d8f3d0fca01540e6857d00191ce644d8245038e1cd439c873f00d6316a39fcf3d23da1f9239cc24506551cd60428e8d0e451ca62ae8345067a2d5c1d44723848a041413a41259e7e1304092417188f61a7c13a405380a6015475487e51dad014e2bd9091039e014c19a928280ef155c03b8e1702e11c7e221848514851c6e1c1923c8abf433c336441b8abe105c2058da88807100c64a840b1cad10663fe9164882716143fd440398c2100c6dc42c385860caa208c4190836104c2088c8a883338cc64484191c85106e642841b1c691c4e9e18e9f0f2a2e0a388d2ed00c60dd2380d13703291bd68b2907d226e3b6a374cb61082e0bca370c58f0d4a3eea36dcd5318a207fc6ac46c7a26e172a31ac715229118be31a862e8d8315e4784807b0fd91afe22086a50c4d1abe7cb8fff088118d634c8a568c5f290c52a863513010246048853e8c2b19143a0844085c31a9421f426d8b3e0f4422642498492231c317826c82c3102462f41138d6a02142ac869b1136155c0b0811322362bf417041618d36226c0b0806f00fa0bce30a8c6282c30214179858502c21abc6db42f38c0e021435f839f05e6163a35fc6bf010a1a6c44d855703d51afe04285570ab20c649cd84bb0e5a18441d246af882e31aa179c3a50d4a1cc20b0c69b010a155c35a860704f614ac29185250d7e42fc0b084f308024ac417986f90dee2e7496a821925a51a6e042815b06361afc0cd43a58d36161437a83a4880f0c6c13d8369130e455c0cd811d213d100629185250d5d0ff620084071b5a0ff46dd44078822101c6d446b58aba0212357cfa909e510066dc8dab0802371a34ac55915a11a3e10a83970f1e308a344cf7514a5192e22f84c48937126c04245dd84ca2b040af8e9a837b06f427084dd1ad1032e06584e109ba3372146c28d1a69032e68584df19c1021e04385dd019518861a48c2a8c2b105462e46038c06340c20a8d068c070ffc2048d048adf32ac2048c9e8abf317c1ff8c5c8a93102c20f8d068a8b040401591908a873e4409940218042293a01bc03708da3e9228bc21b042a02c2288c40907fe3982265c2410265115e365803b1b090fee75f856f0af211c49bb43c18ebe074a1dac5790ead033606780cd00b64fc21d7c2df20550e9635a8dac874712f442642a98552137c1d1439d98b605fc69f42ff8a8a1102133caeb277e31ca0e0c1c1010a1264133426995d242c40218ef284cf1cb42c741c1810a0704042824508ae1ed43968361113609a489d8267048a3eb403582fe86c315741b042ff85fe44ea1b0c02122a6293a17fcfd3185d0b860bb807d00de309a0e0c1c104d2099c28982e114fa1c7c4ae8917117a28e40368fe085c309a457e80b70e5a33320e0c26703821cb413482e10932163a170cafd177a4c32162c369063e4cd20edc39703b509e641a91511f9d07ae2868a08827f0dac89a4101810a040409f819102ee163c21a81ea827f0ee409f420f89f210ac19941a18b1e0b14218852d2165063e2ab872b06de192c2c741678856109c86d4101827e02140b38611041e0a84247831f139a063c183831f03220e74331915927e20c74080836105c222f447f88d90dd206841c7868904f239d417f8821075e0ed43c588ea82030404484439d8aae3a9c25389691025040653181011a390b86183831f063a063c0c8829305c2198c1ce89ef02021b1c69b439d8322063c14982e1060609e497f8a4a85ff063c2bc83fb09e90b862bc85570a8635f4253922309950a8609f8085041e0c1c2bc8167063e06448ac831d031e0c0c4e9890513e629c413c82a1229e45d497f8a6085430ee428e420f82ce04fc0c7908b1dd60a841df820e854304fc775908b02ce18440c7838d149d083e2478a6682cf04fc0c8808522b2063c39686c921161cb42c7849902ce4fc47688a4f0e5a)) (q (ReplayFast.packedGroup 6 0x1a3c32981e503721b942f882610fc631b20dcc08503460374383812306ee060c347917d04c60cac17e8b45113615841438397042a158c597929d098e0bfc1ce85830fc635f47cf82608307472c06e4139887a172a098c1af041607f46ac4119950a2a2454e410b9bda021206ec265010a098c091889b0e620462061c75b1fe502d686982ef08810296037844301c9014e00a889b004a014c044c421149d014e0128085002a07040528245018601f4308808900fa226c0528c450272014c747871f093e3182029c07d014a2a048ac913b0066157409280dd0cbe02d4632808b00a6140a06ec07d0c2215e42c4846d05e5030e012808522b2134c89d85790aba070405286110b12165c179408983aa318a012c085002a226c2ae81c1014a0db4122802504c6022406185790b16034424083b907ca267c63340c3949e0224042913b004a08c413180151136456401981c1014a0db412281a301ba0ee41d687b30a6240ac7fc89cf077a04c406182d902dd030e3d985310b1e091424080cf01a245641b681a307de016421893d70d6e0b6c051ca39019502260428015113644ec012823704c602542ae915903820294092836d048a022458280a31fb615e4241858b01a203941dc874f1d3e042c09b92e88147293c06187e1156209ec18c84bd27310226042802504c644ec04a80a50112028c52780c30fc1028e04280152276009404a855d014a3f6c2bc80a90906039456c874e8113021400a889b22760094051826322b200cc2ae80a501123f6c2bc80a91f26162c3f683b90856060a044c095149e030c4d54025810a005444d913b22b207040528125048a02245278025037204ec137824b05763f4c8ac913b006607041b6827905ad0aee0198c4501d6391c7d890291bda4baa125c36d048a2c14558827b06320e8a0dcc085004a04940448a4f002a226c8ac913b00660704052836d048a09bc0dc82d705762c1412542d7a1824a0c3f18ea905fa46547cf82d685770c1415d849506760c5215dc65f05750c561e38f07088216fc23343058a02253a15dc17d12460c5464641b9810a15740e081a3048a0db4092913b22b20054012826f00660ee40dc8bdd0f66197c7d58fd30a3605f429891330bc63b8c7c381f484972ac413d83a281bb0344067848107ca03ac0b68c668187030c06e9176804b07041378393010a456489d80330aba0db40d1824b23422f743d98fab27564bac28d853120560092125c089002a09140b78a4f113602941b683b90dfe060c9418059077d022604280151136456489d80330aba02941b682451fb615e40ab8f5f0b164bac1dc808900a63cac9418183988a06041ce410b8c620f92044cfd3150100560429159227600cc2ae81c1024a0db40d1812306c2473c57a80211fb6042c1d883b90af23d7c00a81571c5e0224182818302b6083c21a92ad0a6e198c0e083b904de3f349a980e9038209bc32f83b90a1e0aec1258c96860b0084019829711d604260c592ac802b15e41dc83b10826013c08488eb0112379c00a819b00b22cfc36542fb80be1dca052c08500d6226c1b083b901490a5e3318f5f0346412432f849f01120a5a052c06b113601a4010855d1fb60d840c185830e5a44ec8ac803302462bd48e7812506da068c0cd8de7014a022432f866300663d7c034849f07620a5e475853f0696000414b84f308520fa421185d318290a5e3098297182a1bf435c808684f30ee45ee41cb83122d7a029c57922764564019855d034614fc0298308837701a40c4839c8307008418e9020824b044c042919b1dda0494237858e828728e467541258226070477681250ad21c1c1b681a308b2412480a808902860e448d0913304dd050e08981c123963bb4092856906da4124044871d0e0e068c35b91c106a5049659781138e560212052ceff216a1f3405280eb1f6200540ac8020821f156c7e141038b921dba07bc4af0fd9008e0ad804f09361c9c011851322d60cec067826b01ee08dc47740f7809e056c0cd8071156a0bf437c86f70c92378c0968ff1050203dc1c482f681ef019c399857903064d448698b0722d6033c087812480cf03dc08181130e62013c0ad839103362ad40a1807100e60bec80f828104de019c0994113863a1cc2081c72f01ef013c0ad808504e60c74356819a81d303dc0dd81b6809f09e40278f510205013e13c82930206013c0ad85790b0a0c140808cef156a45d43f6802d022614d40e580e90b6e070408486110d950c1613c8103060a040c24c827902b6066c18e804f0e190c16354849e84f309e416ed1a3010909e60ad8279010a0d848a9851d032a066c200869b0df24d6c1fa427982b61b2404241038206073e2c780848207056c08181cf03361004136cfdb0109074620e8405081e324a0e7c15b02e3152c042410f8e4e1452081c15b02060404677410382b63cbc08182fd063a37cc7bf8333032a1afc02787330e6e4abc5be41038526056c37c84ed09ce0fd400780091f7e11040818195021e11c4239816597e20212087c74107b209b4262410382062fec20f8a96820710741a48a9a809f021402791bd0286040a027c0850af205c402781030dc61aa43984103810a0a4c0ad81030cc5013e04281650af205c40ad855b0e4e1c5438b8589093e043c0e8804f039e09e48fc90470fd9013e018804e84f3) (q (ReplayFast.packedGroup 6 0x212259c9a90109058e0b18084895f193c04244a38c2e02120abc157010905b60b68084893315c404244959de60212249d0b1010912467de8084891b149c042448990120212240c73b010911c6249808484430884042446f97c60212199c3330109119e8cb8084860f0c1c04243a18742021222dc65101090eae1d5808486770cec04242d585aa021222cd153010910f6605808484bf097c04240a181420212209cb3b010910466d28084881f1634042440d904a0212203c81b010910063738084820b041404243e5981202121decad101090ebe596808487532d5c04243a397ba02121c5c40d01090dde753808486bb45640424351a7e2021200cc01901090d3e9ff808486974f5c042434595fe021219ad3cf01090c9e8de808486332b940424315a2fa0212184d13901090c1689d808485ff45b404242ef9f760212172d16b01090b6e848808485af3b5c04242cf9fba021215dcfd701090a762c8808485233f04042428b8dc60212143cf13010909e62bc80848497155c04242498e4e0212123c72d0109082624c808483df125404241d58b1602120e5c5890109071e2c280848373160c04241898ab202120c3c40f1c6106160c28db907fe36aa0c2c405081e36a20c0cdb9069236ea0bec4050812371a0b5c0850aae3d2a086c807010902fe37989f4808b03ac1d780330921009604285310a52162c29d83510a6e104c0228025010a1c1c29885290b160d4429d85370826126c3984081977613745e54045810a14c41a8853b0a6e14a42c5841309361c1c05f80850a620d4429d85370a52162c2098707008a02040008709021a3adc7e792f51655043604287070a760d4429b85310a52162c209842b08624a84264818b024213d452780fb89660efa022c085010214c41a8853b0a6e14a42c58413093636943838731008a10ac21a8073021a03ec0be80b704c603440b5417d8e0e00041a7853b0a6214a429b817d0486098c838816a82fb2bf455c8abf04162b3207dc0cf04c603ea086c085068a02848f7840d01a218c422d8a4e808b021438385290a62162c398819d008a00cc08680d10c622dda086c26315fa29d455c8209157d0116042819d033603ac38385310a52162c39880010e161c241a58133057a01148ed86df0ce64e5c086806307f22b6c000853b0a6214a429b80fb04c61e240b5c63114722bea07dc0b701f504360ce819b01d604e40a2803b057a04ca076cbeb09ba3042040c0850a620d4429d85370a52162c209808101da10ac0868247005a14c41a285371d52430427a9287055a293a086c0850a620d4429d85370a5204342c540ed81da226a086c41309362bda076ca810cb6072c0bf8b31041a07fc5b78ffd16b50206042853b06a214dc29885290b16369444d8413093600041a78707010203b4585859b025e408c12180fb95fa2ada076c18515010206042853b06a214dc29885290b16369444d841309361c24383842b0862020495080ed01f64d0408682911399043604285310a5241a42c540fb810a14c41a8853b0a6e14a42c58da500020d3c92d824281db1c1c32f8b7312c6092407d8b0a8103021444d85310a5200041a78351068a1c1c29b859b025e4bf40169023002603ac07b824316ae293c040810d02fa2b3a06ec4d71399020609d8b3080eb15843ec4065810a15741bb83a9010a02040328377042a01d41cb89cf1ee501d6040806506ee01d40d181f90b4a44ac7804081810a048c131837703460d2c1a280dc80cb0214091826300ea07bc4dc832100ca02043f381b8810302141bb855d0752021403a812301020024032806106121fb2040c08501023dca06ec32b042a345c1a982650e62226c2b08bcc8103021403a82630246004497984af01da03ac04081f9072e0a1c93482e504ca1cc40b5889a810302142bc85f90bf613f203ac0850246226c042812301ba098c19280810fce01d44d2816b1e5605bc8d18e0e80eb099413180750e6105ae6b1818903023152040c08501ba048c1bb808102d64a0c02c80850246098c06e8321149e226c0e381839a7e137c6cd416b810a037404081230aba15e4054802d061213d43d08fda815302141bb91828103021409183770fce15745d2816a80eb037404080850fce060c04289d102463b1403a805901521fb20c1c08513a2048c131832513721f9c03a8059037102060428183024603741318325137202043f381870373293c0b786ff0551061e042917d024615740c385c124da1d145968ad4830f02142bc8707024615740d1813914322cb49f082cf001e3cc20c1c08502460374131832522fa060c80890d318d9060e042818302460374131832511361f9c0dc859d0bda0fa40b781870fea31b20dcc0850306048c06e8263064a26e4040889b0e0e1f9c2ae81b90af20fac0ea8641053a0a2a0eac0850af21c1c2ae81a30ca6129c31686d90a7e16a42258f2283730214091816f0739060e042812301ba098c19289b9010245f40c181d5064e06e20eac0850306048c19289b922fa17b40dcc49f0821060e042837714322acc1ae40dd81ba472c0428397042a03740c1917d03723fdc6008260837302140c18ea902460374143837703722acc1de929d00c6131c09c41b9810a048c56a418381ba481404280dd22fa048c131832b05fa2d141bb8707034608541cb8c770306) (ReplayFast.packedGroup 6 0x65c39e84d124bd009e00f8003075609e4014802f217e01e401384f2805342fc13c801f00060eac22d810109e613d47188e0305ea07f4710402384f2007c00181cb0c0e116c00283ab021213540bb828d004610b42798b9d1b7236f42ab8dc0804f17142ad84fd2071008e002810109aa05dc01180270052054c923911d1b8e039c6e94153819e28e4674402980e602840e084d502ee00a488e81551b8e039e2ab8dd68053042402685cf04ca44b2013c02300e609e40e586070a5614a40e781090202009c92381971bce00a402685cf21da0a948968eaf1d8501361738a4a80530cec067826f046e378a013c023004e10dc1f48279039614ac0e7818b041e00a413986fd0c261aec117912c8053062c01183ab004e144c03982210212040426a8177005204cc0738d451b22367c02682c9078100a613c81cb0c0e14ac29481cf1fe20ad4151821b2025009e03982790396181c2948101156a019c16a826303be0ad42684023886e0fa403982790396181c2958529000a088408481010046009c0ad8ab500ce083c1cb86f705aa00a417581530abe0adc2684153839e198c2e983b7094900a61cb8d190e0a04ca013c00502a6008c21b833b09260eac08084d502ee144c01384f1144a06dc25a81d70f8a3c2c1e18ec1005238220dbc2f1036e325c6f88d5308aa0b244f042f19c96393c22a8edf08c2290a0dbc1fd192e06dc22a8edf14861a0c7144027800a054c13c81cb09aa05dc7bf818b1a3a12dc01383c30f4e1f1c0eb41538b7a16d47044023839e040421b83e900e609e40e586070a520cec00283ab044204241d2818b041e0bc437b802324be011c2e9814702a6198a023c5a90cde011a011cad30046054c68c813285e304041d582f0874b040455a82f18a2623ba146c01f0006116c0d9c2790396013c0d990bf074907ee0fd828c83670eac13c84f30b4e1b2a00fc45b00aa0164038804f0ac21b2a001c101000601cc027802f003e3c2485f88ee803f2cfc080807308ad000e03c842b086a000c6dd817709aa040422d818b003e379c0ad82790366082c70182051c4201ec92e8c0f04aa14d42ce8ba307c106ce0bb84d50202116c0c5801f02b601e42d7821d03a61f243f782051a52497462c85d51a66492c340820b1a623d4c692401f9c6238e410e8d2a8007116c03c8435085604240808177032e12b488e850f003e000c6cd401f80f210ac27685370a4a03dc27c8101032e069c39e82f1003e402c26581b30b6d143e2878e590b7239b2287c5af0b5a396a001c4d51b1a081472c8d6b1cda013416484b503a60f043e280031e160f0a256c079086a10ac22d8101095a143c2b38def1c0a08146fc456780f210ac08085670416366a287c42b01ee2d2c27685370a1e13e40808197093609e42008435034e042439e925f0436402c0a385d30e32197c1318730828f0adc0a3456780f210ac21a8dba895b10ac07b8b4b09da12b429b84f908b610d40d38109020215a42b88e591c7207f4711873d24be0bc410d90530ace39b22b8c42b020215c410582011c2915c621580f7169613b4256853709f2116c0d3810902021cf492f82f10436414c1058e310ace38fa2b4c42b01ee2d2c27684ad0a6e13e422d8435034e04240808e031c0a37e41028def0e7a497c178821b20a6381c2b3c4b51495042613c824b059e129c6be8d9709ce042403c445b84f2116c1678d7d21a1116e01885670ba20d3c22d4567816235e42b380b10202366a2b3c2290162082c6dd40b1806201642138078811708dc05880b70116124a2abc5571d81158e519829594a623ec1ac82948ac313e42f5827910fd15764f289ff11e628ec5228be71391156e13c854b05a9155e77a81d28a971a940e742bf84f20eac0e784f3057e170c3529038857f09e41d584f30a96184c1678279075613cc1368607173a17ac2ab854b0dfa1aec307843902020b0415f83712259155e13c811d075613d40c585570ab310e420d45578b86116a2a5c15b075613b229dca330a4f295c5298b8d11f507de9c892aa839b292c4c188fb0b0228120c8c18903523b520afd38f11b9040e25384e6800b073c1368607031214ec13682cf000a149c0e78625044211040c58333200e057c0aa87750205057e1d58279000a062c27a83330bee09b40c486070382197c13180670c26450c37e415584da06243038541044205544ff8a45150e25020aaca0511f61c6c4a441038316064413c802d02be07340fb9329026500160aa85c702060014080826d0312181c167854b23ba3fba2a5c77500090556081800502021dd4160410384da06240e786070a7609b4167800502022ad40c4810307560e94039851322f623ba002c19502aa152c167826d000a4d241678f11195d152e0e7826d0312181c220853b8d2e030a293c03b0009147e18d818d023a0644199861308b61aba28ec1cf08b210a479441879cd6102c653410f821e10140c3410f9c660ffc71b4085821e021207bc0f70109008e0118084870f0e1c04241238246021203bc0770109145637080848a271b0404243a5874a02121fdc3fb0109143e356808482cf059c04241a1834202120c7c18f01090d861b080848a174f84042420f841e0212281c51d010909a6134808489fb144c04244ed8fda0212273d0b301090ed61da808489af1a5404240cd819a))))) (q (q (q (ReplayFast.packedGroup 6 0x177c172843d010a179414586ff0a82017403980a11eaa006c3f0867d017e2c5c5bd8487175e12e41bf405d83a2015c21e854101ce0b9437f84fd0cee067407c805d054e176c00d867d162e121c3f0405d80ae0b9424d85df0516179412f86a508824464657805d17d9074602b825f087a150407382e50dfe126c2ef828b0bca02140cc84fd0cee0c0c08086a50882446400d867d017e2c5c5a1832d0f2e1d8c9138a73251625f42ae8385012a11a20ccc0e7149d0616125812127010556124825e81cb144472e84151cdd015e02b820901ce00842418a3311f607042a9809d140a4e8c3b2875300da0392074c417083e1b6a06cc41d07c20d242708c5080f3114406c845280af015c33f81cf00f20a84170407981ce4f4c84580e7039e055422080790d3e059203cc22f0f95015e07380570cca08ac02bc18501ce293c0cc81d11e76075c21f80310b260f6403c89650b9a015402b924501d206bc1478485138507460cc817d03a200c411441d182aa066421f83af0d2e05920ccc0e7103a40640588c6d221e434c09091370331061607381cf0756092410881d1030a065c2739191005e35ec11583f723b60b040fd89cc84570a940e74185a37e01640c241d183a211040cd80631e8508460738a4f030200ec11482110456066a114c33b039e055411490a90d2e3d12115d137087d084605884d3037a269c0be4181833a00c48c8415582aa075c0bec17d030106d679981ca8367152c21f415581ce00840aa93bf07e50556073802105d606242f4881d27a6422c59b8265046e041e51c845281cf09e42f2810701ce05540d986a9054506ce35482ce82ab0b7408380e707aa16741eb800907ea041c02780e707aa184c23840e782aa041c15a8155020e039a0aac6a7020e05540d981d11e6a041c02785a7066506ce08381b282ab11040da83fc81b3035c06c8620820f126c13c82cf0756055c08381550336056c10884412232088603d8c6c8423126c2a5415589360eac0e7807300060f7c276815b0d4a05520dac3df0005041e0ab849b059e04040838333036a0b94108861308823fa41ee41b589360b3c0808107032a073c28f83ab04f209b4294815706760884115931b036908ae65793490a85041e0ab849b059e040410884412232041c5f64211893613f42ad4207999e30b41038cd8813f027c23c81638382281204fc09f070a48f4519409f91f6027c2418220813f11e40e08a05149e15cc24184611136068c23c867f070a058c09d93c30eda3a7c3b8877b10461e5441c8a33096a295c3838249062a0dec8cd89830c4a027c1ab8aa7233a08ac56b830f1356084457889cc82c7293c0b18a570492103c4a44163929228cc40082c71306058c4f644b58aa22c047c49251242232948c944ad8226073a23cca330916294a230c2210041116e22188ac88af12a4359849088ab177c55241fb83f63922216c16118c510666208409187d105e626841518a1101622081ef0569045612581151a810a66253824b04f2365c6be80788287370c1318299080a050a0efd3091e920c7c0ef4405838218c20ecd2e11df60762168c27505a209ca201c2550bb50fc60c4845f083102a60158fa501523f9a1f0c349083a32a21e1c32b0caa0ca20bdc349083a05ea1e0c73125ce0caa1d7c3af193e101465143af883a102c73442f388122d9215ac2f3083e0ad21d2c98721a50bae05983f2856f1a7c30882eb056e0e9403e8440874b1a7c24f42f1805a1e82175c69f056e127c1fe80050cc90ade7fd82eb056e0ee424f8ffb056e4ddc12582ef075618d215bc69d0d2e0ada175d1471ff61912173caeb1f010ad615a82f285930b2426e84df1acd0b265a78d64856f10fc220822f26ed0ad620b8dac82c3107c0b042a58d4a0ff2151cf5907aa164c1eb859d0c7a10fa14ec2790496385a146c18908f611e434b852f0a8d07460e88402845f0b3c1f8866484534e54114803b0339087602a8ca100f1083e0eb861083bf3adc8ed41d78d4a1a9c0e7410980060f7c13c8189080200a42538d970a160ebc149808a81ef06dc218810901ee040413184fd02a6083c39e861303a744b447740f78202069c039800307be056c55a801501ee13b40998537113906de27e815300e6000c1ef8279075613d40ad815482bf0e4c0e382610ee60edc012853e82ab09e40e583ab086e0a7430984f282a7000c1ef8279086a0eac27a84f302b649b20a3ca390c0500a6308802901cf000c1ef86ca805300c401483db009e184a045c2791bce13ac0c84029806219ec114800307be13e40c58a4b0812347425c8dd6804f033c3188a391a0233dc1058d0e80470b3c16e84a7093e117c208401f802a19da001c45b003e000c0118027082a17fc13c81cb0a820cec00284930442040426a81770052367432c8da1043a115452181c113fe2dac479402984f2072c3038529039e042426a81770116087468d818b041e08146c78a4b1b9a198c0a38028811701cc13c81cb0a820cec0028493044213540bb820501161a143438ddd1b25022e0e987c51e1641143e487ef0fe616bc925820b0b2a039c663808b1afd039e22a8557148618e431b81c122de057a013c023003e000c002845b020213540bb828d1b5636646d785ab0d0e074c3e487ef249608142eb8d8b212636c2011c45b0046009c6d640298202) (ReplayFast.packedGroup 6 0x2c02b843a802b00542f6800b009a00740cd4067949e006c27f80bf0d32197433e404d82c610a4005836502c6109402b8429095a077c1f285ed063e002c0cf935b07f1002e02b804d0c22013402b810315b6019c18f800b049a0ee41d983ad0912147404f814301161c0c90d826e80170134033831f001601ec89e83b90117055c1b081cf0a3a02dc217847e80f7013456d814280cf013402b8153033a019c2f7807b007220d203dc04d00ce17bc02b81530702013403385ef00ae054c56d82631b860552033c04d00ae182c2e281530336056c1598834809b005403d830700ae0134027806702b603da026c07b060e013400183df04f2092c00b84a709b6142c0c58c42809b01ec08080570212013405b823704c6417c477404d80f6024403980710116000c1ef830715b6030413180cf0c02043427692bd03160132060c07b00ae042426a817704de03dc57e818b0de1024603d80570051022e02b81090b2610c40db407b80f60c7c04590d3063a0ee422c85250a262fb2045c08b032a01ec18e81391e120c7c5f683b9075a45042448503234e08d2045c30700f606341ae80570a7601ec0c483b908b101ee0818279033a066c0ac807b002e0da47f8808b0312055c0c8845909d2024409c833f07cd022e03d805701820c1c29d407b80f6022c0cd815b033a0c1c13c8057022a1ad4182836d08c20d84091811707620a5a08ac0eb04f204cc01d8039027213a4110407b8336056c0ce811f00f504163188cea80f7129c13c807b02d620d2045c19b02b20674075810304f2332c0ab8105023e022a082c13300760ad2048c19b02b605640ce810315b609e402b811d1fe206a4048815703220454274821b027209041ed859d03f231b2048c19d0336056408e815b012204e488c83dd0b3a07e441a409180ae040c0cd819d02b23fc40908105060e056c56d827909d20fa40489119084607e451a409183520da422081c70a7e024417d844b04fe1adc9fe85a90ba6197c131911f02a9048624f8614822b09e40ab819101a2033c3188a3909d2152461c410580ae11e2081c529004a09b204fc1cf08e2449428140358de6279200bc0c100ae0484082809f033e050418f8eb7006a11e40388167031e053c8688bf7086a045408186d50dba293c5a5818504c6005c06893430dfe17f42d4821f0c4a06c427f8363017e15541b386311d4906c60688631035734e47398e55044a398a0c2c31f06d2015c5348d95014209ba0a7c10502820c7c01a8eb706d204840cf824b0bd209b40a78a6904fa36520a7c10502820c7c75b807102420eac2738d270496133436e818504da17a40b381a70342067c02b8263002e03449a186ff1b2a17f41d880f1043105060a78140833f15940c1c101032d053e125805708b219343984141949e0414090809f0182050437f801b09420d8c0a7819d06060d6419687970ec62534519414f820a048402b81a102021cc4358827482830414090805708ee0c6c39881a11d6d041608281410242053c0808180820b050408292e7036211ac1d5414f8242067418f819503060a4c0b1810502820f4c02b82ef0372067c045c08b029d067e89b819982c2318c2058dba8307058c090824b08b20664080870103050666125845902c63adc84581839bb610246e2416380ae18420a0c12109ce0eac0a08b3f0282048408184f68283092c09084e70a5a07541d58103032a2ca4363410580ae127c02b824b05fe0adc973812105de0eac18f938909ce00c475b409f83de128a04dc1630282295c18a8983070a015c44d8105027a027c4a4840f11f6026c0d589cd078a292c18b8c02813f050452b83151306181c1c280571136041409e809f11f6026c23381ab149e273428083c51495027e0a08a570c0e0e140828a311466027c0c1814114ae0c544c1805711361d3c338418380ae226c082813d1d3e2a0c0c1414180ae226c082813d028223ec20789490d6a1c4c0c1c467149d050602b889b070a0502082c057048e092452b889b140a0e1408288fb02832d8c18b8b8303e6300c3cb8a4f080e292a082c24914ae091c502835b00ae226c0828949030605045254183848e281408289490492295c58089ab06b6015c44d8577070a19fc2a6826513060c5c5d78b8506224b3436286c30c521b320a0cb0509322732087c39d002234fc087842b0306142c527410f84960b3c2f48a4f02762522008c10f031210841ce8177149e09e40e5829d1f9200b43e187a100224bb46cd881707fe1b3a087c39d084205dc087829d149d043e1ce859302820e740bb810f00b21f0c7e4415581a228e43188c391a02080c67e4141893e04f624d8057113601bc24d805700fa1aa46354025867a0092088c6110809039e1c389f71da502f6068825b0bb5026609e8678810b236404d896a80bb017426e869080bb32ec26f8cd4808f191c023405780ba015c27e8a0480bb015c0aa805709fa19dc9be805709fa19dc47d819900ba04441c183a70f2a3a7c5cd84e302820b2c2ba867f0109017602e805709fa066433b867f0ae60e1445e895d013215549d091c704462e145d78795247a1bbc37685b31d3216c43924099917a25743908916810b295c1ac83a70f2e208c3b1879d247a067c2aa8baf171629cc91585210b66026405e86190ff218e202ec05709fa066433b849b01ce)) (q (ReplayFast.packedGroup 6 0x13240c580fa804f0d1c00c800f002a10d40f7800b004214d42558b4b012602dc131823700ae03441a2800f0202009a00cc1c703720edc1d8800f002a10d403981a700e200940058101009a0d4c00c80cf246e3e44131825502be1af4258801700fe23ba00cc00b05ca0d440a584d9011e14fc07a86bd002e12c200ac00f0016009410780370312422c00a85a1003206942ef8351068a0e5426b804d076e0d4c06380171d06117c3654019841e00dc00a800b001e422c7688019028e003c768801907a211b42e684fb221e002c00780210202015c13790d103020dac12190cf26b5006602b8ee30016003c845820f00420404365803107a2443c2e690d10302427c9ad82cd19790056005800f041e422c080801500320b94768803903e21b2c868929726ae17c41664039947233942048ce880330054005800f041e00dc8458a4f0d960094007803107b641ec22f8017003206940304019801e00c484f800b2116083c768801904c6087437f805b00b900660078031213e002c845805701a21bfc2fe40158016003c107908b149e005400c8039006241ec840805c80c306242ef8345072a135c29f804d076e0a6a01cc00f001613da00cc00f0016422c10781010dfe1bec1c886cb050600c41ed909f012e115a00ac037001e002c5278039002a3b4417286fe802b083c01b8095001e002c5278039002a422c08080570d9600c422f909f00323e7c02b826f0726098200cc00b06820ce41a683bb0df61ae420840158016003c845820f02020dac00a8bd50d9616a4018845f08d61ae400c824307120d3420883ba80730254005800f2116083c080805700720dac13180d117aa16a4365803107b6117c235818109520064121908d0bb100e6005800f2116083c01c86cb0062117c84f805b801e00c404a800b001e008408083bf058e015404283911c361e4478a4039801e48bc0268ed105ca0d442ef800f0316083c005908b0312009401081d507620edc1a980850de6039401883db08be005c25f84cd09524bda01bc057093d0056005805704c619d2007c015001e0ad401b8057001e0ee40e7849f063e005423590d3063200e484687f7032a3d5c0f0403980ae003c01b83b9039e127c0c4800b149e0c7c869803903aa14b47758015099a06341df803f9e2e2fb201cc00b006e003c1dc831f00420054094806d0add00de007800b0042005402b819d033603ac89b843f0272127c22f846d211a00ec0c48019006e04cc1b483e727b206e47414037802a002c007819b226e10fc0128139033a00dc2ef839500b500de00a800b001e066c89b8139033a130402b843f093e00940758037037200e405c4037801e0054005819b226e04e402b843f093e117c236819d00760064075803902ea00dc09f911318d900e600780150016066c89b813900ae10fc24f845f08da067401d8019007d00de02b8f191e4221ac13740198312443c00b8b12801f002c0108015007210fc09c802503de00641dc83b1076e06e40e38145033a066c01d80eb001e04cc02d8f61006d016e01d81a5068a05241d44037802a00e409c8019077206740058021033603ac01d843f03de0edc0dc81c7028a003c09984c10762009401b812d0352021c1748834806f05d40308c6c801f002c00b911907ba0af406f859f1d063e8c2268345001e05d200cc015007210fc0f781390032005c18f91b9223205149d740198912005401c843f03de04e4005802100ae0064172846f06a20d141ca83350296293c01b804d2232016c96182630806197c37f8afd040e13fc05f80350c5607d202dc015007210fc0f780250272002c01083dd026616840ce92f7222900662468015007210fc0f781390016008400c831d027e44d40ce819b016e2b7c19c803b029a04b404980cf04aa31b200cc00b0dfe122400a8039087e07bc01281390016008402b90d300b606740ca83b3075a328400c93c700ce0c6436892f706a6187c1194067827210fc0f790d300321fdc7ab8bec80330064527801b0cd613fc33e8b8d0069016e00a800b149e0efc0758175007f01845f640398016008400a803f039e108c01c831f00b6067c78b806707f200249ad834b1ec62fb2033c59d22122fb202dc3ad07660c7418f81cf004a12240058f17002a018c1fc85a50b3a4bdc1a9804d068a32840f28bec809b023412880cc807300fc0058f17004200540ce819b01d6018c78d804d02ea0e5419a91b9026600e4636404d87220be419b9134807f002c78b8021002a0ee40ce819b01d6018c78d803f031207bc2f484410cce05d41e38ac9026500fe08980570016008429d401d8b424b7a00ac00b007e0c74010819d0722005400e8e1b064e015c26781630a7607bc0858667026500fe00a800b0042058c01f840103de042c1d185df0872199c1dc83b70b8606740cd900101d605d4099819b00b612b402b8f2503be055413182cd11d900fe02b81630016008402681cf085e019c01f8143058a166418c81df0696020c9a48f9100f604cc90f407b801600849a48f91026633fa01fc00b0042019c02b846f06a20d141ca81510186409c8dc807b04c6028489e803f031a07a203dc26f25860dac126878880cf02dc059826302863ebc1a2404d8772067407c80570226002c527801500420074026826300cd013600e8057216e18c415c801a803b) (ReplayFast.packedGroup 6 0xc14200827907f21c4444d405b8772073a023c059000200fc02d804680f31cc42404073865e22b2031c18904d9016e2f684251fe60a4202cc03f000207bc02c84250519016601f8001008a0f2402c80478bf6011a02cc1890b52111c24b4047808a02c40018bec808b000401f828703de0cea01fc07300ae0164000807300ae018c02d803f000607bc1358441078e0f2423284750cde011c82a86ab0bee17ec1f6824918da010c36f832906560e5c1e1804505864dd41b98fb504c101ce031803f04e9018e005806300b301643f2406380b6000c00083a3080212bc1dc8c6c80b7000421285ed03de062402d85a91cf618ec305405b884a07bc2df805a807f00fc00081ef047e016e79984008087046458e8b9303fe2eaa01fc0b100060004212818903de02b405383c908ca00fc13c92db07d63054532403d831216a432193ee8053002c1774025831206d2001c001000607bc0c485ed084a17142d484471cf6010c24a400380020f7c0128059084e00bc9a3800307f2167400281e2804b00040f7844107920f2c5d18f5302c9001611c823705210006012935f000a000415a40258002001401283df00523cbc5f64029800601f2012cf2f2116459489b8a4f01d200942708415083e3262004c07d053200a2002d10327a609e40c486110d4a151a000d01901623cbc00085f320fa41cc02d8009000a00f4581806307b63b8c797869303c1018e13c83d110be129c60a8472807b17448878ba310bd0016839800920fa09e40588f2f000a0d3c2fa8aed1ec60b4c1bb400588da507c09e907300c641f413c80b11e5e06245818c6d07e201cc0308b7506e237cc191400181623cbc0028001007a459489b8a4f004a107c2b682010d1631d201ecf2f01622c0c636846d08d6117c09e818904f201cc1c4806105a22dd419b81dd0b3a0cf41da853f07b60c04636803b007a4d24284832080e709d4030c3b903a900f624e8371042a2dd49618345020d0006002845f00020d3c2e8803d21a6078c5ea85a90bee018413c83b5026a4852030ca4f00c2002c210889a80c344dc59b813d01623cbc13982d10dea0d0c03081b9002e01a60bc889a80c3117c262819506ea21dc00d4005800a01842e8806797460592030cf2f01622fb2002c0b11e5e03242288625000e40940028b3700f1001620e80b106922a74030902508c606243fe83fb0d3e0012030c4ef226d001620e8349153a062406c8a4f04f200144f5817b08b5016e2e4861a809f062c00740258db613846548e2d03fe3832009c00f0336065400982af221602d486982b503de0092009c00f03360654005867700c209e4081801322ea13b427c8539009e2fb43f5900f26b60aac14f8f00809f015c02d861080270184009800f00ae013c2618bec809f0184784805b009d01860078a4f00c22fb478b908f0426083462284df18bd018600780570c22018421485ed20220cec7f984931e2e11e4302406180ae141a02dc157004b002c33b8061070a28cc91e88fa802709e4005805705a9003e02d8189001e00940f784010a5a14bc02b800b05de046c080819701f2004c005867700c2252447d8a4b06b22a442a789c480c3002c502405b801619dc080819701f2004c034805700c228344ff805b11c501860308a4312b21c6c482406180c20a54479406180b628ca02ec00b00ae1cc480d871716e9016e245809d1d0206b2012c02507be000c8454025801e0a4c02b80250372071c24f8109149e058c10983bf0d960bcc0c1845f0a7e192c8d4402582e2015c308802480730efc52740378cae1cc2009c5df0d42004a007c1cf001e01a40f7800b06c2015c2b18a04801f003c527908b004f371426f8d4c8027002c02b8272801f000c22c83df1e51002e005800f0026073c52783b1095a00840348057004e177c1728351068a17a41c5828b031602ec0c480a908f2006c0718cc30cfa02fc3a8809d03260dfa013c00b001e004c256802100ae009c0b190b70866295c01c88fb006e098c6e180419472041201cc33b0c4a124c29d4027802612b4005802100ae1da4131802714ae23ec01b844514a500de8508982804f015c007876904c6040401390931dc6074a013c057001e004c3b48263067604046ea8da31b9611e4134820b1b010096845817c802b06240e54013801e040402b801302260c9c18c836f0eea0eec1c99335181e12cc11688ee8027002c00780210202015c527801503de10ac21a801306d60da4862862f15fa02dc32f8cd309be325c26e8cb905ea377a009c013001e005421a842b0862002c5279135004a062c1564025801e040494a8057266a098c89a800b149e033c37f803880330cdc9494013802a07bc00781a7004a04041d883b70372071c0138037010e0d1c0098b4b139e03c40cb4013837200940078015034e0ec41db81ef038e009c01b8087068e10ac039800b149e00840098019031604cc33682ac803306e4012800f002a069c1d883b703de071c0138037010e0d1c00c8345086a10ac218800b149e040402b81971b2a010433682ed0072098c86288ee8073034451c863119ca13740d54037801e069c080800b00ae00dc5a584b100723e2a01bc0ef01e6065a013c3b70762003c00a81a7004a015c01b84ab004e2d2c1a98039842e086c1374037802e071c0078015085610c40058a4f09ce))) (q (q (ReplayFast.packedGroup 6 0x46c23c803504f2293c2ef901b099212442138b09152900f601c80350a4614b40dc8431034209dc264403980fa00d601f8043007200f413c85df087e11042578035078e0f3c1e685650036131c0238df3008a033c02f904d18262af43e84045803609e452785df008a28e42708cda808f0c0c13c832500562c5c5828385247619f2022c4af0a6614c42968df31db6362412e866f0c361f4477782ee806b09e45278421013610fc13c8b37095e00d437a88a8808700e401e8279007e10fc2209165078e026c44d84791a8605fc630403f837200f40344039807a09e4291852d007e04f47a78039213a17ac7ea84c8807309e401c403f84f200fc25e809b207100fe44d8279149e00f404d85230a5a00fc2f690111e92132201fc1bd0ab211e41e38420807b09e42ef816f05be0b6404d85330a6241ba01bc2790bbe14b4273817308620b9a01ac8ad0bbe033c0688f75109e33aa019c06b000d00be00383510fb614140358c44805700d451e4025a5e618ca00ac09b14a5003e09d8126800f002c44d40058066161c34790088007040403e4001800200940078006800300943088005000205840368001000600140078025005610fc09c846b08da09d4017845f153a2a6c1da8014805f04e421f834f16ea0dc4097806d083201cc2478c62805700940078005000200bc015813908d611b401b834f04e609d43878064806f0094007827304ea2e44032402f800a000421f802b8c2200960028001027a06ca007c189004a07bc2f4800f048e0e8a007c00300560094002800103de15641e5800f02160e8c44d8f25005e15642e1860b0b46487481c805b00360fbc08982fd08ba06ec27f86310d06098c04c85bb18a500be44d816f099e3ec402d81728057055c012c09b0c22003e0028001027206240128279001e098c57480611f9d00960028001087e07bc00180158112226a007c005000210fc0f7813d0006003c4568689091e03440c3400f800a000421f81ef00de10fc0f7842c800f000c0078329065607bc0c4827304ea00540128005031214f4003862514fe11f411b80d2804b09cc13a8215072e09ec8368d170a621cc42a3400f800a000408581ef001e09cc13a8015004a0f240178aed005500be139839704ea182c2f58f4101ce1452015cc6d00861e3c8694025800a00040f78558802b07bc002800104ae07c45ea85a907921562007c003061609cc13a800f000a095c00a90b718d9005600281ef04b608dc224400f84ea000c18581ef000a00040078c871c6e38f400a806b1159005634286831c7238ec11c900d1bf207fc70a400f80060c2c002800f00d6226a007c27504e607bc2278c89191e178400783e30f621ee40df8683191a00dc648400f80a2012c63c8255186900160c48003002e003c97980051e5a09b40b682da801f026c0018015000a0004007802525e618cc03e8017086e0f1c0688a4f113614044a7813b04260ac46a14025800600549798633000a1984007807d0002005c2f390c11e5a10dc139805b149e032c01e83a50dfd003e001800f002e01140008003000a005479e802520724bcc527863301450096001800f002e06242df81b4802b09e40018017002900160018017031209b40028003002e06242f4400580064b04001807d002e0094007800500560a3423d849504ea195c29780788057062458a81b4800b000c007800500fa005c0e0826307260cec143849300564afc2df860d0d1a43041b691a1059a12940898284804b0004002800325e618cc00b807d086e179c86083c9149e00f43ba8066800b000c00b805b004a000c00b81890bd2000c9608005002e018a002c00325e618cc00b805b0002001412c909320c60f0a002c01700b6293c132822300fa113c5ea802f001e0014194832b00920e5c14481d905a241ac164402f802e016c03e84370bce0f2486085a905a217f41cb86fe804b026c13a401783de01f2007c43300f9000e0008003001e07bc00b84370ab200148974017801e07bc00180170192059200bd3eb0005003e001800f21a6005c887400f8002000c02b8611027200bc080804f2321000e01f8003001e015c01284330c210096005805704ea009411f80458676125201fc03f039e0004022810b000600fc02b8f2500ae15642e1921d2072002c13a87311da6039c15f901d0016015c13a82730e623b4c02e80a7012a1c1c0ed81890bd23b3c168837d24e6002c52784610036128433e93c90a9e292a022c163000500fe001800f80ae07bc30840038002000c007843f08da04e2007c0030016015c0c4802b0202013c00780550a8a07bc0d384010bd214c47d0827304ea08ec78c80f11e0223ba01ec1af008a00fa001c0010006040401e88ee808b082c1028b531bdd00fe01f813103fa137c711403f9c0a137c6a9403d807e00040f784370792000c0d380710bce002c02b8109149e04041398275049e094c12a8f19007a01242fc804704160aa40408044808f015c0848a4f071a03b4022c0f1047a059201fc0010006013c080802983021b2a001c43f03de0662000c189000207bc001803f00b2011c00585e9008a17cc2fd8275005211f41c482fb05a100a600081ef008e016400582750cae00a2022c0470016000402283c9007e01640f7803d04e9011e000804507920f1c058803f00b207bc023803d04ea) (ReplayFast.packedGroup 5 0x1cc41de400394ae4df401b8a3311f625241c18a9106be1e543cb80f91d3e1d8c53980030596070c5278137080e004c52580fd1135000e04d801501ae0354000801d0072123c6e38c630006002400b908b005100e600c8400806f026c00c80370d6a014c39881d4806f026c293401180de316c2698010806b106c7a782b480670d5424c40238032026c03b8023022100be011829d0221009e04d8626804b026c05e401d81360072010c09b04e5006613c8a4f0042070416389ed003200cc0dc8021000e002c2ef84bb004a3e449a487e306ea014c09540258032009c019802f004206e425d800b04c6009400b807d25e63f4c0d0830525f9009601081b902f2001a00cc027003200cc0dc8021001609e42ef852d15d605bc4e082e305be12ec012816b005e00d47718f8717d900d6010826100a600d2013c019006606e4010800b04f2177c2998531004e2bac0b789c105b20b7c25d8fb1004a0d741d98353005e00d628b8082805f177c0688040804f006401981b90042001c0058053005e12ec0978375000610ac01981b9004d00be1638021000e14044f74019806606e413c8021000e002c0298019006a3f2409784bb0dfe00bc17883be806b00840298279000e002c2ef8aeb1ef200940b94019837209e401080070016177c00c8aeb02de00dc25d8fc6803306e4010801904f2001c00585230a5a06ec0878bc71b2e43043d083bf12e61bfa019c0210066001c09d803c80670b1c4f68021001609e42ef85330a620e4401989c1006a32bc029826706d6098c7fc8231046e0cc416c8834806700cc6a18c4508f200e41418000807300841c880070016148c296805b00720bdc6cb90c0806b008400582790bbe0092019c033004300f4010803500ae177c51c863122cd00861c780350ad628140108043152100865028279149e49d41c78035004215ac46b803f00871e5474f81c5026e004a01fc279004214c49c281f706aa076c4674035813600d401e8279149e49d44f64035807a09e45278035155e20e43b88aad113500d601e803504f2177c375803f095e0bf409b902905020be41cb8042807f00fc09b804504f2293c01e856b0a6614c4502889b024e2a344c1878f1399011601e85df008718c451c81c8807f09e452786eb007e00d42ef8043008e03443188a39008a13946844047a1d601d2022c5df01a218c451c8cde808700f401a8279149e34fc09d889a807f177c0678255007e00d413c85df13820bf413c80bb007a293c91687711072079a01fc6eb01762ce401ec5df129100d601a8279149e226c01cc501149500d604d803d039e0f0429685230a5e00f40e7803905de)) (q (ReplayFast.packedGroup 4 0x28ca00dc019000e181c0e580190136000413885db01761a8400a80070826002c00481ef00de038c3a9879902ee00040d284210a1a293c8fd802313de07ac6f288fe8017026c00c847908860aec50283850399002600380010012104c005889b0f5a00642ed840101422cdc0b186cb00620662005c09b0bb602ec1cd847911360b943d6838b00362c5c33e8c17005500260008020800f0074000c019001609141a8846f000e0024000802f004e00b415d8028805b001c00091fb0111009e00c8fc7025e00b401d82bb006a009a017c019068a0da40268ba908020a4a000c00708de0d44122800b034a00dc000802e806f006400482bb00460222017c00b025e00a633189cd01fe347c30e80dc800311bc0048345072a06941b48001009a3f9200ec003140900460018a0500a6004452b88fb170e260a008c003140a026c1318768801300dc5194003806e28cc00c801d00220054001801f03460e7c7478a57130600a44a4800907420e6422a89cd250a0574189822717ca02ac4d580c5149500a600c809b07062f5c057813b1496293c15d802e803b000c00f889a8023000c00f889b006e28cc00c8401002a000c4f6801f073e0c3473c87990ea6029404a830905ae0dcc19280108013026c2ed80d10c62036a001c09b006e28cc0c48003073e) (q (ReplayFast.packedGroup 3 0x26ac4f6800b0a36001457880331399002e00480031dda025400a8e8f13062a840078799149e1d4c0ab80a48013026c0048053141900265028001024a0042003c0110003003400c80070c0e23ec000848303950006003800b0002002400c870706f2006c00b823102ee069401086a10bb62d1c0b48fb302e5005e04d802502ee02b400b80a70c62372c0f7846d084200d452787f11b0d006e1bc8707003602745198021002f05dc0d285db04a218fc7d98d9d03de005c28c401b813600940bb81a5199218c42ed82510c7e3ecc65f400b81360004003801504e2104c2ed800b0176006c57e80e111f61d443b1937f182e) (ReplayFast.packedGroup 2 0x19000600042068a048007001c00a40018032000c002800111f62a443ca87971d3e1d8c9e1929b149e292c2538ad8800300044a440058002252400188fb11362a440098795026e3a7c9744003803e226c00089490012000c776801506f6472c383801f03461ad42bb8e9d03da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30162 : (runProg 6 (evenMask 217) (s30162,get4 s30162 0) p30162).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h39 h44 h60 h64 h72 h80 h84 h88 h103 h108 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4637 u39 39) u60 60) u103 103) u124 124)
  have u81 := (R (R (R (R Z4638 u39 39) u60 60) u103 103) u124 124)
  have u33 := (R (R (R (R Z4639 u39 39) u60 60) u103 103) u124 124)
  have u97 := (R (R (R (R Z4640 u39 39) u60 60) u103 103) u124 124)
  have u20 := (R (R (R (R (R Z5394 u39 39) u60 60) u84 84) u103 103) u124 124)
  have u63 := (R (R (R (R (R Z5836 u39 39) u60 60) u103 103) u124 124) u127 127)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s30162 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3823,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u20 Z993 20),(R (R Z5725 u39 39) u103 103),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1821,Z6616,Z1821,Z1821⟩,⟨(R u20 Z2644 20),(R Z7521 u64 64),(R u20 Z2644 20),(R u20 Z2644 20)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z5009 u60 60) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1292 93),(R (R Z5972 u16 16) u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1976,Z6816,Z1976,Z1976⟩,Z2841⟩,⟨⟨Z478,Z5176,Z478,Z478⟩,⟨Z1412,Z6160,Z1412,Z1412⟩,⟨(R u44 Z2246 44),Z7124,(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R Z3049 u124 124)⟩,⟨⟨(R u44 Z575 44),(R (R Z5484 u39 39) u103 103),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u29 Z1555 29),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7407 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3873,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1091 u81 81),(R (R Z5766 u39 39) u103 103),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u44 Z1838 44),Z6696,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2726 113),Z7588,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z267,Z5037,Z267,Z267⟩,⟨Z1337,Z6016,Z1337,Z1337⟩,⟨(R (R Z2080 u72 72) u103 103),Z6857,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,(R u88 Z2882 88)⟩,⟨⟨Z501,Z5238,Z501,Z501⟩,⟨(R Z1460 u84 84),Z6212,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z7200 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3209⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5543 u39 39) u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1627 u16 16) u24 24),Z6412,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2508 113),(R (R Z7439 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3632⟩⟩,⟨⟨⟨Z88,Z4912,Z88,Z88⟩,⟨Z1140,Z5809,Z1140,Z1140⟩,⟨(R Z1870 u108 108),Z6758,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2769,Z7703,Z2769,Z2769⟩⟩,⟨⟨(R u8 Z305 8),Z5093,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1357,Z6062,Z1357,Z1357⟩,⟨Z2171,(R (R Z6936 u16 16) u80 80),Z2171,Z2171⟩,Z2946⟩,⟨⟨Z525,(R (R Z5282 u60 60) u124 124),Z525,Z525⟩,⟨(R u93 Z1490 93),Z6270,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2329,(R (R Z7298 u16 16) u80 80),Z2329,Z2329⟩,Z3320⟩,⟨⟨Z724,(R (R Z5614 u60 60) u124 124),Z724,Z724⟩,⟨(R Z1735 u33 33),Z6512,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u113 Z2550 113),(R (R Z7458 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4960,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1200,(R (R Z5847 u60 60) u124 124),Z1200,Z1200⟩,⟨Z1954,(R (R Z6785 u16 16) u80 80),Z1954,Z1954⟩,⟨Z2785,Z7757,Z2785,Z2785⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z5144,(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1393,Z6114,Z1393,Z1393⟩,⟨(R u44 Z2199 44),Z7066,(R u44 Z2199 44),(R u44 Z2199 44)⟩,(R Z2994 u124 124)⟩,⟨⟨Z554,(R (R Z5428 u60 60) u124 124),Z554,Z554⟩,⟨(R u29 Z1507 29),(R (R Z6310 u16 16) u80 80),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2361 109),Z7351,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3451⟩,⟨⟨(R (R Z931 u81 81) u84 84),(R (R Z5672 u39 39) u103 103),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R (R Z1787 u33 33) u39 39),Z6562,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u49 Z2587 49),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3842,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z1003 20),(R (R Z5735 u60 60) u124 124),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u44 Z1826 44),Z6656,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R Z2675 u124 124),Z7552,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z5018 u60 60) u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1307,Z5980,Z1307,Z1307⟩,⟨(R u8 Z2045 8),Z6831,(R u8 Z2045 8),(R u8 Z2045 8)⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨Z485,(R (R Z5190 u60 60) u124 124),Z485,Z485⟩,⟨Z1416,(R (R Z6174 u16 16) u80 80),Z1416,Z1416⟩,⟨(R u44 Z2253 44),Z7141,(R u44 Z2253 44),(R u44 Z2253 44)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u44 Z585 44),(R (R Z5491 u60 60) u124 124),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6360,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z7412 u16 16) u80 80),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3877,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1118 u24 24),(R (R Z5776 u60 60) u124 124),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1850,Z6720,Z1850,Z1850⟩,⟨Z2743,Z7619,Z2743,Z2743⟩⟩,⟨⟨Z290,(R (R Z5044 u60 60) u124 124),Z290,Z290⟩,⟨Z1344,Z6024,Z1344,Z1344⟩,⟨(R u109 Z2115 109),Z6872,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u88 Z2886 88)⟩,⟨⟨Z505,Z5247,Z505,Z505⟩,⟨(R (R Z1464 u84 84) u124 124),Z6224,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2316 109),Z7218,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3305⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5562 u39 39) u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z6426,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z7444 u16 16) u80 80),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4918 u60 60) u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1171 u24 24),(R (R Z5819 u39 39) u103 103),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u109 Z1906 109),Z6766,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2773,Z7709,Z2773,Z2773⟩⟩,⟨⟨(R Z347 u72 72),Z5100,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1368,Z6072,Z1368,Z1368⟩,⟨(R Z2183 u108 108),(R (R Z6942 u16 16) u80 80),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R Z2967 u60 60)⟩,⟨⟨Z538,(R (R (R (R Z5289 u39 39) u60 60) u103 103) u124 124),Z538,Z538⟩,⟨(R u93 Z1494 93),Z6282,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2333 45),(R (R Z7304 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3327⟩,⟨⟨Z750,(R (R Z5622 u60 60) u124 124),Z750,Z750⟩,⟨Z1750,Z6524,Z1750,Z1750⟩,⟨(R u113 Z2554 113),(R (R Z7463 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3730⟩⟩,⟨⟨⟨Z141,(R (R Z4971 u39 39) u103 103),Z141,Z141⟩,⟨(R u88 Z1242 88),(R (R Z5860 u60 60) u124 124),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z1961,(R (R Z6791 u16 16) u80 80),Z1961,Z1961⟩,⟨(R u63 Z2802 63),(R Z7775 u64 64),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u1 Z408 1),Z5155,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1400,Z6130,Z1400,Z1400⟩,⟨Z2230,(R (R Z7076 u16 16) u80 80),Z2230,Z2230⟩,(R Z2998 u124 124)⟩,⟨⟨Z558,Z5441,Z558,Z558⟩,⟨(R u93 Z1527 93),(R (R Z6318 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2365 109),Z7362,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3458⟩,⟨⟨Z936,(R (R Z5680 u39 39) u103 103),Z936,Z936⟩,⟨Z1799,Z6578,Z1799,Z1799⟩,⟨(R u113 Z2602 113),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3848,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1042,(R (R Z5750 u60 60) u124 124),Z1042,Z1042⟩,⟨Z1830,Z6668,Z1830,Z1830⟩,⟨(R (R Z2679 u84 84) u124 124),Z7558,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z5026 u60 60) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1323,Z5992,Z1323,Z1323⟩,⟨(R u8 Z2050 8),(R Z6838 u64 64),(R u8 Z2050 8),(R u8 Z2050 8)⟩,(R u88 Z2873 88)⟩,⟨⟨Z491,Z5213,Z491,Z491⟩,⟨(R u20 Z1424 20),Z6182,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R (R u44 Z2263 44) u60 60),(R (R Z7173 u16 16) u80 80),(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨Z605,(R (R Z5506 u60 60) u124 124),Z605,Z605⟩,⟨(R u93 Z1580 93),Z6378,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z7417 u16 16) u80 80),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3881,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1124 88),(R (R Z5792 u39 39) u103 103),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1857,Z6734,Z1857,Z1857⟩,⟨Z2751,Z7688,Z2751,Z2751⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z5054 u60 60) u124 124),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1348,Z6032,Z1348,Z1348⟩,⟨(R Z2133 u97 97),Z6890,(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u49 Z2908 49)⟩,⟨⟨Z509,Z5259,Z509,Z509⟩,⟨(R u29 Z1474 29),(R (R Z6236 u16 16) u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2320 109),Z7260,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R (R Z3312 u124 124) u127 127)⟩,⟨⟨(R Z695 u16 16),(R (R Z5574 u60 60) u124 124),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u88 Z1641 88),Z6436,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u49 Z2526 49),(R (R Z7449 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4931,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1177 88),(R (R (R (R Z5829 u39 39) u60 60) u103 103) u124 124),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1930,Z6773,Z1930,Z1930⟩,⟨Z2777,(R Z7722 u64 64),Z2777,Z2777⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z5124 u60 60) u124 124),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1377,Z6090,Z1377,Z1377⟩,⟨Z2187,Z6984,Z2187,Z2187⟩,Z2978⟩,⟨⟨Z543,Z5296,Z543,Z543⟩,⟨(R u93 Z1498 93),(R Z6292 u64 64),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2337 45),Z7309,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3393⟩,⟨⟨(R Z774 u80 80),(R (R Z5640 u60 60) u124 124),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1755,Z6536,Z1755,Z1755⟩,⟨(R u113 Z2558 113),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3756⟩⟩,⟨⟨⟨Z176,(R (R Z4988 u60 60) u124 124),Z176,Z176⟩,⟨(R u88 (R Z1251 u72 72) 88),(R (R Z5869 u60 60) u124 124),(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨Z1967,Z6800,Z1967,Z1967⟩,⟨Z2820,Z7794,Z2820,Z2820⟩⟩,⟨⟨(R u65 Z446 65),Z5161,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1404,Z6138,Z1404,Z1404⟩,⟨Z2235,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2235,Z2235⟩,(R u63 Z3017 63)⟩,⟨⟨Z562,(R (R Z5465 u39 39) u103 103),Z562,Z562⟩,⟨(R u93 Z1531 93),(R (R Z6330 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2386 45),Z7395,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3465⟩,⟨⟨Z980,(R (R Z5699 u60 60) u124 124),Z980,Z980⟩,⟨(R (R Z1812 u97 97) u103 103),Z6588,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u113 Z2612 113),Z7495,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3855,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1077 93),Z5759,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1834,(R Z6688 u64 64),Z1834,Z1834⟩,⟨(R u49 Z2687 49),Z7582,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u8 Z258 8),(R (R Z5032 u39 39) u103 103),(R u8 Z258 8),(R u8 Z258 8)⟩,⟨Z1330,Z6000,Z1330,Z1330⟩,⟨Z2070,Z6846,Z2070,Z2070⟩,Z2878⟩,⟨⟨Z497,Z5220,Z497,Z497⟩,⟨Z1440,Z6196,Z1440,Z1440⟩,⟨(R (R u44 Z2268 44) u60 60),(R (R Z7192 u16 16) u80 80),(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,Z3199⟩,⟨⟨(R Z615 u108 108),Z5526,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u93 Z1591 93),Z6392,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2499 49),(R (R Z7434 u16 16) u80 80),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3885,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1134 88),Z5798,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R Z1866 u108 108),Z6744,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2757,Z7699,Z2757,Z2757⟩⟩,⟨⟨(R Z299 u72 72),Z5064,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1353,Z6048,Z1353,Z1353⟩,⟨(R u44 Z2152 44),Z6927,(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R u113 Z2933 113)⟩,⟨⟨Z518,(R (R Z5274 u60 60) u124 124),Z518,Z518⟩,⟨(R u93 Z1486 93),Z6254,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2324 109),Z7288,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3316 u124 124)⟩,⟨⟨(R Z719 u80 80),(R (R Z5595 u60 60) u124 124),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u88 Z1650 88),Z6496,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2530 49),(R (R Z7453 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4955,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1183 88),(R (R Z5840 u60 60) u124 124),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1940,(R (R Z6780 u16 16) u80 80),Z1940,Z1940⟩,⟨Z2781,Z7735,Z2781,Z2781⟩⟩,⟨⟨(R u8 Z360 8),(R (R Z5135 u60 60) u124 124),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1389,Z6102,Z1389,Z1389⟩,⟨(R u44 Z2193 44),Z7025,(R u44 Z2193 44),(R u44 Z2193 44)⟩,Z2990⟩,⟨⟨Z547,(R (R Z5307 u60 60) u124 124),Z547,Z547⟩,⟨(R u29 Z1503 29),(R (R Z6298 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2357 109),Z7326,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3417⟩,⟨⟨(R Z908 u17 17),(R (R Z5660 u60 60) u124 124),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R Z1761 u97 97),Z6552,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u49 Z2577 49),(R (R Z7477 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3762⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z4999 u60 60) u124 124),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u29 Z1255 29),Z5962,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1972,Z6807,Z1972,Z1972⟩,(R (R Z2837 u103 103) u127 127)⟩,⟨⟨Z459,(R (R Z5168 u39 39) u103 103),Z459,Z459⟩,⟨Z1408,Z6152,Z1408,Z1408⟩,⟨(R Z2239 u108 108),Z7092,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3045⟩,⟨⟨Z567,Z5475,Z567,Z567⟩,⟨(R u93 Z1535 93),(R (R Z6338 u16 16) u80 80),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2409 109),(R (R Z7402 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3506⟩,⟨⟨(R (R Z986 u81 81) u84 84),(R (R Z5714 u60 60) u124 124),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R (R Z1817 u97 97) u103 103),(R Z6600 u64 64),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u113 Z2616 113),Z7513,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3826,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z997 20),(R (R Z5728 u39 39) u103 103),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1822,Z6620,Z1822,Z1822⟩,⟨(R u20 Z2647 20),Z7522,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨(R u1 Z206 1),Z5010,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u93 Z1293 93),Z5974,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2030,(R Z6817 u64 64),Z2030,Z2030⟩,Z2843⟩,⟨⟨Z481,(R (R Z5180 u60 60) u124 124),Z481,Z481⟩,⟨Z1413,Z6162,Z1413,Z1413⟩,⟨(R u44 Z2247 44),Z7128,(R u44 Z2247 44),(R u44 Z2247 44)⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z579,(R (R (R (R Z5485 u39 39) u60 60) u103 103) u124 124),Z579,Z579⟩,⟨(R u29 Z1556 29),Z6350,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2469,(R (R Z7408 u16 16) u80 80),Z2469,Z2469⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3874,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1095,Z5770,Z1095,Z1095⟩,⟨Z1845,Z6704,Z1845,Z1845⟩,⟨Z2731,Z7599,Z2731,Z2731⟩⟩,⟨⟨Z281,Z5038,Z281,Z281⟩,⟨Z1341,Z6018,Z1341,Z1341⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z6862 u64 64),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,Z2883⟩,⟨⟨Z502,(R (R Z5239 u39 39) u103 103),Z502,Z502⟩,⟨(R (R Z1461 u84 84) u124 124),Z6218,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2313 109),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5551 u39 39) u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1628 u24 24) u64 64),Z6414,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2511 113),(R (R Z7440 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4913 u39 39) u103 103),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1146,(R (R Z5811 u60 60) u124 124),Z1146,Z1146⟩,⟨Z1871,(R Z6763 u64 64),Z1871,Z1871⟩,⟨Z2770,Z7706,Z2770,Z2770⟩⟩,⟨⟨(R u8 Z308 8),Z5096,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1358,Z6064,Z1358,Z1358⟩,⟨Z2179,(R (R Z6938 u16 16) u80 80),Z2179,Z2179⟩,Z2952⟩,⟨⟨Z531,Z5283,Z531,Z531⟩,⟨(R u93 Z1491 93),Z6276,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2330 45),(R (R Z7299 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3323⟩,⟨⟨(R Z745 u16 16),(R (R Z5617 u39 39) u103 103),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1736 u33 33),Z6516,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u113 Z2551 113),(R (R Z7459 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4962,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1229 88),(R (R Z5850 u60 60) u124 124),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1956,(R (R Z6787 u16 16) u80 80),Z1956,Z1956⟩,⟨Z2786,Z7764,Z2786,Z2786⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),(R (R Z5145 u60 60) u124 124),(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1394,Z6120,Z1394,Z1394⟩,⟨Z2205,(R (R Z7068 u16 16) u80 80),Z2205,Z2205⟩,(R Z2995 u124 124)⟩,⟨⟨Z555,Z5434,Z555,Z555⟩,⟨(R u29 Z1508 29),(R (R Z6312 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2362 109),(R Z7352 u64 64),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3452⟩,⟨⟨(R (R Z932 u81 81) u84 84),Z5673,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R (R Z1788 u33 33) u39 39),Z6564,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u49 Z2589 49),(R (R Z7484 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3843,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z1004 20),(R (R Z5740 u60 60) u124 124),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u44 Z1827 44),Z6660,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R (R Z2676 u84 84) u124 124),Z7554,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z5021 u39 39) u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1316,Z5986,Z1316,Z1316⟩,⟨(R u8 Z2046 8),Z6833,(R u8 Z2046 8),(R u8 Z2046 8)⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨Z486,Z5208,Z486,Z486⟩,⟨(R u20 Z1418 20),(R (R Z6176 u16 16) u80 80),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u44 Z2255 44),Z7143,(R u44 Z2255 44),(R u44 Z2255 44)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z593,(R (R Z5496 u60 60) u124 124),Z593,Z593⟩,⟨(R u29 Z1567 29),Z6362,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z7413 u16 16) u80 80),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3878,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1119 u24 24),(R (R Z5780 u60 60) u124 124),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1851,Z6725,Z1851,Z1851⟩,⟨Z2748,Z7620,Z2748,Z2748⟩⟩,⟨⟨Z291,Z5045,Z291,Z291⟩,⟨Z1345,(R Z6026 u64 64),Z1345,Z1345⟩,⟨(R u109 Z2116 109),(R Z6873 u64 64),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2887⟩,⟨⟨Z506,Z5249,Z506,Z506⟩,⟨(R (R Z1465 u84 84) u124 124),Z6226,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2317 109),Z7239,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3306⟩,⟨⟨(R Z692 u16 16),(R (R (R (R Z5563 u39 39) u60 60) u103 103) u124 124),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z6428,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2523 49),(R (R Z7445 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4922,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1172 u24 24),(R (R (R (R Z5820 u39 39) u60 60) u103 103) u124 124),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z1917 109),Z6768,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2774,Z7718,Z2774,Z2774⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z5107 u39 39) u103 103),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1369,Z6078,Z1369,Z1369⟩,⟨(R Z2184 u108 108),(R (R Z6944 u16 16) u80 80),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R Z2969 u60 60)⟩,⟨⟨Z539,(R (R Z5290 u39 39) u103 103),Z539,Z539⟩,⟨(R u93 Z1495 93),Z6284,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2334 45),(R (R Z7305 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3337⟩,⟨⟨(R Z771 u80 80),Z5623,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1751,Z6528,Z1751,Z1751⟩,⟨(R u113 Z2555 113),(R (R Z7464 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3732⟩⟩,⟨⟨⟨(R u20 (R u8 Z158 8) 20),(R (R Z4976 u60 60) u124 124),(R u20 (R u8 Z158 8) 20),(R u20 (R u8 Z158 8) 20)⟩,⟨(R u88 (R (R Z1248 u72 72) u84 84) 88),(R (R Z5863 u60 60) u124 124),(R u88 (R (R Z1248 u72 72) u84 84) 88),(R u88 (R (R Z1248 u72 72) u84 84) 88)⟩,⟨Z1962,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1962,Z1962⟩,⟨(R u63 Z2805 63),Z7783,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5157 u39 39) u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1401,Z6132,Z1401,Z1401⟩,⟨Z2231,(R (R Z7078 u16 16) u80 80),Z2231,Z2231⟩,Z2999⟩,⟨⟨Z559,(R (R Z5451 u60 60) u124 124),Z559,Z559⟩,⟨(R u93 Z1528 93),(R (R Z6320 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2382,Z7364,Z2382,Z2382⟩,Z3460⟩,⟨⟨(R u20 Z941 20),(R (R Z5681 u39 39) u103 103),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1800,Z6580,Z1800,Z1800⟩,⟨(R u113 Z2603 113),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3850,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u29 Z1044 29),(R (R Z5753 u39 39) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1831,(R Z6672 u64 64),Z1831,Z1831⟩,⟨(R (R Z2680 u84 84) u124 124),(R Z7560 u64 64),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z244,Z5027,Z244,Z244⟩,⟨Z1327,Z5994,Z1327,Z1327⟩,⟨(R Z2051 u39 39),Z6839,(R Z2051 u39 39),(R Z2051 u39 39)⟩,(R u88 Z2875 88)⟩,⟨⟨Z492,(R (R Z5214 u39 39) u103 103),Z492,Z492⟩,⟨Z1425,Z6184,Z1425,Z1425⟩,⟨(R u44 Z2264 44),Z7177,(R u44 Z2264 44),(R u44 Z2264 44)⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R Z612 u80 80),(R (R Z5513 u39 39) u103 103),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1581 93),Z6380,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2492 49),(R (R Z7418 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3882,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1125 88),(R (R (R (R Z5793 u39 39) u60 60) u103 103) u124 124),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1860,Z6735,Z1860,Z1860⟩,⟨Z2752,Z7689,Z2752,Z2752⟩⟩,⟨⟨(R Z295 u72 72),Z5058,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1349,Z6034,Z1349,Z1349⟩,⟨Z2136,Z6892,Z2136,Z2136⟩,(R u113 Z2921 113)⟩,⟨⟨Z510,Z5261,Z510,Z510⟩,⟨(R (R u29 Z1483 29) u61 61),Z6242,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2321 109),Z7261,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨Z714,(R (R Z5578 u60 60) u124 124),Z714,Z714⟩,⟨(R u88 Z1643 88),Z6440,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2527 49),(R (R Z7450 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4934 u60 60) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1179 88),(R (R (R (R Z5832 u39 39) u60 60) u103 103) u124 124),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1934,Z6774,Z1934,Z1934⟩,⟨Z2778,Z7723,Z2778,Z2778⟩⟩,⟨⟨(R Z352 u103 103),Z5127,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1380,Z6092,Z1380,Z1380⟩,⟨(R Z2188 u108 108),Z7004,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z2979⟩,⟨⟨Z544,(R (R Z5300 u60 60) u124 124),Z544,Z544⟩,⟨(R u93 Z1499 93),(R (R Z6293 u16 16) u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2338 45),Z7314,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3395⟩,⟨⟨Z776,(R (R Z5647 u60 60) u124 124),Z776,Z776⟩,⟨Z1756,Z6540,Z1756,Z1756⟩,⟨Z2574,(R (R Z7474 u16 16) u80 80),Z2574,Z2574⟩,Z3758⟩⟩,⟨⟨⟨Z182,Z4989,Z182,Z182⟩,⟨(R u88 (R (R Z1252 u72 72) u84 84) 88),Z5954,(R u88 (R (R Z1252 u72 72) u84 84) 88),(R u88 (R (R Z1252 u72 72) u84 84) 88)⟩,⟨Z1968,Z6801,Z1968,Z1968⟩,⟨(R (R Z2834 u103 103) u127 127),Z7838,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5162 u60 60) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1405,Z6140,Z1405,Z1405⟩,⟨(R Z2236 u108 108),Z7082,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u63 Z3018 63)⟩,⟨⟨Z563,Z5466,Z563,Z563⟩,⟨(R u93 Z1532 93),(R (R Z6332 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z7398 u16 16) u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3467⟩,⟨⟨(R (R Z983 u81 81) u84 84),(R (R Z5702 u60 60) u124 124),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R (R Z1813 u97 97) u103 103),Z6592,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u113 Z2613 113),Z7496,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3861,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1082 93),(R (R Z5762 u39 39) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u44 Z1835 44),Z6690,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u113 Z2708 113),Z7583,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u8 Z261 8),(R (R (R (R Z5033 u39 39) u60 60) u103 103) u124 124),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1333,Z6006,Z1333,Z1333⟩,⟨Z2073,Z6848,Z2073,Z2073⟩,(R u88 Z2879 88)⟩,⟨⟨Z498,Z5223,Z498,Z498⟩,⟨Z1442,Z6200,Z1442,Z1442⟩,⟨(R u45 Z2297 45),(R (R Z7194 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3202⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z5529 u60 60) u124 124),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1593 93),Z6406,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z7435 u16 16) u80 80),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3886,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1135 88),(R (R Z5799 u60 60) u124 124),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1867,Z6748,Z1867,Z1867⟩,⟨Z2763,Z7700,Z2763,Z2763⟩⟩,⟨⟨Z300,Z5066,Z300,Z300⟩,⟨Z1354,Z6052,Z1354,Z1354⟩,⟨Z2156,Z6930,Z2156,Z2156⟩,(R u113 Z2934 113)⟩,⟨⟨Z519,(R (R Z5277 u39 39) u103 103),Z519,Z519⟩,⟨(R u93 Z1487 93),Z6256,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2325 109),(R (R Z7293 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3317⟩,⟨⟨(R Z720 u80 80),(R (R Z5600 u39 39) u103 103),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1655 u80 80),Z6500,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2531 49),(R (R Z7455 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4957,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 Z1184 88),Z5841,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1943,(R (R Z6782 u16 16) u80 80),Z1943,Z1943⟩,⟨Z2782,Z7738,Z2782,Z2782⟩⟩,⟨⟨(R u8 Z366 8),Z5136,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1390,Z6106,Z1390,Z1390⟩,⟨(R u44 Z2196 44),(R (R Z7053 u16 16) u80 80),(R u44 Z2196 44),(R u44 Z2196 44)⟩,Z2991⟩,⟨⟨Z548,Z5308,Z548,Z548⟩,⟨(R u29 Z1504 29),(R (R Z6300 u16 16) u80 80),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2358 109),Z7344,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3422⟩,⟨⟨Z926,Z5661,Z926,Z926⟩,⟨(R Z1762 u97 97),Z6554,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u49 Z2578 49),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3763⟩⟩,⟨⟨⟨(R Z191 u84 84),Z5000,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u93 Z1281 93),Z5964,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1973,Z6810,Z1973,Z1973⟩,(R (R Z2838 u103 103) u127 127)⟩,⟨⟨Z471,(R (R (R (R Z5169 u39 39) u60 60) u103 103) u124 124),Z471,Z471⟩,⟨Z1409,Z6154,Z1409,Z1409⟩,⟨(R Z2240 u108 108),Z7101,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨(R u44 Z569 44),Z5477,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u93 Z1536 93),(R (R Z6342 u16 16) u80 80),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2412 109),(R (R Z7403 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3528⟩,⟨⟨(R Z988 u81 81),(R (R Z5717 u39 39) u103 103),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1818,Z6606,Z1818,Z1818⟩,⟨(R u113 Z2617 113),Z7516,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3827,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u20 Z998 20),(R (R (R (R Z5729 u39 39) u60 60) u103 103) u124 124),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u44 Z1823 44),Z6624,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R Z2649 u60 60),Z7533,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z5013 u39 39) u103 103),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1299 93),Z5976,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u8 Z2043 8),Z6829,(R u8 Z2043 8),(R u8 Z2043 8)⟩,Z2846⟩,⟨⟨Z482,(R (R Z5187 u60 60) u124 124),Z482,Z482⟩,⟨Z1414,Z6170,Z1414,Z1414⟩,⟨(R u44 Z2249 44),Z7131,(R u44 Z2249 44),(R u44 Z2249 44)⟩,(R Z3051 u127 127)⟩,⟨⟨(R u44 Z580 44),(R (R Z5486 u39 39) u103 103),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6352,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨Z2475,(R (R Z7409 u16 16) u80 80),Z2475,Z2475⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3875,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1116 u24 24),(R (R Z5771 u60 60) u124 124),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1847,(R Z6708 u64 64),Z1847,Z1847⟩,⟨Z2734,Z7606,Z2734,Z2734⟩⟩,⟨⟨Z282,(R (R Z5039 u60 60) u124 124),Z282,Z282⟩,⟨Z1342,Z6020,Z1342,Z1342⟩,⟨(R u45 Z2084 45),Z6869,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u88 Z2884 88)⟩,⟨⟨Z503,(R (R Z5244 u60 60) u124 124),Z503,Z503⟩,⟨(R Z1462 u124 124),Z6220,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2314 109),Z7206,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5559 u39 39) u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6416,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2512 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4914,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1148,(R (R Z5814 u60 60) u124 124),Z1148,Z1148⟩,⟨(R (R Z1894 u33 33) u39 39),(R (R Z6764 u16 16) u80 80),(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,⟨Z2771,Z7707,Z2771,Z2771⟩⟩,⟨⟨Z340,Z5098,Z340,Z340⟩,⟨Z1359,Z6068,Z1359,Z1359⟩,⟨Z2180,(R (R Z6940 u16 16) u80 80),Z2180,Z2180⟩,Z2963⟩,⟨⟨Z536,(R (R Z5286 u39 39) u103 103),Z536,Z536⟩,⟨(R u93 Z1492 93),Z6278,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2331 45),(R (R Z7301 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3325⟩,⟨⟨(R Z747 u16 16),Z5618,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1737 u33 33),Z6518,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u113 Z2552 113),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4963 u60 60) u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1231 88),(R (R Z5854 u60 60) u124 124),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z1957,(R (R Z6788 u16 16) u80 80),Z1957,Z1957⟩,⟨Z2787,Z7770,Z2787,Z2787⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z5146,(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1395,Z6126,Z1395,Z1395⟩,⟨Z2209,(R (R Z7073 u16 16) u80 80),Z2209,Z2209⟩,(R Z2996 u124 124)⟩,⟨⟨Z556,Z5439,Z556,Z556⟩,⟨(R u29 Z1509 29),(R (R Z6314 u16 16) u80 80),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2363 109),Z7353,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3455⟩,⟨⟨(R (R Z933 u81 81) u84 84),(R (R Z5677 u60 60) u124 124),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R Z1789 u33 33),(R Z6568 u64 64),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u49 Z2590 49),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3845,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z1005 20),(R (R Z5747 u60 60) u124 124),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1828,Z6664,Z1828,Z1828⟩,⟨(R Z2677 u84 84),Z7555,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u65 Z232 65),Z5023,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1321,Z5988,Z1321,Z1321⟩,⟨(R u8 Z2048 8),Z6834,(R u8 Z2048 8),(R u8 Z2048 8)⟩,Z2867⟩,⟨⟨Z488,Z5209,Z488,Z488⟩,⟨Z1419,Z6178,Z1419,Z1419⟩,⟨(R u44 Z2257 44),(R Z7151 u64 64),(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3158⟩,⟨⟨Z594,(R (R Z5500 u60 60) u124 124),Z594,Z594⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6366,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R Z2485 u80 80),(R (R Z7414 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3879,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1121 u24 24),(R (R Z5786 u60 60) u124 124),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1854,Z6729,Z1854,Z1854⟩,⟨Z2749,Z7621,Z2749,Z2749⟩⟩,⟨⟨Z292,(R (R Z5051 u60 60) u124 124),Z292,Z292⟩,⟨Z1346,(R Z6028 u64 64),Z1346,Z1346⟩,⟨(R u109 Z2121 109),Z6885,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u49 Z2895 49)⟩,⟨⟨Z507,(R (R Z5255 u60 60) u124 124),Z507,Z507⟩,⟨(R u29 Z1468 29),(R Z6232 u64 64),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2318 109),Z7240,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3310⟩,⟨⟨(R Z693 u16 16),(R (R Z5564 u39 39) u103 103),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u88 Z1637 88),Z6432,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u49 Z2524 49),(R (R Z7447 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4928,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1173 u24 24),(R (R Z5821 u39 39) u103 103),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R (R Z1920 u97 97) u103 103),Z6769,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2775,Z7719,Z2775,Z2775⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z5112 u60 60) u124 124),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1370,Z6080,Z1370,Z1370⟩,⟨(R Z2185 u108 108),(R (R (R Z6945 u16 16) u64 64) u80 80),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R Z2970 u60 60)⟩,⟨⟨Z541,Z5292,Z541,Z541⟩,⟨(R u93 Z1496 93),Z6286,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2335 45),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3339⟩,⟨⟨(R Z772 u80 80),(R (R (R (R Z5629 u39 39) u60 60) u103 103) u124 124),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1752,(R Z6532 u64 64),Z1752,Z1752⟩,⟨(R u113 Z2556 113),(R (R Z7465 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u20 (R u8 Z160 8) 20),Z4982,(R u20 (R u8 Z160 8) 20),(R u20 (R u8 Z160 8) 20)⟩,⟨(R u88 (R Z1249 u84 84) 88),Z5864,(R u88 (R Z1249 u84 84) 88),(R u88 (R Z1249 u84 84) 88)⟩,⟨Z1963,Z6793,Z1963,Z1963⟩,⟨(R Z2810 u39 39),Z7784,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u65 Z440 65),Z5158,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1402,Z6134,Z1402,Z1402⟩,⟨Z2232,(R (R Z7079 u16 16) u80 80),Z2232,Z2232⟩,(R u63 Z3011 63)⟩,⟨⟨Z560,Z5452,Z560,Z560⟩,⟨(R u93 Z1529 93),(R (R Z6326 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2383 45),Z7375,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3462⟩,⟨⟨(R Z962 u17 17),(R (R (R (R Z5684 u39 39) u60 60) u103 103) u124 124),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1801,Z6584,Z1801,Z1801⟩,⟨(R u113 Z2604 113),Z7490,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3852,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u93 Z1070 93),Z5754,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u44 Z1832 44),Z6676,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2681,Z7579,Z2681,Z2681⟩⟩,⟨⟨Z247,(R (R Z5029 u39 39) u103 103),Z247,Z247⟩,⟨Z1328,Z5996,Z1328,Z1328⟩,⟨Z2067,Z6840,Z2067,Z2067⟩,(R u88 Z2876 88)⟩,⟨⟨Z495,Z5218,Z495,Z495⟩,⟨(R u20 Z1427 20),Z6192,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R (R u44 Z2266 44) u60 60),(R (R Z7188 u16 16) u80 80),(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,Z3195⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z5521,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1582 93),Z6384,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2495 49),(R (R Z7421 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3883,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1132 88),(R (R Z5794 u39 39) u103 103),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1863,Z6737,Z1863,Z1863⟩,⟨Z2754,Z7691,Z2754,Z2754⟩⟩,⟨⟨(R Z296 u72 72),Z5061,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1350,(R (R Z6042 u16 16) u80 80),Z1350,Z1350⟩,⟨(R u44 Z2150 44),(R (R Z6902 u16 16) u80 80),(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R u113 Z2927 113)⟩,⟨⟨Z511,(R (R Z5265 u60 60) u124 124),Z511,Z511⟩,⟨(R u93 Z1484 93),Z6244,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2322 109),Z7269,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3314 u127 127)⟩,⟨⟨Z715,Z5579,Z715,Z715⟩,⟨Z1645,Z6444,Z1645,Z1645⟩,⟨(R u49 Z2528 49),(R (R Z7451 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4935,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1180 88),(R (R Z5833 u39 39) u103 103),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1936,(R Z6778 u64 64),Z1936,Z1936⟩,⟨Z2779,Z7728,Z2779,Z2779⟩⟩,⟨⟨(R u8 Z354 8),Z5129,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1383,Z6094,Z1383,Z1383⟩,⟨Z2189,Z7007,Z2189,Z2189⟩,Z2982⟩,⟨⟨Z545,(R (R Z5304 u60 60) u124 124),Z545,Z545⟩,⟨(R u29 Z1501 29),(R (R Z6294 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2339 45),Z7318,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3397⟩,⟨⟨Z883,Z5648,Z883,Z883⟩,⟨(R Z1759 u97 97),Z6546,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2575,(R (R Z7475 u16 16) u80 80),Z2575,Z2575⟩,Z3759⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z4993,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R u88 (R (R Z1253 u72 72) u84 84) 88),Z5956,(R u88 (R (R Z1253 u72 72) u84 84) 88),(R u88 (R (R Z1253 u72 72) u84 84) 88)⟩,⟨Z1969,Z6804,Z1969,Z1969⟩,⟨(R Z2835 u127 127),(R Z7841 u64 64),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u65 Z452 65),Z5163,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1406,Z6146,Z1406,Z1406⟩,⟨(R Z2237 u108 108),Z7089,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R Z3023 u60 60)⟩,⟨⟨Z564,(R (R Z5470 u60 60) u124 124),Z564,Z564⟩,⟨(R u93 Z1533 93),(R (R Z6334 u16 16) u80 80),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2395 45),(R (R Z7400 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3495⟩,⟨⟨(R (R Z984 u81 81) u84 84),(R (R Z5705 u60 60) u124 124),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R (R Z1814 u97 97) u103 103),Z6594,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u113 Z2614 113),Z7498,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3866,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1083 93),(R (R Z5764 u39 39) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u44 Z1836 44),Z6692,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u113 Z2713 113),Z7585,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u8 Z262 8),(R (R Z5034 u39 39) u103 103),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1335,Z6008,Z1335,Z1335⟩,⟨(R (R Z2078 u72 72) u103 103),Z6850,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,Z2880⟩,⟨⟨Z499,(R (R Z5227 u39 39) u103 103),Z499,Z499⟩,⟨Z1445,Z6204,Z1445,Z1445⟩,⟨(R u45 Z2301 45),(R (R Z7196 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3207⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z5539 u60 60) u124 124),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R Z1604 u127 127),Z6408,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2506 113),(R (R Z7436 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4908,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1136 88),(R (R Z5804 u60 60) u124 124),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R Z1868 u108 108),(R (R Z6749 u16 16) u80 80),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2764,Z7701,Z2764,Z2764⟩⟩,⟨⟨(R u8 Z302 8),(R (R Z5070 u60 60) u124 124),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1355,Z6058,Z1355,Z1355⟩,⟨Z2161,(R (R Z6932 u16 16) u80 80),Z2161,Z2161⟩,(R u113 Z2939 113)⟩,⟨⟨Z522,Z5278,Z522,Z522⟩,⟨(R u93 Z1488 93),Z6258,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2326 109),(R (R Z7294 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3318⟩,⟨⟨(R Z721 u80 80),Z5603,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1733 u33 33),Z6504,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u49 Z2532 49),(R (R Z7456 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4958 u39 39) u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1187,(R (R Z5844 u60 60) u124 124),Z1187,Z1187⟩,⟨Z1948,(R (R Z6783 u16 16) u80 80),Z1948,Z1948⟩,⟨Z2783,Z7739,Z2783,Z2783⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z5139,(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1391,Z6108,Z1391,Z1391⟩,⟨(R u44 Z2197 44),Z7059,(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z2992⟩,⟨⟨Z550,(R (R Z5310 u60 60) u124 124),Z550,Z550⟩,⟨(R u29 Z1505 29),(R (R Z6306 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2359 109),Z7345,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3427⟩,⟨⟨Z928,Z5666,Z928,Z928⟩,⟨(R Z1763 u97 97),Z6556,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u49 Z2579 49),(R (R Z7479 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3764⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),(R (R Z5004 u39 39) u103 103),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨(R u93 Z1286 93),Z5966,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1974,Z6812,Z1974,Z1974⟩,(R (R Z2839 u103 103) u127 127)⟩,⟨⟨Z472,Z5174,Z472,Z472⟩,⟨Z1410,Z6156,Z1410,Z1410⟩,⟨Z2241,Z7103,Z2241,Z2241⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z573,(R (R Z5478 u60 60) u124 124),Z573,Z573⟩,⟨Z1553,(R (R Z6344 u16 16) u80 80),Z1553,Z1553⟩,⟨(R u109 Z2421 109),(R (R Z7405 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3530⟩,⟨⟨(R u20 Z991 20),Z5721,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1819,Z6608,Z1819,Z1819⟩,⟨Z2626,Z7517,Z2626,Z2626⟩,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3830,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u20 Z999 20),(R (R Z5730 u39 39) u103 103),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1824,(R Z6628 u64 64),Z1824,Z1824⟩,⟨Z2660,Z7536,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z221 65),Z5014,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1304 u81 81),Z5978,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2044,Z6830,Z2044,Z2044⟩,Z2852⟩,⟨⟨Z483,Z5188,Z483,Z483⟩,⟨(R u20 Z1415 20),Z6172,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u44 Z2251 44),Z7139,(R u44 Z2251 44),(R u44 Z2251 44)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u44 Z581 44),Z5490,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u29 Z1565 29),Z6358,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2482 u108 108),(R (R (R Z7410 u16 16) u64 64) u80 80),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3876,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1117 u24 24),Z5772,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1848,(R (R Z6716 u16 16) u80 80),Z1848,Z1848⟩,⟨Z2742,Z7618,Z2742,Z2742⟩⟩,⟨⟨Z283,Z5043,Z283,Z283⟩,⟨Z1343,Z6022,Z1343,Z1343⟩,⟨(R u109 Z2110 109),Z6870,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u88 Z2885 88)⟩,⟨⟨Z504,Z5245,Z504,Z504⟩,⟨(R (R Z1463 u84 84) u124 124),Z6222,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2315 109),Z7210,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3304⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5560 u39 39) u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z6420,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2515 113),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4915,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1167,(R (R Z5817 u39 39) u103 103),Z1167,Z1167⟩,⟨(R u109 Z1905 109),Z6765,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2772,Z7708,Z2772,Z2772⟩⟩,⟨⟨Z343,(R (R Z5099 u60 60) u124 124),Z343,Z343⟩,⟨Z1360,Z6070,Z1360,Z1360⟩,⟨Z2182,(R (R Z6941 u16 16) u80 80),Z2182,Z2182⟩,Z2965⟩,⟨⟨Z537,(R (R Z5288 u39 39) u103 103),Z537,Z537⟩,⟨(R u93 Z1493 93),Z6280,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2332 45),(R (R Z7303 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3326⟩,⟨⟨(R Z748 u16 16),Z5621,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1749,Z6520,Z1749,Z1749⟩,⟨(R u113 Z2553 113),(R (R Z7462 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3729⟩⟩,⟨⟨⟨Z139,Z4964,Z139,Z139⟩,⟨(R u88 Z1236 88),(R (R Z5857 u60 60) u124 124),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z1960,(R (R Z6789 u16 16) u80 80),Z1960,Z1960⟩,⟨(R u63 Z2796 63),Z7774,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z406,(R (R Z5154 u60 60) u124 124),Z406,Z406⟩,⟨Z1396,Z6128,Z1396,Z1396⟩,⟨Z2229,(R (R Z7074 u16 16) u80 80),Z2229,Z2229⟩,Z2997⟩,⟨⟨Z557,(R (R Z5440 u60 60) u124 124),Z557,Z557⟩,⟨(R u29 Z1510 29),(R (R Z6316 u16 16) u80 80),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2364 109),Z7360,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3456⟩,⟨⟨(R Z934 u81 81),Z5678,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R Z1791 u33 33) u39 39),Z6572,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u49 Z2591 49),(R (R Z7486 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3847,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z1009 20),Z5748,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u44 Z1829 44),Z6666,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z7556 u64 64),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z233 65),Z5025,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1322,Z5990,Z1322,Z1322⟩,⟨(R u8 Z2049 8),Z6835,(R u8 Z2049 8),(R u8 Z2049 8)⟩,Z2872⟩,⟨⟨Z489,Z5211,Z489,Z489⟩,⟨(R u20 Z1421 20),Z6180,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u44 Z2260 44),Z7159,(R u44 Z2260 44),(R u44 Z2260 44)⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨Z599,Z5504,Z599,Z599⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6368,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z7415 u16 16) u80 80),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3880,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1122 88),(R (R Z5789 u39 39) u103 103),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1856,(R (R Z6733 u16 16) u80 80),Z1856,Z1856⟩,⟨Z2750,(R Z7622 u64 64),Z2750,Z2750⟩⟩,⟨⟨Z293,Z5052,Z293,Z293⟩,⟨Z1347,Z6030,Z1347,Z1347⟩,⟨(R u109 Z2122 109),(R (R Z6886 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u49 Z2902 49)⟩,⟨⟨Z508,Z5256,Z508,Z508⟩,⟨(R u29 Z1470 29),(R (R Z6234 u16 16) u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2319 109),(R Z7247 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R (R Z3311 u124 124) u127 127)⟩,⟨⟨(R Z694 u16 16),(R (R Z5569 u60 60) u124 124),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1639,Z6434,Z1639,Z1639⟩,⟨(R u49 Z2525 49),(R (R Z7448 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4929 u39 39) u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 Z1175 88),(R (R (R (R Z5825 u39 39) u60 60) u103 103) u124 124),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1924,Z6771,Z1924,Z1924⟩,⟨Z2776,Z7720,Z2776,Z2776⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z5119 u39 39) u103 103),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1374,Z6084,Z1374,Z1374⟩,⟨(R Z2186 u108 108),Z6969,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R Z2972 u60 60)⟩,⟨⟨Z542,(R (R Z5295 u60 60) u124 124),Z542,Z542⟩,⟨(R u93 Z1497 93),Z6288,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2336 45),Z7307,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3392⟩,⟨⟨(R Z773 u80 80),(R (R Z5635 u60 60) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1753,Z6534,Z1753,Z1753⟩,⟨(R u113 Z2557 113),(R (R Z7466 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z4983 u39 39) u103 103),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u88 (R (R Z1250 u72 72) u84 84) 88),(R (R Z5866 u60 60) u124 124),(R u88 (R (R Z1250 u72 72) u84 84) 88),(R u88 (R (R Z1250 u72 72) u84 84) 88)⟩,⟨Z1966,Z6795,Z1966,Z1966⟩,⟨Z2817,Z7785,Z2817,Z2817⟩⟩,⟨⟨(R u65 Z441 65),Z5159,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1403,Z6136,Z1403,Z1403⟩,⟨Z2233,(R (R Z7080 u16 16) u80 80),Z2233,Z2233⟩,(R u63 Z3016 63)⟩,⟨⟨Z561,(R (R Z5461 u60 60) u124 124),Z561,Z561⟩,⟨(R u93 Z1530 93),(R (R Z6328 u16 16) u80 80),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z7386,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3464⟩,⟨⟨Z979,(R (R Z5690 u60 60) u124 124),Z979,Z979⟩,⟨Z1811,Z6586,Z1811,Z1811⟩,⟨(R u113 Z2605 113),Z7492,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨Z35,Z3854,Z35,Z35⟩,⟨(R u93 Z1076 93),(R (R Z5758 u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u44 Z1833 44),Z6680,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u49 Z2682 49),Z7580,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z249 8),(R (R Z5030 u39 39) u103 103),(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1329,Z5998,Z1329,Z1329⟩,⟨Z2068,Z6842,Z2068,Z2068⟩,Z2877⟩,⟨⟨Z496,(R (R Z5219 u60 60) u124 124),Z496,Z496⟩,⟨(R u20 Z1430 20),Z6194,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R (R u44 Z2267 44) u60 60),(R (R Z7191 u16 16) u80 80),(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,Z3197⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z5524 u39 39) u103 103),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1590 93),Z6386,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2496 49),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3884,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1133 88),Z5796,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R Z1865 u108 108),Z6742,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2755,Z7697,Z2755,Z2755⟩⟩,⟨⟨(R Z297 u72 72),Z5062,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1352,(R (R Z6044 u16 16) u80 80),Z1352,Z1352⟩,⟨(R u44 Z2151 44),Z6923,(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u113 Z2928 113)⟩,⟨⟨Z512,Z5266,Z512,Z512⟩,⟨(R u93 Z1485 93),Z6252,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2323 109),Z7280,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨(R Z718 u80 80),(R (R Z5584 u60 60) u124 124),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u88 Z1647 88),(R Z6448 u64 64),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2529 49),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4954,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1181 88),(R (R (R (R Z5835 u39 39) u60 60) u103 103) u124 124),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1937,(R (R Z6779 u16 16) u80 80),Z1937,Z1937⟩,⟨Z2780,Z7733,Z2780,Z2780⟩⟩,⟨⟨(R u8 Z357 8),(R (R Z5130 u39 39) u103 103),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1388,(R Z6100 u64 64),Z1388,Z1388⟩,⟨(R u44 Z2192 44),(R Z7015 u64 64),(R u44 Z2192 44),(R u44 Z2192 44)⟩,Z2989⟩,⟨⟨Z546,Z5305,Z546,Z546⟩,⟨(R u29 Z1502 29),(R (R Z6296 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2356 109),Z7321,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3413⟩,⟨⟨(R u20 Z894 20),(R (R Z5655 u39 39) u103 103),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R Z1760 u97 97),Z6548,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u49 Z2576 49),(R (R Z7476 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3761⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4994 u39 39) u103 103),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1254,Z5958,Z1254,Z1254⟩,⟨Z1971,(R Z6805 u64 64),Z1971,Z1971⟩,(R Z2836 u103 103)⟩,⟨⟨Z455,(R (R Z5165 u39 39) u103 103),Z455,Z455⟩,⟨Z1407,Z6148,Z1407,Z1407⟩,⟨(R Z2238 u108 108),Z7091,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3041⟩,⟨⟨Z565,(R (R Z5473 u39 39) u103 103),Z565,Z565⟩,⟨(R u93 Z1534 93),(R (R Z6336 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z7401 u16 16) u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3498⟩,⟨⟨(R (R Z985 u81 81) u84 84),Z5708,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R Z1815 u97 97),Z6596,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2615 113),(R Z7500 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3868,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1088 93),(R (R (R (R Z5765 u39 39) u60 60) u103 103) u124 124),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1837,Z6694,Z1837,Z1837⟩,⟨(R u113 Z2714 113),(R Z7587 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u8 Z263 8),Z5036,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1336,Z6012,Z1336,Z1336⟩,⟨(R (R Z2079 u72 72) u103 103),(R Z6855 u64 64),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,(R u88 Z2881 88)⟩,⟨⟨Z500,(R (R Z5232 u60 60) u124 124),Z500,Z500⟩,⟨Z1451,Z6210,Z1451,Z1451⟩,⟨(R u45 Z2303 45),(R (R Z7199 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3208⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5542,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1606,Z6410,Z1606,Z1606⟩,⟨(R u113 Z2507 113),(R (R Z7438 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3620⟩⟩,⟨⟨⟨Z87,Z4911,Z87,Z87⟩,⟨(R u88 Z1137 88),(R (R Z5808 u60 60) u124 124),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R Z1869 u108 108),Z6755,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2768,Z7702,Z2768,Z2768⟩⟩,⟨⟨(R u8 Z303 8),Z5071,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1356,Z6060,Z1356,Z1356⟩,⟨Z2170,(R (R Z6935 u16 16) u80 80),Z2170,Z2170⟩,Z2942⟩,⟨⟨Z524,Z5281,Z524,Z524⟩,⟨(R u93 Z1489 93),Z6264,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2328 109),(R (R Z7296 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3319⟩,⟨⟨Z722,(R (R Z5605 u60 60) u124 124),Z722,Z722⟩,⟨(R Z1734 u33 33),Z6510,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u113 Z2549 113),(R (R Z7457 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4959,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1193,Z5845,Z1193,Z1193⟩,⟨Z1951,(R (R Z6784 u16 16) u80 80),Z1951,Z1951⟩,⟨Z2784,Z7742,Z2784,Z2784⟩⟩,⟨⟨(R (R u8 Z376 8) u24 24),(R (R Z5140 u39 39) u103 103),(R (R u8 Z376 8) u24 24),(R (R u8 Z376 8) u24 24)⟩,⟨Z1392,(R (R Z6110 u16 16) u80 80),Z1392,Z1392⟩,⟨(R u44 Z2198 44),Z7064,(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R Z2993 u124 124)⟩,⟨⟨Z551,(R (R Z5423 u39 39) u103 103),Z551,Z551⟩,⟨(R u29 Z1506 29),(R (R Z6308 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2360 109),Z7347,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3430⟩,⟨⟨(R (R Z930 u81 81) u84 84),(R (R Z5669 u60 60) u124 124),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1765,Z6560,Z1765,Z1765⟩,⟨(R u49 Z2586 49),(R (R Z7481 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3765⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u84 84),Z5008,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨(R u93 Z1287 93),(R (R Z5970 u16 16) u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1975,Z6813,Z1975,Z1975⟩,Z2840⟩,⟨⟨Z475,(R (R Z5175 u60 60) u124 124),Z475,Z475⟩,⟨Z1411,Z6158,Z1411,Z1411⟩,⟨(R u44 Z2243 44),Z7120,(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨(R u44 Z574 44),(R (R Z5481 u39 39) u103 103),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u29 Z1554 29),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2435,(R (R Z7406 u16 16) u80 80),Z2435,Z2435⟩,Z3531⟩,⟨⟨(R u20 Z992 20),(R (R Z5722 u60 60) u124 124),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u44 Z1820 44),Z6612,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2628,Z7519,Z2628,Z2628⟩,Z3821⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30162 ok30162)
