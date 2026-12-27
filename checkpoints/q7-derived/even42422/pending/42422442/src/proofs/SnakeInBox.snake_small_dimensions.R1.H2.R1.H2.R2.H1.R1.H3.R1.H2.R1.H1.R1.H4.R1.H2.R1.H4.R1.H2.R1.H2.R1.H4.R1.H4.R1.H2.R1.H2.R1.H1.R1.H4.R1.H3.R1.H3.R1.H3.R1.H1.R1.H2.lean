import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s32480 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3408193) (lf 7969822192339821985828) (lf 155653)) (node (lf 3288653833) (lf 116557896908816) (lf 3288653833) (lf 3288653833)) (node (lf 44535120453641) (lf 9298113888429124780108) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676933) (lf 1099009161364930670) (lf 15906676933) (lf 15906676933))) (node (node (lf 9740205138888510980100) (lf 3260771) (lf 8781623047872106397734) (lf 9740205138888510980100)) (node (lf 1071961176664260750) (lf 7822203199355556839452) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5436416017) (lf 1062934733606715404) (lf 5436416017) (lf 5436416017)) (node (lf 16040911023) (lf 7305739390291907379208) (lf 16040911023) (lf 16040911023))) (node (node (lf 26939175837705) (lf 1143993478645571600) (lf 972878683172438072) (lf 26939175837705)) (node (lf 9076626847213796245654) (lf 123157516910646) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116066455) (lf 1071946881670430756) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577896633) (lf 8560117989505461846028) (lf 16577896633) (lf 16577896633))) (node (node (lf 14564139157) (lf 918834384642531382) (lf 14564139157) (lf 14564139157)) (node (lf 4362592311) (lf 9371810776238875213870) (lf 4362592311) (lf 4362592311)) (node (lf 16980386013) (lf 1130512371275055172) (lf 16980386013) (lf 16980386013)) (node (lf 3260681) (lf 7231871355800711905300) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1335443) (lf 3424585) (lf 9076689887159191650340) (lf 1335443)) (node (lf 10920940896786177097736) (lf 8264952072126085890064) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 1663051) (lf 698139315229851656) (lf 1663051) (lf 1663051)) (node (lf 15638257863) (lf 7305550239107557474312) (lf 15638257863) (lf 15638257863))) (node (node (lf 42333143965709) (lf 3252619) (lf 1107986671322202160) (lf 42333143965709)) (node (lf 12282405043) (lf 954848888547246108) (lf 12282405043) (lf 12282405043)) (node (lf 16309215443) (lf 891797947900542990) (lf 16309215443) (lf 16309215443)) (node (lf 7986913395) (lf 891787501600555016) (lf 7986913395) (lf 7986913395))) (node (node (lf 936828446616682632) (lf 13087703092) (lf 9002983993249698086980) (lf 936828446616682632)) (node (lf 1515701) (lf 116561923440716) (lf 1515701) (lf 1515701)) (node (lf 123709622509781) (lf 1130522264866586662) (lf 123709622509781) (lf 123709622509781)) (node (lf 1007731) (lf 9076861010750892507148) (lf 1007731) (lf 1007731))) (node (node (lf 85837127663780156267462668) (lf 1135012670153392192) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362543153) (lf 963869282075738164) (lf 4362543153) (lf 4362543153)) (node (lf 15101321431) (lf 1107993270875504708) (lf 15101321431) (lf 15101321431)) (node (lf 3326231) (lf 7969885233938512265236) (lf 3326231) (lf 3326231)))) (node (node (node (lf 11074084997) (lf 3375445) (lf 9076861023945032040484) (lf 11074084997)) (node (lf 90671650296583557193433100) (lf 1143993478645612560) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 100344827939107644646129676) (lf 972862740790706184) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906726091) (lf 8559964864919107715080) (lf 15906726091) (lf 15906726091))) (node (node (lf 112710479126669) (lf 3408255) (lf 108860241657904) (lf 112710479126669)) (node (lf 64324987297813) (lf 105564659515436) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400518164) (lf 1130512368053829652) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16443662549) (lf 9003074032256896827400) (lf 16443662549) (lf 16443662549))) (node (node (lf 10182981059645083369476) (lf 15033983072) (lf 9076843028238220197958) (lf 10182981059645083369476)) (node (lf 1564843) (lf 7527055302971760164908) (lf 1564843) (lf 1564843)) (node (lf 680011) (lf 138002668585008) (lf 680011) (lf 680011)) (node (lf 9335178535360133824700) (lf 7969741115451901263886) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1351843) (lf 1144026463994478659) (lf 1351843) (lf 1351843)) (node (lf 1614019) (lf 8265105215404137693238) (lf 1614019) (lf 1614019)) (node (lf 123709958095056) (lf 1130537660177088582) (lf 123709958095056) (lf 123709958095056)) (node (lf 3424553) (lf 1107967979624464406) (lf 3424553) (lf 3424553)))) (node (node (node (lf 2617434119) (lf 3359067) (lf 8560118003799113007142) (lf 2617434119)) (node (lf 1433647) (lf 10469572636) (lf 1433647) (lf 1433647)) (node (lf 8707854107422429315212) (lf 698139315498287116) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906676941) (lf 7305658325498614562824) (lf 15906676941) (lf 15906676941))) (node (node (lf 96216999387271) (lf 810727102260609040) (lf 134149009473584) (lf 96216999387271)) (node (lf 1499191) (lf 138550143057966) (lf 1499191) (lf 1499191)) (node (lf 65426915254343) (lf 1130531059885998102) (lf 65426915254343) (lf 65426915254343)) (node (lf 13798700558169410289718) (lf 7231862344203410636812) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1252047976952643590) (lf 1008900880973979692) (lf 9076861061328427384936) (lf 1252047976952643590)) (node (lf 4094074909) (lf 7822338316140471222316) (lf 4094074909) (lf 4094074909)) (node (lf 2056395) (lf 1130512370469748792) (lf 2056395) (lf 2056395)) (node (lf 1729453183866994784) (lf 7969885230639977381902) (lf 1729453183866994784) (lf 1729453183866994784))) (node (node (lf 6912663591) (lf 1144052852273938467) (lf 6912663591) (lf 6912663591)) (node (lf 8412670172895966150788) (lf 9371900858127027437632) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892515) (lf 1044953871208480856) (lf 1892515) (lf 1892515)) (node (lf 3424565) (lf 9002758795676143108132) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 7674728330355460833316) (lf 1106053)) (node (lf 7046750217) (lf 139647641436176) (lf 7046750217) (lf 7046750217)) (node (lf 48933703852101) (lf 9371954907919625748556) (lf 48933703852101) (lf 48933703852101)) (node (lf 15369543845) (lf 6124949611188743929864) (lf 15369543845) (lf 15369543845))) (node (node (lf 1006739467) (lf 3244397) (lf 9003056034351061729318) (lf 1006739467)) (node (lf 35737416622125) (lf 810733699665920028) (lf 35737416622125) (lf 35737416622125)) (node (lf 53331750395921) (lf 698140415144149006) (lf 53331750395921) (lf 53331750395921)) (node (lf 1144045712696983726) (lf 7305793433487435923464) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 44533509398541) (lf 774708756574732316) (lf 1098979472739041336) (lf 44533509398541)) (node (lf 35737953558581) (lf 112163071557696) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076770979996205891734) (lf 137999849750566) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16443580633) (lf 7969876222341210996748) (lf 16443580633) (lf 16443580633))) (node (node (lf 118759605059732) (lf 107215269199936) (lf 118759605059732) (lf 118759605059732)) (node (lf 8523341879) (lf 8265096203806836424750) (lf 8523341879) (lf 8523341879)) (node (lf 14832803997) (lf 972885277557686299) (lf 14832803997) (lf 14832803997)) (node (lf 3244301) (lf 882786895388868628) (lf 3244301) (lf 3244301)))) (node (node (node (lf 872488965) (lf 3440973) (lf 8781587017975575740452) (lf 872488965)) (node (lf 11745468587) (lf 7822239221555506102288) (lf 11745468587) (lf 11745468587)) (node (lf 1053954476615417994) (lf 747682759421771784) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040911015) (lf 6051198663690790535176) (lf 16040911015) (lf 16040911015))) (node (node (lf 81000833945388945089052676) (lf 3449251) (lf 972885277557686320) (lf 81000833945388945089052676)) (node (lf 16308953267) (lf 7822338307344378200092) (lf 16308953267) (lf 16308953267)) (node (lf 64327403610195) (lf 1044920335231418382) (lf 64327403610195) (lf 64327403610195)) (node (lf 16443662515) (lf 936823497874341896) (lf 16443662515) (lf 16443662515))) (node (node (lf 1204243) (lf 13087801408) (lf 8781713136357328388164) (lf 1204243)) (node (lf 516147) (lf 139651667968076) (lf 516147) (lf 516147)) (node (lf 15101272279) (lf 1071947981182058534) (lf 15101272279) (lf 15101272279)) (node (lf 2056427) (lf 738668407435853838) (lf 2056427) (lf 2056427))) (node (node (lf 990895282651873420) (lf 1144021520621748288) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 96718788228421268288241712) (lf 9371954894725486215220) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1843297) (lf 936857584546742342) (lf 1843297) (lf 1843297)) (node (lf 3473693) (lf 738672805482364950) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221601413) (lf 3490133) (lf 891803990382477350) (lf 13221601413)) (node (lf 90673421238057828838834188) (lf 9371864802941729341456) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 112713566560397) (lf 1062934733338279944) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941613) (lf 6789140484234552836104) (lf 1941613) (lf 1941613))) (node (node (lf 112711552966797) (lf 3539327) (lf 1044953867785797680) (lf 112711552966797)) (node (lf 93091568025198314593222676) (lf 117659287601196) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134704738771141) (lf 1044920335634071572) (lf 134704738771141) (lf 134704738771141)) (node (lf 16980549845) (lf 1098953084459974664) (lf 16980549845) (lf 16980549845))) (node (node (lf 14295408787) (lf 17046683715) (lf 1071965571556163654) (lf 14295408787)) (node (lf 1466523) (lf 7822230229749414133804) (lf 1466523) (lf 1466523)) (node (lf 1827037) (lf 138004279394352) (lf 1827037) (lf 1827037)) (node (lf 115457138711704186634616894) (lf 891790796242944014) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1351717) (lf 1008922871206674499) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 954868679756546112) (lf 1613893) (lf 1613893)) (node (lf 827427) (lf 972891879123910736) (lf 827427) (lf 827427)) (node (lf 3391789) (lf 8560262110191096102934) (lf 3391789) (lf 3391789)))) (node (node (node (lf 10134560903) (lf 3490139) (lf 8560172046994641551398) (lf 10134560903)) (node (lf 61026184060943) (lf 123155772080156) (lf 61026184060943) (lf 61026184060943)) (node (lf 5436399631) (lf 85221546786828) (lf 5436399631) (lf 5436399631)) (node (lf 15906480301) (lf 8707610875103090622472) (lf 15906480301) (lf 15906480301))) (node (node (lf 95667176464518) (lf 878307490117713936) (lf 7969876246530466807864) (lf 95667176464518)) (node (lf 65424767508503) (lf 12080185396) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426781003799) (lf 747687708499165220) (lf 65426781003799) (lf 65426781003799)) (node (lf 17114783975) (lf 8560027917512914272268) (lf 17114783975) (lf 17114783975))) (node (node (lf 14429642899) (lf 95668450951214) (lf 14429642899) (lf 14429642899)) (node (lf 8389107741) (lf 9371864818334892130348) (lf 8389107741) (lf 8389107741)) (node (lf 6510321749) (lf 1044936279022436408) (lf 6510321749) (lf 6510321749)) (node (lf 3195139) (lf 8560262105793049591822) (lf 3195139) (lf 3195139))) (node (node (lf 127005338427527) (lf 6346382602065745772560) (lf 127005338427527) (lf 127005338427527)) (node (lf 127008023044231) (lf 9298167925027583557696) (lf 127008023044231) (lf 127008023044231)) (node (lf 7852597349) (lf 138003205849176) (lf 7852597349) (lf 7852597349)) (node (lf 3359031) (lf 891802890870849572) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597573) (lf 3260741) (lf 9076680879959936892964) (lf 1597573)) (node (lf 3825508361) (lf 7822194185559232315408) (lf 3825508361) (lf 3825508361)) (node (lf 48933166948361) (lf 9371954912317672259668) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047274535) (lf 7674476113383164837896) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476770955) (lf 3285391) (lf 1098969577134391334) (lf 11476770955)) (node (lf 35737416622097) (lf 8264961085922410414108) (lf 35737416622097) (lf 35737416622097)) (node (lf 15101206673) (lf 738668412469018638) (lf 15101206673) (lf 15101206673)) (node (lf 15906709713) (lf 8707745983091911983112) (lf 15906709713) (lf 15906709713))) (node (node (lf 5436219409) (lf 954870333855924252) (lf 8707755023276515573828) (lf 5436219409)) (node (lf 106115288719541) (lf 138551351017536) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332287348821) (lf 882796796832153638) (lf 53332287348821) (lf 53332287348821)) (node (lf 135256306680024) (lf 8707754992490189996044) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 237595) (lf 954868685058244672) (lf 237595) (lf 237595)) (node (lf 17114341567) (lf 8264961099116549947444) (lf 17114341567) (lf 17114341567)) (node (lf 9298167940976408625308) (lf 1044942876092203076) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3260687) (lf 7305739396888977145876) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1409392645) (lf 3359055) (lf 8560262117887677497380) (lf 1409392645)) (node (lf 15772016811) (lf 7822284257551779889168) (lf 15772016811) (lf 15772016811)) (node (lf 59928820162629) (lf 828747552714588168) (lf 59928820162629) (lf 59928820162629)) (node (lf 9076870068535266164902) (lf 7305577260705321746440) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 95117487743115) (lf 3391869) (lf 1098986069003108400) (lf 95117487743115)) (node (lf 31339638579237) (lf 7896161312436369653788) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327403610133) (lf 1130534357884059662) (lf 64327403610133) (lf 64327403610133)) (node (lf 9224480056519836713138) (lf 9002983960264349253640) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7748434236364146507923) (lf 13691805772) (lf 7969930297422576746566) (lf 7748434236364146507923)) (node (lf 352283) (lf 139652204838996) (lf 352283) (lf 352283)) (node (lf 1843417) (lf 1130538757541249062) (lf 1843417) (lf 1843417)) (node (lf 114852675792889672658288700) (lf 7674584203072756809742) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6510092317) (lf 117660831105096) (lf 6510092317) (lf 6510092317)) (node (lf 12953567420) (lf 7896071254737473241142) (lf 12953567420) (lf 12953567420)) (node (lf 8657838169) (lf 1044943975603830854) (lf 8657838169) (lf 8657838169)) (node (lf 3244321) (lf 7969732112650693017622) (lf 3244321) (lf 3244321)))) (node (node (node (lf 7231862348606289805445) (lf 3424599) (lf 1071947978161651750) (lf 7231862348606289805445)) (node (lf 130304812884133) (lf 9298167898639304491024) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912724033677) (lf 1098953083653939208) (lf 114912724033677) (lf 114912724033677)) (node (lf 13429788191944845590572) (lf 7969732104954111623176) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 7527046286980976582794) (lf 878287698908119056) (lf 1108004263508508720) (lf 7527046286980976582794)) (node (lf 134702591025317) (lf 98967723868206) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704470204565) (lf 1098963531162615828) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443416757) (lf 7305550241306580729868) (lf 16443416757) (lf 16443416757))) (node (node (lf 12147925125) (lf 810742501865848876) (lf 972891877311971408) (lf 12147925125)) (node (lf 2056347) (lf 864785691287486508) (lf 2056347) (lf 2056347)) (node (lf 1810587) (lf 134150821412912) (lf 1810587) (lf 1810587)) (node (lf 1148555360443678910) (lf 7305739393590442262542) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 125906229502117) (lf 1008923970718318659) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681079912863791333380) (lf 7822338327135587500096) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892581) (lf 1062963871671484496) (lf 1892581) (lf 1892581)) (node (lf 3522861) (lf 6789149506826970382372) (lf 3522861) (lf 3522861)))) (node (node (node (lf 11208351879) (lf 3408225) (lf 7969885243834116915238) (lf 11208351879)) (node (lf 91277957943850287122169894) (lf 774704902646890524) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12322920488879407054918) (lf 1130511268005314572) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 9298226494919463764140) (lf 882780298319101960) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1140973581) (lf 954870333050617872) (lf 7969885253729721565240) (lf 1140973581)) (node (lf 93696104730989123407855638) (lf 123157382692916) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103366625961301253300994070) (lf 828752501791981604) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577781943) (lf 8560036924712169029644) (lf 16577781943) (lf 16577781943))) (node (node (lf 963870385950048390) (lf 819754099167117364) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16980123837) (lf 9298167914032467279916) (lf 16980123837) (lf 16980123837)) (node (lf 6241820749) (lf 1130534360702631992) (lf 6241820749) (lf 6241820749)) (node (lf 3285391) (lf 7231799298206673846292) (lf 3285391) (lf 3285391))) (node (node (lf 1035923583015338118) (lf 8264843985735028801552) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1035945575395639430) (lf 1008918473160097864) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315693605) (lf 1130534363923857512) (lf 7315693605) (lf 7315693605)) (node (lf 3359035) (lf 1062939679261065252) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597575) (lf 3211591) (lf 8560181053094384680996) (lf 1597575)) (node (lf 7046897713) (lf 6715425569931664982032) (lf 7046897713) (lf 7046897713)) (node (lf 57729796874249) (lf 9372081019704308629600) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986798631) (lf 9002641686692668473352) (lf 7986798631) (lf 7986798631))) (node (node (lf 7453250302387237781643) (lf 3277173) (lf 972878680487821360) (lf 7453250302387237781643)) (node (lf 4362477585) (lf 8265006121918684200988) (lf 4362477585) (lf 4362477585)) (node (lf 102158438002440724053245970) (lf 137998239137806) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 15973843152) (lf 7969885227341442498568) (lf 15973843152) (lf 15973843152))) (node (node (lf 114908697059465) (lf 13087637548) (lf 8707800059272789360708) (lf 114908697059465)) (node (lf 12953526455) (lf 14362001480) (lf 12953526455) (lf 12953526455)) (node (lf 1549291054346977364) (lf 936839992360697894) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 135255501242552) (lf 8707836057283482812428) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 1269907) (lf 963875879145463872) (lf 1269907) (lf 1269907)) (node (lf 1144019871287656622) (lf 7896071253637961613364) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 8523620447) (lf 1130533261996294212) (lf 8523620447) (lf 8523620447)) (node (lf 3326229) (lf 7305793440084505690132) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630683653) (lf 3539279) (lf 972867688056160292) (lf 4630683653)) (node (lf 26941055082509) (lf 918813493921644560) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939109294114947140) (lf 891797947497889800) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1908965) (lf 9002677715489687502856) (lf 1908965) (lf 1908965))) (node (node (lf 86321394720901) (lf 3506557) (lf 1044943972181000240) (lf 86321394720901)) (node (lf 64324987412501) (lf 9371954881531346681884) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762089264516544363790356) (lf 85222083657748) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 68727329169461) (lf 9003056017858387312648) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 46732801187861) (lf 14362894422) (lf 8560262136579375169606) (lf 46732801187861)) (node (lf 1548459) (lf 138553498501216) (lf 1548459) (lf 1548459)) (node (lf 761883) (lf 138001863180336) (lf 761883) (lf 761883)) (node (lf 1139548161054703836) (lf 9002749776382260445198) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 158336117374992) (lf 963882476215304259) (lf 158336117374992) (lf 158336117374992)) (node (lf 565315) (lf 1008906378532159542) (lf 565315) (lf 565315)) (node (lf 123709890961617) (lf 1071965573368102982) (lf 123709890961617) (lf 123709890961617)) (node (lf 3326245) (lf 8560036930209727168534) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4764803079) (lf 3211609) (lf 7231952430489609371686) (lf 4764803079)) (node (lf 1062944631225090188) (lf 95667980976156) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854109071898132676) (lf 1130538755527983112) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726061) (lf 738665114269679624) (lf 15906726061) (lf 15906726061))) (node (node (lf 3154255887) (lf 774698305241579536) (lf 127551939608624) (lf 3154255887)) (node (lf 9002857885867424759956) (lf 112161863598126) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9002984002601856041108) (lf 891797948437413910) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 69826975260759) (lf 8707502790911056789516) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 117110136348821) (lf 918841537910636588) (lf 9003056061838852423768) (lf 117110136348821)) (node (lf 4362575917) (lf 9371810775139363586092) (lf 4362575917) (lf 4362575917)) (node (lf 1826971) (lf 882806686598234139) (lf 1826971) (lf 1826971)) (node (lf 70927023841377) (lf 7969876223440722624526) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 1026919682161262724) (lf 1135030262339436640) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1026937276964839618) (lf 9371864829330008408128) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1876131) (lf 1107999867945271376) (lf 1876131) (lf 1876131)) (node (lf 3522863) (lf 7969741127546529169444) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13356032135) (lf 3539297) (lf 8560226090190170095654) (lf 13356032135)) (node (lf 131403384938639) (lf 9371720694350722990108) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436448841) (lf 972862741059141644) (lf 5436448841) (lf 5436448841)) (node (lf 8523735087) (lf 1044909887320358920) (lf 8523735087) (lf 8523735087))) (node (node (lf 44531361898505) (lf 1008885487811190800) (lf 8560226100085774745656) (lf 44531361898505)) (node (lf 135801968320663) (lf 12214403126) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441649815) (lf 936838892849070116) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204310192311) (lf 891789696731316236) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 14563860617) (lf 1008905279020490804) (lf 14563860617) (lf 14563860617)) (node (lf 12684992669) (lf 7896026214343152943150) (lf 12684992669) (lf 12684992669)) (node (lf 6241755165) (lf 138001058365496) (lf 6241755165) (lf 6241755165)) (node (lf 3514795) (lf 7674584206371291693076) (lf 3514795) (lf 3514795))) (node (node (lf 3825524773) (lf 100065222246416) (lf 3825524773) (lf 3825524773)) (node (lf 57729259987013) (lf 1135024762163740744) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443580645) (lf 1071986464089030764) (lf 16443580645) (lf 16443580645)) (node (lf 3506491) (lf 90168543805476) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 90119) (lf 3473729) (lf 8560118002699601379364) (lf 90119)) (node (lf 7046832167) (lf 117657408552976) (lf 7046832167) (lf 7046832167)) (node (lf 57730333745223) (lf 8265105227498765598796) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906676901) (lf 1108016360619688046) (lf 15906676901) (lf 15906676901))) (node (node (lf 9731907719) (lf 3342691) (lf 972868787567788070) (lf 9731907719)) (node (lf 1071961176664227982) (lf 8264925057125391384604) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6510223377) (lf 1071941932861472780) (lf 6510223377) (lf 6510223377)) (node (lf 17114718383) (lf 7969822176946659196936) (lf 17114718383) (lf 17114718383))) (node (node (lf 44531361882121) (lf 10940022812) (lf 9076861034940148318264) (lf 44531361882121)) (node (lf 9076653869361651826838) (lf 138550679928886) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061571270) (lf 1107975678689460260) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577798361) (lf 828739305840508940) (lf 16577798361) (lf 16577798361))) (node (node (lf 14564139145) (lf 1008906383028650038) (lf 14564139145) (lf 14564139145)) (node (lf 4362592303) (lf 1144009971320029230) (lf 4362592303) (lf 4362592303)) (node (lf 15101304989) (lf 936856480001851419) (lf 15101304989) (lf 15101304989)) (node (lf 3326217) (lf 7969741118750436147220) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597587) (lf 3457353) (lf 891802894763343908) (lf 1597587)) (node (lf 1400875) (lf 9297969740255699828752) (lf 1400875) (lf 1400875)) (node (lf 630859) (lf 698140414741495816) (lf 630859) (lf 630859)) (node (lf 15638257831) (lf 7674485120582419595272) (lf 15638257831) (lf 15638257831))) (node (node (lf 42334217707533) (lf 3277175) (lf 101163660148784) (lf 42334217707533)) (node (lf 12148170899) (lf 963856087936204828) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 1130512367651176462) (lf 14430134419) (lf 14430134419)) (node (lf 7852679251) (lf 7969930263337716285448) (lf 7852679251) (lf 7852679251))) (node (node (lf 114358941237388) (lf 12885426211) (lf 972885280242204740) (lf 114358941237388)) (node (lf 1581241) (lf 117661435084876) (lf 1581241) (lf 1581241)) (node (lf 14564384981) (lf 1044926383417786406) (lf 14564384981) (lf 14564384981)) (node (lf 2072827) (lf 6051198666989325418510) (lf 2072827) (lf 2072827))) (node (node (lf 846763051944411276) (lf 1135012667535679552) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 70922862534705) (lf 1008905279020531764) (lf 70922862534705) (lf 70922862534705)) (node (lf 17114603743) (lf 1130538759554515012) (lf 17114603743) (lf 17114603743)) (node (lf 3375389) (lf 8560181044298291658772) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221568645) (lf 3391829) (lf 1098968477622763556) (lf 13221568645)) (node (lf 90673421238059478307651620) (lf 7822338300747308433424) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100344827939109294114897932) (lf 1130522262853320712) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906726059) (lf 8707538817509052563464) (lf 15906726059) (lf 15906726059))) (node (node (lf 112711552868493) (lf 3441023) (lf 972891874627551280) (lf 112711552868493)) (node (lf 93089501971846011145191444) (lf 11543314476) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 119311307530437) (lf 936833944576983060) (lf 119311307530437) (lf 119311307530437)) (node (lf 16443662517) (lf 9076861008551869251592) (lf 16443662517) (lf 16443662517))) (node (node (lf 10182981059645553156100) (lf 16912769148) (lf 1044943973791891526) (lf 10182981059645553156100)) (node (lf 1564827) (lf 8264925065921484406828) (lf 1564827) (lf 1564827)) (node (lf 1007699) (lf 118757658394672) (lf 1007699) (lf 1007699)) (node (lf 2089087) (lf 747675612059320334) (lf 2089087) (lf 2089087))) (node (node (lf 1368227) (lf 963886874261880899) (lf 1368227) (lf 1368227)) (node (lf 1630403) (lf 9371909859828724056118) (lf 1630403) (lf 1630403)) (node (lf 123709958062288) (lf 1107994370387132486) (lf 123709958062288) (lf 123709958062288)) (node (lf 3244331) (lf 82471962411030) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4764917767) (lf 3391835) (lf 828753599491670054) (lf 4764917767)) (node (lf 26941189349415) (lf 112160655638556) (lf 26941189349415) (lf 26941189349415)) (node (lf 8707854109071898083468) (lf 1130484879725854732) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906676909) (lf 7674593206973476683784) (lf 15906676909) (lf 15906676909))) (node (node (lf 783705509597364358) (lf 819744752043212816) (lf 135248521117744) (lf 783705509597364358)) (node (lf 31339772796951) (lf 139649654702126) (lf 31339772796951) (lf 31339772796951)) (node (lf 48934106488855) (lf 1062934734277804054) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114783987) (lf 7305649320498383061004) (lf 17114783987) (lf 17114783987))) (node (node (lf 10256777044238822162438) (lf 1008913530458210348) (lf 9076870070726705397868) (lf 10256777044238822162438)) (node (lf 8389107765) (lf 7896125292435443646508) (lf 8389107765) (lf 8389107765)) (node (lf 1663131) (lf 936849887965347896) (lf 1663131) (lf 1663131)) (node (lf 1729453183866994752) (lf 8560181040999756775438) (lf 1729453183866994752) (lf 1729453183866994752))) (node (node (lf 88859811120685952352403462) (lf 1144052854756982908) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630279) (lf 8265105220901695832128) (lf 1630279) (lf 1630279)) (node (lf 1925283) (lf 1130531064315183192) (lf 1925283) (lf 1925283)) (node (lf 3473717) (lf 747687706687225892) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1138821) (lf 3178821) (lf 7969876235535350530084) (lf 1138821)) (node (lf 3825606693) (lf 7084324422609508073488) (lf 3825606693) (lf 3825606693)) (node (lf 57729796874309) (lf 8265105231896812109908) (lf 57729796874309) (lf 57729796874309)) (node (lf 9003074085041038983332) (lf 630578717843881992) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 2885787659) (lf 3260781) (lf 1044926381605847078) (lf 2885787659)) (node (lf 26941189365777) (lf 8264952078723155656732) (lf 26941189365777) (lf 26941189365777)) (node (lf 12396644407632368042000) (lf 1130485979371716622) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16040960233) (lf 7674728314962298044424) (lf 16040960233) (lf 16040960233))) (node (node (lf 3288473609) (lf 810737553593761820) (lf 7674737355146901635140) (lf 3288473609)) (node (lf 3825655861) (lf 116561118134336) (lf 3825655861) (lf 3825655861)) (node (lf 9076798002144061472918) (lf 828753601303609382) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16443580601) (lf 8560172032700990390284) (lf 16443580601) (lf 16443580601))) (node (node (lf 972878684649324680) (lf 918839888039215168) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 8523341871) (lf 8265105211006091182126) (lf 8523341871) (lf 8523341871)) (node (lf 16980353229) (lf 972885282054144068) (lf 16980353229) (lf 16980353229)) (node (lf 3260685) (lf 1107966880112836628) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1409359877) (lf 3457357) (lf 9002947946860493013028) (lf 1409359877)) (node (lf 11611234443) (lf 8264961079325340647440) (lf 11611234443) (lf 11611234443)) (node (lf 1679437) (lf 1130494775062216712) (lf 1679437) (lf 1679437)) (node (lf 16577781959) (lf 666607514862911496) (lf 16577781959) (lf 16577781959))) (node (node (lf 81000834017446539126980612) (lf 3187075) (lf 1044942872669356080) (lf 81000834017446539126980612)) (node (lf 16308920467) (lf 8265060165114212745244) (lf 16308920467) (lf 16308920467)) (node (lf 64327135158293) (lf 1130531059349127182) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880275) (lf 8560262102494514708488) (lf 16577880275) (lf 16577880275))) (node (node (lf 1543675923) (lf 589891) (lf 9076861041537218084932) (lf 1543675923)) (node (lf 516139) (lf 117661971955796) (lf 516139) (lf 516139)) (node (lf 1777879) (lf 1130534359494672422) (lf 1777879) (lf 1777879)) (node (lf 2072701) (lf 6789140487533087719438) (lf 2072701) (lf 2072701))) (node (node (lf 8117414155484147122316) (lf 112155286896675) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115624304824) (lf 864791188845625398) (lf 106115624304824) (lf 106115624304824)) (node (lf 8657838173) (lf 1130517868967493702) (lf 8657838173) (lf 8657838173)) (node (lf 3490077) (lf 7231862349700968775702) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11074183301) (lf 3539285) (lf 936839987327270950) (lf 11074183301)) (node (lf 90673421238059478307602444) (lf 8265096187314162008080) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130305886871693) (lf 1130533257969762312) (lf 130305886871693) (lf 130305886871693)) (node (lf 68726792478797) (lf 7231862342004387381256) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 6346382602072256233604) (lf 3211649) (lf 1062968266563715120) (lf 6346382602072256233604)) (node (lf 134702322573461) (lf 123156845821996) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311307415701) (lf 1130531059751780372) (lf 119311307415701) (lf 119311307415701)) (node (lf 16980549813) (lf 6051171644292049518604) (lf 16980549813) (lf 16980549813))) (node (node (lf 10537312389) (lf 17047249022) (lf 1098987169320435782) (lf 10537312389)) (node (lf 2056371) (lf 7896017206044386557996) (lf 2056371) (lf 2056371)) (node (lf 1810643) (lf 129752774836272) (lf 1810643) (lf 1810643)) (node (lf 115457138711704186097745982) (lf 936826793187737614) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 3557138469) (lf 1008922877850550356) (lf 3557138469) (lf 3557138469)) (node (lf 46734412161093) (lf 963875879145504832) (lf 46734412161093) (lf 46734412161093)) (node (lf 876647) (lf 1130522267685158992) (lf 876647) (lf 876647)) (node (lf 3440941) (lf 9076843001849941131286) (lf 3440941) (lf 3440941)))) (node (node (node (lf 11208302727) (lf 3539291) (lf 8707745999584586399782) (lf 11208302727)) (node (lf 61026049810447) (lf 138548935098396) (lf 61026049810447) (lf 61026049810447)) (node (lf 7449747471) (lf 137998104920076) (lf 7449747471) (lf 7449747471)) (node (lf 139104127590605) (lf 9002758780282980319240) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 95667109314694) (lf 918813493921603600) (lf 8560172056890246201400) (lf 95667109314694)) (node (lf 65424633159703) (lf 112162266251316) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232641372183) (lf 90163174998043) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114783959) (lf 747674507178983436) (lf 17114783959) (lf 17114783959))) (node (node (lf 12282159239) (lf 918829992434565166) (lf 12282159239) (lf 12282159239)) (node (lf 12953559221) (lf 7896161321232462676012) (lf 12953559221) (lf 12953559221)) (node (lf 6510321741) (lf 1130531062167699512) (lf 6510321741) (lf 6510321741)) (node (lf 3219847) (lf 9002983963562884136974) (lf 3219847) (lf 3219847))) (node (node (lf 127005875298439) (lf 6420169578360718196752) (lf 127005875298439) (lf 127005875298439)) (node (lf 126458200121538) (lf 9371954901322555981888) (lf 126458200121538) (lf 126458200121538)) (node (lf 7047258181) (lf 1062977065811017832) (lf 7047258181) (lf 7047258181)) (node (lf 3408183) (lf 936838887815643172) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1138823) (lf 3293509) (lf 882795695508586532) (lf 1138823)) (node (lf 7046897701) (lf 9297933711458680799248) (lf 7046897701) (lf 7046897701)) (node (lf 57729259970569) (lf 9298167937122211463254) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986864231) (lf 7969624018563054534664) (lf 7986864231) (lf 7986864231))) (node (node (lf 13624254603) (lf 3482023) (lf 882806686598234160) (lf 13624254603)) (node (lf 4362477613) (lf 864776895194464284) (lf 4362477613) (lf 4362477613)) (node (lf 123159329734800) (lf 747682759824424974) (lf 123159329734800) (lf 123159329734800)) (node (lf 130857723298000) (lf 9076680864566774104072) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 82209907429028706310520840) (lf 1008895937198424092) (lf 891820486949388356) (lf 82209907429028706310520840)) (node (lf 12416639157) (lf 139650862661696) (lf 12416639157) (lf 12416639157)) (node (lf 48934106603593) (lf 1130511269750145062) (lf 48934106603593) (lf 48934106603593)) (node (lf 135256306679992) (lf 9002902897670079692812) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 221203) (lf 954868679756505152) (lf 221203) (lf 221203)) (node (lf 12819292335) (lf 864790089333997620) (lf 12819292335) (lf 12819292335)) (node (lf 1826911) (lf 1130531062973005892) (lf 1826911) (lf 1826911)) (node (lf 3375377) (lf 7969822183543728963604) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2483134469) (lf 3408207) (lf 8707836070477622345764) (lf 2483134469)) (node (lf 8633859947400709554314) (lf 8265006115321614434320) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535388872717) (lf 1130504670667014152) (lf 44535388872717) (lf 44535388872717)) (node (lf 1908841) (lf 7969660047360073564168) (lf 1908841) (lf 1908841))) (node (node (lf 112709673787531) (lf 3416479) (lf 107760730013744) (lf 112709673787531)) (node (lf 31339638579221) (lf 8265096193911231774748) (lf 31339638579221) (lf 31339638579221)) (node (lf 51132995510293) (lf 1107970730014720014) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007157) (lf 9076770936559321677832) (lf 2007157) (lf 2007157))) (node (node (lf 1220629) (lf 14227767363) (lf 8560226107782356140102) (lf 1220629)) (node (lf 94905178124558540946620442) (lf 123159664394326) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 778333) (lf 91269868027942) (lf 778333) (lf 778333)) (node (lf 114852675792889672121417788) (lf 7969732108252646506510) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6510092305) (lf 138549404860488) (lf 6510092305) (lf 6510092305)) (node (lf 12953567416) (lf 8265006136212335362102) (lf 12953567416) (lf 12953567416)) (node (lf 8657838161) (lf 1130531063107223622) (lf 8657838161) (lf 8657838161)) (node (lf 3277089) (lf 8560027923010472411158) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1105927) (lf 3473751) (lf 1098969576328527910) (lf 1105927)) (node (lf 130303739076749) (lf 9371954874934276915216) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323533) (lf 1098963530357309448) (lf 130306155323533) (lf 130306155323533)) (node (lf 13429720636300764741676) (lf 8560027915313891016712) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 7527046286980775231620) (lf 10939924496) (lf 118755846455344) (lf 7527046286980775231620)) (node (lf 134702322458773) (lf 100067235512366) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834406084) (lf 738675561106538518) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104664330421) (lf 7674485122781442850828) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14295408773) (lf 864785697394393132) (lf 8707908152260916215888) (lf 14295408773)) (node (lf 9224227824150015983770) (lf 7822284272944942678060) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1827027) (lf 135250333057072) (lf 1827027) (lf 1827027)) (node (lf 1148555360443547838) (lf 828740405352136718) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 810742502000967812) (lf 1008923977362178134) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 97926681115941660810297348) (lf 7896125303430559924288) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925349) (lf 1071971070926241872) (lf 1925349) (lf 1925349)) (node (lf 3359023) (lf 7231871364596804927524) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355835527) (lf 3473761) (lf 8560181054193896308774) (lf 13355835527)) (node (lf 91277957943850287122169870) (lf 7527046286976412385308) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12322848423588385046542) (lf 891797947766325260) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 1957999) (lf 891787497708060680) (lf 1957999) (lf 1957999))) (node (node (lf 26939175854093) (lf 963849490866135056) (lf 8560181064089500958776) (lf 26939175854093)) (node (lf 101717107957927) (lf 138550545711156) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441748167) (lf 882795697320525860) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577650871) (lf 8707610877302113878028) (lf 16577650871) (lf 16577650871))) (node (node (lf 10134659209) (lf 864790095440904244) (lf 10134659209) (lf 10134659209)) (node (lf 12685058221) (lf 9371954890327439704108) (lf 12685058221) (lf 12685058221)) (node (lf 8389369941) (lf 1107986673805738040) (lf 8389369941) (lf 8389369941)) (node (lf 3350935) (lf 738671705970737172) (lf 3350935) (lf 3350935))) (node (node (lf 1035927981061849222) (lf 94567664025616) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1035945575395639430) (lf 1144026463994478664) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852564549) (lf 1099005862830047336) (lf 7852564549) (lf 7852564549)) (node (lf 3391803) (lf 1071946878650023972) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204363) (lf 3227975) (lf 8707755005684329529380) (lf 1204363)) (node (lf 7046832137) (lf 7084360451406527102992) (lf 7046832137) (lf 7046832137)) (node (lf 57730333745161) (lf 698134917183275016) (lf 57730333745161) (lf 57730333745161)) (node (lf 6912794663) (lf 630578723212591112) (lf 6912794663) (lf 6912794663))) (node (node (lf 1155085) (lf 3342709) (lf 1044936275599491120) (lf 1155085)) (node (lf 11215908654132681342992) (lf 9298023790048298139676) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14430150867) (lf 828747553117241358) (lf 14430150867) (lf 14430150867)) (node (lf 15973810384) (lf 8560181037701221892104) (lf 15973810384) (lf 15973810384))) (node (node (lf 114908697043081) (lf 11678277678) (lf 936856483223175236) (lf 114908697043081)) (node (lf 1515703) (lf 15033172040) (lf 1515703) (lf 1515703)) (node (lf 1549287205854937160) (lf 1130517866820010022) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 134155989614776) (lf 8707908114877520871436) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 1269899) (lf 963877535526600768) (lf 1269899) (lf 1269899)) (node (lf 1581121) (lf 8265006135112823734324) (lf 1581121) (lf 1581121)) (node (lf 778327) (lf 1071964473856475204) (lf 778327) (lf 778327)) (node (lf 3162391) (lf 7674728321559367811092) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4630814725) (lf 3244369) (lf 8707908128071660404772) (lf 4630814725)) (node (lf 59926672416805) (lf 963849490866438160) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344237589254090412032012) (lf 1130512367248523272) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1925227) (lf 7231799291609604079624) (lf 1925227) (lf 1925227))) (node (node (lf 95117487743109) (lf 3539325) (lf 1062958370958917680) (lf 95117487743109)) (node (lf 31339638464533) (lf 95669054717996) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726248130400632852) (lf 882790749048438804) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13724936101522781798484) (lf 9076842994153359736840) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10182836931262867980292) (lf 15033172003) (lf 8707836089169320017990) (lf 10182836931262867980292)) (node (lf 1548443) (lf 139653010145376) (lf 1548443) (lf 1548443)) (node (lf 778323) (lf 108862053597232) (lf 778323) (lf 778323)) (node (lf 1139548161054703804) (lf 9076536752677232869390) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 303139) (lf 1008918473160097859) (lf 303139) (lf 303139)) (node (lf 581699) (lf 1144014369366540342) (lf 581699) (lf 581699)) (node (lf 1013431976714764496) (lf 1130534361642156102) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3162407) (lf 828744798566744086) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1543626759) (lf 3227993) (lf 7305739406784581795878) (lf 1543626759)) (node (lf 1062952877763674252) (lf 98966515908636) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8117504253868195217548) (lf 85221279006728) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127639725) (lf 747672308155727880) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3154239495) (lf 878296495001272336) (lf 1108015258624950320) (lf 3154239495)) (node (lf 9002839869819446395028) (lf 116559910174766) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002017000365523092) (lf 1130512368188047382) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69826975260727) (lf 7231790286609372577804) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 7822230220957683957892) (lf 954870334929666092) (lf 9076843038133824847960) (lf 7822230220957683957892)) (node (lf 4362575901) (lf 918828887084433452) (lf 4362575901) (lf 4362575901)) (node (lf 1728715) (lf 882806692436803640) (lf 1728715) (lf 1728715)) (node (lf 70927023841345) (lf 8560172033800502018062) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 8412526040113556504708) (lf 1135030259721961539) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 954875284410613892) (lf 7896161332227578953792) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1925351) (lf 114357799878683) (lf 1925351) (lf 1925351)) (node (lf 3326257) (lf 8560036937906308562980) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1122313) (lf 3162467) (lf 936839990548758566) (lf 1122313)) (node (lf 855780147877691534) (lf 7084333436405832597532) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6510223437) (lf 1130522263121756172) (lf 6510223437) (lf 6510223437)) (node (lf 17114718443) (lf 1098953083654111240) (lf 17114718443) (lf 17114718443))) (node (node (lf 3288473615) (lf 1134986279256612880) (lf 936849886153408568) (lf 3288473615)) (node (lf 7010591510958326464662) (lf 112162400469046) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116164807) (lf 972867689868099620) (lf 135804116164807) (lf 135804116164807)) (node (lf 9372058511608756486326) (lf 936825693676109836) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 14564139159) (lf 1135006073083625524) (lf 14564139159) (lf 14564139159)) (node (lf 16980091053) (lf 8264961095818015064110) (lf 16980091053) (lf 16980091053)) (node (lf 8389369885) (lf 891820483057057819) (lf 8389369885) (lf 8389369885)) (node (lf 3547567) (lf 8560027921910960783380) (lf 3547567) (lf 3547567))) (node (node (lf 2617548809) (lf 105562780467216) (lf 2617548809) (lf 2617548809)) (node (lf 40136939708425) (lf 1135030259721961544) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241477) (lf 1099008061853302892) (lf 15638241477) (lf 15638241477)) (node (lf 3522875) (lf 7231952429390097743908) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 155659) (lf 3506497) (lf 828752499980042276) (lf 155659)) (node (lf 3825524745) (lf 123154966773776) (lf 3825524745) (lf 3825524745)) (node (lf 48933166964745) (lf 9298122895628379537484) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443547845) (lf 5239505895649074839560) (lf 16443547845) (lf 16443547845))) (node (node (lf 9731907717) (lf 3309929) (lf 8707908129171172032550) (lf 9731907717)) (node (lf 8781505959233624260750) (lf 9371729701549977747484) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750395977) (lf 1098955282677194764) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203773485231) (lf 8560117987306438590472) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3288473613) (lf 10469531676) (lf 1062950675720011832) (lf 3288473613)) (node (lf 9076653868811560468630) (lf 139650191573046) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8191327264458147414166) (lf 90170356400164) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577798329) (lf 7305793435686459179020) (lf 16577798329) (lf 16577798329))) (node (node (lf 101165137297544) (lf 1135007172595253302) (lf 101165137297544) (lf 101165137297544)) (node (lf 8523358271) (lf 7822338317239982850094) (lf 8523358271) (lf 8523358271)) (node (lf 14832804045) (lf 936856485035114564) (lf 14832804045) (lf 14832804045)) (node (lf 3178765) (lf 9002758786880050085908) (lf 3178765) (lf 3178765)))) (node (node (node (lf 7158066364012550996100) (lf 3375437) (lf 7969930278730879074340) (lf 7158066364012550996100)) (node (lf 3154485291) (lf 9371756716550672252944) (lf 3154485291) (lf 3154485291)) (node (lf 15772262603) (lf 1130485978969063432) (lf 15772262603) (lf 15772262603)) (node (lf 16577847527) (lf 7969633025762309292040) (lf 16577847527) (lf 16577847527))) (node (node (lf 42334217805837) (lf 3309943) (lf 891820483057057840) (lf 42334217805837)) (node (lf 16308936883) (lf 1008892084880998428) (lf 16308936883) (lf 16308936883)) (node (lf 8929188018558074372242) (lf 936833944174329870) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577896691) (lf 8560226073697495678984) (lf 16577896691) (lf 16577896691))) (node (node (lf 114358941237384) (lf 12886237248) (lf 8707908145663846449220) (lf 114358941237384)) (node (lf 499755) (lf 123158993305676) (lf 499755) (lf 499755)) (node (lf 14564384981) (lf 1130531060959739942) (lf 14564384981) (lf 14564384981)) (node (lf 2089211) (lf 6051207674188580175886) (lf 2089211) (lf 2089211))) (node (node (lf 990878240020267148) (lf 1135014321366990912) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8657575993) (lf 8265105214304626065460) (lf 8657575993) (lf 8657575993)) (node (lf 17114587351) (lf 107762542444612) (lf 17114587351) (lf 17114587351)) (node (lf 3391773) (lf 8560262109091584475156) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10000375941) (lf 3424597) (lf 828753594659766310) (lf 10000375941)) (node (lf 90673421184014633310388236) (lf 8265060158517142978576) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 114912724082885) (lf 1044920334828765192) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943819) (lf 6125057697579801018376) (lf 16040943819) (lf 16040943819))) (node (node (lf 95118293049477) (lf 3473791) (lf 1044949469739221040) (lf 95118293049477)) (node (lf 93091568025198314593337380) (lf 112161729380396) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704470319301) (lf 936830094608564244) (lf 134704470319301) (lf 134704470319301)) (node (lf 134706483601589) (lf 1062924287440945160) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10537312403) (lf 16912449603) (lf 9076861042636729712710) (lf 10537312403)) (node (lf 2056383) (lf 7084360466799689891884) (lf 2056383) (lf 2056383)) (node (lf 614427) (lf 138003205521456) (lf 614427) (lf 614427)) (node (lf 70927023792239) (lf 828740400520232974) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 1400995) (lf 963886881576763476) (lf 1400995) (lf 1400995)) (node (lf 1663171) (lf 9371954895824997842998) (lf 1663171) (lf 1663171)) (node (lf 123709823844560) (lf 1130538759688732742) (lf 123709823844560) (lf 123709823844560)) (node (lf 3326251) (lf 828744803398647830) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4765048839) (lf 3440987) (lf 7305793449980110340134) (lf 4765048839)) (node (lf 26941189316623) (lf 116558702215196) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436432455) (lf 738675560435449868) (lf 5436432455) (lf 5436432455)) (node (lf 16980484301) (lf 7969741112153366380552) (lf 16980484301) (lf 16980484301))) (node (node (lf 79174434898054) (lf 864780748316999696) (lf 7305793459875714990136) (lf 79174434898054)) (node (lf 31339772698647) (lf 100067638165556) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426915254295) (lf 1071941933532561430) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577880279) (lf 7674584201973245181964) (lf 16577880279) (lf 16577880279))) (node (node (lf 1252047979033059334) (lf 864786796906020910) (lf 9076897092324469669996) (lf 1252047979033059334)) (node (lf 4094009373) (lf 8265060173910305767468) (lf 4094009373) (lf 4094009373)) (node (lf 9224371956932425629850) (lf 1130517868027969592) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3162371) (lf 7969930266636251168782) (lf 3162371) (lf 3162371))) (node (node (lf 100617059360903) (lf 1144052856904466556) (lf 100617059360903) (lf 100617059360903)) (node (lf 5839069255) (lf 9298122889031309770816) (lf 5839069255) (lf 5839069255)) (node (lf 1990819) (lf 1062968269717995608) (lf 1990819) (lf 1990819)) (node (lf 3506485) (lf 828752495148138532) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 8560172045895129923620) (lf 1204357)) (node (lf 3288637449) (lf 774698305577123856) (lf 3288637449) (lf 3288637449)) (node (lf 44535120437257) (lf 9298122900026426048596) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892455) (lf 7231754255613330292744) (lf 1892455) (lf 1892455))) (node (node (lf 2885804043) (lf 3309933) (lf 9076861025044543668262) (lf 2885804043)) (node (lf 4362477615) (lf 9371756723147742019612) (lf 4362477615) (lf 4362477615)) (node (lf 15101206733) (lf 738668406630473742) (lf 15101206733) (lf 15101206733)) (node (lf 16040960209) (lf 7969876220142187741192) (lf 16040960209) (lf 16040960209))) (node (node (lf 5435957257) (lf 864780749122306076) (lf 7969885260326791331908) (lf 5435957257)) (node (lf 4362543159) (lf 117660629778496) (lf 4362543159) (lf 4362543159)) (node (lf 9076798001593970114710) (lf 1130504672680280102) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443449529) (lf 7969885229540465754124) (lf 16443449529) (lf 16443449529))) (node (node (lf 118759605059720) (lf 918839882200670272) (lf 118759605059720) (lf 118759605059720)) (node (lf 12953575607) (lf 9371954891426951331886) (lf 12953575607) (lf 12953575607)) (node (lf 14832738461) (lf 1130522266879852612) (lf 14832738461) (lf 14832738461)) (node (lf 3162383) (lf 81372450783252) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483101701) (lf 3490125) (lf 9076734923155465437220) (lf 2483101701)) (node (lf 15772000427) (lf 864770298124697616) (lf 15772000427) (lf 15772000427)) (node (lf 44535388921925) (lf 85221278351368) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577781927) (lf 6789068426640514777096) (lf 16577781927) (lf 16577781927))) (node (node (lf 81000834017453136398098436) (lf 3219847) (lf 1062957271447273520) (lf 81000834017453136398098436)) (node (lf 8929043885775664726162) (lf 9298077833243826683932) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327403610181) (lf 1062934733740933134) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577880243) (lf 8707836055084459556872) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013707411) (lf 1597512) (lf 1062957272789778500) (lf 12013707411)) (node (lf 417835) (lf 123159530176596) (lf 417835) (lf 417835)) (node (lf 15101272277) (lf 1098969578946330662) (lf 15101272277) (lf 15101272277)) (node (lf 70926889558125) (lf 7231862345302922264590) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 4362313745) (lf 112163272884296) (lf 4362313745) (lf 4362313745)) (node (lf 106115624304824) (lf 7527136373262611120182) (lf 106115624304824) (lf 106115624304824)) (node (lf 70925010280529) (lf 972886381565771846) (lf 70925010280529) (lf 70925010280529)) (node (lf 3522845) (lf 7305649325995941199894) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221666949) (lf 3359063) (lf 972868784883105830) (lf 13221666949)) (node (lf 95119232770189) (lf 9298113855443775946768) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510062301381) (lf 1071941932593037320) (lf 121510062301381) (lf 121510062301381)) (node (lf 68726792429645) (lf 7305649318299359805448) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 7526974222789667537028) (lf 3342721) (lf 1071975465952673840) (lf 7526974222789667537028)) (node (lf 103916265447589) (lf 138550008840236) (lf 103916265447589) (lf 103916265447589)) (node (lf 134705007206597) (lf 1062934734143586324) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443547861) (lf 639588116121894924) (lf 16443547861) (lf 16443547861))) (node (node (lf 12147990677) (lf 783720904101576748) (lf 8560262142076933308496) (lf 12147990677)) (node (lf 1400987) (lf 8264952087519248678956) (lf 1400987) (lf 1400987)) (node (lf 1810635) (lf 130852286480432) (lf 1810635) (lf 1810635)) (node (lf 115457101795695841518534718) (lf 972855590743572494) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 88255274414894044026257412) (lf 1144030862041055299) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926681115943860034904130) (lf 1008911876090298432) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 942187) (lf 1044949473161969744) (lf 942187) (lf 942187)) (node (lf 3457325) (lf 9076861016248450646038) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13355786375) (lf 3318163) (lf 882796795020214310) (lf 13355786375)) (node (lf 61026049777679) (lf 139648446742556) (lf 61026049777679) (lf 61026049777679)) (node (lf 5033746447) (lf 828747552983023628) (lf 5033746447) (lf 5033746447)) (node (lf 139104127590573) (lf 747672313524437000) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1187857) (lf 918841536031588368) (lf 882806690624864312) (lf 1187857)) (node (lf 93694038668630720082395158) (lf 116560312827956) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426780905495) (lf 90170355744804) (lf 65426780905495) (lf 65426780905495)) (node (lf 17114783927) (lf 7231871351402665394188) (lf 17114783927) (lf 17114783927))) (node (node (lf 14429642887) (lf 918841538044854318) (lf 14429642887) (lf 14429642887)) (node (lf 12953559213) (lf 8265096202707324796972) (lf 12953559213) (lf 12953559213)) (node (lf 8389402717) (lf 1062950677531951160) (lf 8389402717) (lf 8389402717)) (node (lf 3227907) (lf 9076861011850404134926) (lf 3227907) (lf 3227907))) (node (node (lf 819750800901554310) (lf 7084252365015470014480) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 117661100425350) (lf 9372081002112122585152) (lf 117661100425350) (lf 117661100425350)) (node (lf 7852630117) (lf 1130533264412213352) (lf 7852630117) (lf 7852630117)) (node (lf 3424567) (lf 972867685371478052) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204359) (lf 3342661) (lf 7674737337554715590692) (lf 1204359)) (node (lf 7046733833) (lf 9371720687753653223440) (lf 7046733833) (lf 7046733833)) (node (lf 57730333810761) (lf 9371954913417183887446) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449927751) (lf 8559919828922833928200) (lf 7449927751) (lf 7449927751))) (node (node (lf 11476787339) (lf 3178869) (lf 891813885987192880) (lf 11476787339)) (node (lf 3288702993) (lf 7527136358968959959068) (lf 3288702993) (lf 3288702993)) (node (lf 1728595) (lf 1130494775464869902) (lf 1728595) (lf 1728595)) (node (lf 15973843176) (lf 882780302345797640) (lf 15973843176) (lf 15973843176))) (node (node (lf 79724190736521) (lf 11544059948) (lf 7969930296323065118788) (lf 79724190736521)) (node (lf 12416639157) (lf 13690830920) (lf 12416639157) (lf 12416639157)) (node (lf 53332287348809) (lf 891803996086911014) (lf 53332287348809) (lf 53332287348809)) (node (lf 135256306548920) (lf 891789700623810572) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 221195) (lf 954870336271843392) (lf 221195) (lf 221195)) (node (lf 17114325175) (lf 7527136372163099492404) (lf 17114325175) (lf 17114325175)) (node (lf 6510338135) (lf 1062957271447273499) (lf 6510338135) (lf 6510338135)) (node (lf 3195157) (lf 8560117993903508357140) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630618117) (lf 3440975) (lf 8781623046772594769956) (lf 4630618117)) (node (lf 1417261) (lf 9298023783451228373008) (lf 1417261) (lf 1417261)) (node (lf 59928820162573) (lf 882790748243132424) (lf 59928820162573) (lf 59928820162573)) (node (lf 1621353597059760200) (lf 8559955857719852957704) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 95118293049483) (lf 3441021) (lf 936857579513495600) (lf 95118293049483)) (node (lf 29140480991253) (lf 9371900838335818137628) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327135043605) (lf 738675560972320788) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329415221) (lf 972852294893371400) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 29139004465171) (lf 14228676692) (lf 8707800060372300988486) (lf 29139004465171)) (node (lf 1564861) (lf 138552827412566) (lf 1564861) (lf 1564861)) (node (lf 761939) (lf 101165472088112) (lf 761939) (lf 761939)) (node (lf 114852565098911132447113276) (lf 8560027918612425900046) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 158333969596432) (lf 954875276826345539) (lf 158333969596432) (lf 158333969596432)) (node (lf 12953551032) (lf 9371810780636921724982) (lf 12953551032) (lf 12953551032)) (node (lf 106390194929471084095537232) (lf 1062958374113345606) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3326241) (lf 9076536757075279380502) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1543577607) (lf 3539287) (lf 1107976775717486630) (lf 1543577607)) (node (lf 846771849111306380) (lf 9372080975723843518480) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130306960629957) (lf 1130537656016338952) (lf 130306960629957) (lf 130306960629957)) (node (lf 16980484331) (lf 8707601867903835865096) (lf 16980484331) (lf 16980484331))) (node (node (lf 7527046286980976582788) (lf 9664225296) (lf 1062977062656868400) (lf 7527046286980976582788)) (node (lf 6936804533563976614036) (lf 105564793733166) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8117540287063797563540) (lf 85222217875478) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9298262528114529304756) (lf 7969633027961332547596) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14295670933) (lf 918828887084204067) (lf 9076861048134287851600) (lf 14295670933)) (node (lf 1548349) (lf 7896071249239915102252) (lf 1548349) (lf 1548349)) (node (lf 1827019) (lf 8590327835) (lf 1827019) (lf 1827019)) (node (lf 1148555359906676926) (lf 7305793436785970806798) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1026919682631049378) (lf 1135024766928781398) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 97926681115943859833552900) (lf 8265060184905422045248) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990885) (lf 1098992666072973339) (lf 1990885) (lf 1990885)) (node (lf 3408175) (lf 7305658340891777351716) (lf 3408175) (lf 3408175)))) (node (node (node (lf 11208417415) (lf 3490145) (lf 891803994274971686) (lf 11208417415)) (node (lf 131403384971431) (lf 7895981168451274506268) (lf 131403384971431) (lf 131403384971431)) (node (lf 12322920488879407054862) (lf 1130512367516958732) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 8523735147) (lf 936823494652854280) (lf 8523735147) (lf 8523735147))) (node (node (lf 1140973577) (lf 963877532305375248) (lf 891813889879621688) (lf 1140973577)) (node (lf 101717107859607) (lf 139650057355316) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610110881991) (lf 891802896575283236) (lf 122610110881991) (lf 122610110881991)) (node (lf 140204310421719) (lf 828739301008605196) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 12416376981) (lf 918833285130903604) (lf 12416376981) (lf 12416376981)) (node (lf 12685058205) (lf 8264952088618760306734) (lf 12685058205) (lf 12685058205)) (node (lf 6241820701) (lf 101163660148763) (lf 6241820701) (lf 6241820701)) (node (lf 3449251) (lf 7231862348601457147924) (lf 3449251) (lf 3449251))) (node (node (lf 8486322024707295297670) (lf 95667175669776) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120453701) (lf 1135023662652096584) (lf 44535120453701) (lf 44535120453701)) (node (lf 7852564517) (lf 1130538761970434152) (lf 7852564517) (lf 7852564517)) (node (lf 3440955) (lf 1098968476816900132) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1335435) (lf 3260743) (lf 8781541981979301953572) (lf 1335435)) (node (lf 7046897673) (lf 810727102596153360) (lf 7046897673) (lf 7046897673)) (node (lf 99135754527527676485877828) (lf 698136016694919176) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040927463) (lf 639585917098639368) (lf 16040927463) (lf 16040927463))) (node (node (lf 24740957888523) (lf 3162487) (lf 1062950674377408560) (lf 24740957888523)) (node (lf 1466419) (lf 9371810766343270563868) (lf 1466419) (lf 1466419)) (node (lf 16309199059) (lf 1130504671069667342) (lf 16309199059) (lf 16309199059)) (node (lf 15839592656) (lf 8707754990291166740488) (lf 15839592656) (lf 15839592656))) (node (node (lf 79724123619464) (lf 12080930868) (lf 8560262135479863541828) (lf 79724123619464)) (node (lf 12953526453) (lf 16912449608) (lf 12953526453) (lf 12953526453)) (node (lf 1549291054346977352) (lf 972868784883023899) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 1024123) (lf 9003056020057410568204) (lf 1024123) (lf 1024123))) (node (node (lf 1286173) (lf 1008911880586788928) (lf 1286173) (lf 1286173)) (node (lf 4362592313) (lf 918833285130944564) (lf 4362592313) (lf 4362592313)) (node (lf 8523604055) (lf 1098986069003108379) (lf 8523604055) (lf 8523604055)) (node (lf 3211543) (lf 7969876226739257507860) (lf 3211543) (lf 3211543)))) (node (node (node (lf 9463472261) (lf 3277139) (lf 9003056033251550101540) (lf 9463472261)) (node (lf 59926672416781) (lf 1008885487811231760) (lf 59926672416781) (lf 59926672416781)) (node (lf 100344827885064449117683724) (lf 936833943771676680) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449976939) (lf 7305586267904576503816) (lf 7449976939) (lf 7449976939))) (node (node (lf 112709673787525) (lf 3359103) (lf 1098987168514752560) (lf 112709673787525)) (node (lf 64325255864357) (lf 98967589650476) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974708232082422267924) (lf 1130511268542185492) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 13724904574675183108148) (lf 1044909888931430408) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10182981046450943836164) (lf 15033720928) (lf 972886379753832518) (lf 10182981046450943836164)) (node (lf 2056381) (lf 139654889193596) (lf 2056381) (lf 2056381)) (node (lf 778315) (lf 138001997414448) (lf 778315) (lf 778315)) (node (lf 1139548161054572732) (lf 747675606690611214) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 319523) (lf 1135019264605519939) (lf 319523) (lf 319523)) (node (lf 614467) (lf 8265060179407863906358) (lf 614467) (lf 614467)) (node (lf 1013431976714764496) (lf 1098987168514752539) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3260711) (lf 891795194289455126) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2617368583) (lf 3277145) (lf 7674674288259443916838) (lf 2617368583)) (node (lf 8707709974640019669132) (lf 100066027552796) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707800064226900869260) (lf 137997837139976) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 130307900154029) (lf 6789149491433807593480) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9961448974183116652550) (lf 783715955024183312) (lf 129750962896944) (lf 9961448974183116652550)) (node (lf 9002857884217955877012) (lf 117659421818926) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002018649834291348) (lf 936833944711200790) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 69826975031351) (lf 6125057699778824273932) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1237015) (lf 963877534184423468) (lf 1044953869396541528) (lf 1237015)) (node (lf 8389140541) (lf 963864884029227052) (lf 8389140541) (lf 8389140541)) (node (lf 2056403) (lf 1130511270958104632) (lf 2056403) (lf 2056403)) (node (lf 70927023611969) (lf 8707745986390446866446) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 1368103) (lf 1144037461594194016) (lf 1368103) (lf 1368103)) (node (lf 1026932878448541828) (lf 8265096213702441074752) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1990887) (lf 114359612211280) (lf 1990887) (lf 1990887)) (node (lf 3375413) (lf 8707610890496253411364) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4899020805) (lf 3195235) (lf 8560262118987189125158) (lf 4899020805)) (node (lf 1071961176664260774) (lf 783712101901647900) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5436448785) (lf 1044920335097200652) (lf 5436448785) (lf 5436448785)) (node (lf 16040943791) (lf 74775381016584) (lf 16040943791) (lf 16040943791))) (node (node (lf 5435957263) (lf 1135014318145765392) (lf 8560262128882793775160) (lf 5435957263)) (node (lf 9076653869361651925158) (lf 116560447045686) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804653068487) (lf 1044925283906158628) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577896681) (lf 972854491231944716) (lf 16577896681) (lf 16577896681))) (node (node (lf 12416360585) (lf 1144013272338382900) (lf 12416360585) (lf 12416360585)) (node (lf 16980091037) (lf 9371765740242601426990) (lf 16980091037) (lf 16980091037)) (node (lf 15101305045) (lf 891820488761327684) (lf 15101305045) (lf 15101305045)) (node (lf 3178761) (lf 9002749779680795328532) (lf 3178761) (lf 3178761))) (node (node (lf 7046750245) (lf 9664266256) (lf 7046750245) (lf 7046750245)) (node (lf 48933703852103) (lf 1144037459110920264) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638241445) (lf 1108015261108060268) (lf 15638241445) (lf 15638241445)) (node (lf 3350935) (lf 7305739405685070168100) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3522881) (lf 7305793448880598712356) (lf 77978150488493595035746308)) (node (lf 7046897703) (lf 138548129792016) (lf 7046897703) (lf 7046897703)) (node (lf 57729259986953) (lf 9298167931624653324364) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547813) (lf 6051162634893771505672) (lf 16443547813) (lf 16443547813))) (node (node (lf 79174032212100) (lf 3178861) (lf 8781695105466144456742) (lf 79174032212100)) (node (lf 3288719405) (lf 7084360458003596869660) (lf 3288719405) (lf 3288719405)) (node (lf 44535388905489) (lf 1098963530625744908) (lf 44535388905489) (lf 44535388905489)) (node (lf 140203773452463) (lf 828737106817253384) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5435957261) (lf 13087506460) (lf 1071957874974769208) (lf 5435957261)) (node (lf 1515577) (lf 12885491776) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061571222) (lf 91269867372582) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577667257) (lf 7674728317161321299980) (lf 16577667257) (lf 16577667257))) (node (node (lf 118757323341960) (lf 105564055601216) (lf 118757323341960) (lf 118757323341960)) (node (lf 4228309039) (lf 8265060175009817395246) (lf 4228309039) (lf 4228309039)) (node (lf 16980353237) (lf 1130517868833275972) (lf 16980353237) (lf 16980353237)) (node (lf 3195149) (lf 828743699055116308) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1089541) (lf 3391821) (lf 8560226089090658467876) (lf 1089541)) (node (lf 90068884478223274941366282) (lf 7084369458605781860368) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13758980235) (lf 738675560167014408) (lf 13758980235) (lf 13758980235)) (node (lf 16040911047) (lf 8707502788712033533960) (lf 16040911047) (lf 16040911047))) (node (node (lf 80999653353768227677749252) (lf 3342711) (lf 936856480001851440) (lf 80999653353768227677749252)) (node (lf 12282388627) (lf 1144000075715379228) (lf 12282388627) (lf 12282388627)) (node (lf 1744981) (lf 972862741193359374) (lf 1744981) (lf 1744981)) (node (lf 16443662547) (lf 8707800026287440527368) (lf 16443662547) (lf 16443662547))) (node (node (lf 114358941221000) (lf 12885450816) (lf 1044942874280263748) (lf 114358941221000)) (node (lf 499739) (lf 138552156323916) (lf 499739) (lf 499739)) (node (lf 15101272279) (lf 1062940781927301158) (lf 15101272279) (lf 15101272279)) (node (lf 2056435) (lf 6125057700878335901710) (lf 2056435) (lf 2056435))) (node (node (lf 990895282651873428) (lf 1144019869408149568) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8657575985) (lf 9298122882434240004148) (lf 8657575985) (lf 8657575985)) (node (lf 139653010940118) (lf 138001863671876) (lf 139653010940118) (lf 139653010940118)) (node (lf 3440925) (lf 9076861015148939018260) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11074117765) (lf 3473749) (lf 882796790993518630) (lf 11074117765)) (node (lf 90673421238059478307651596) (lf 9298077826646756917264) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130305886871749) (lf 1130531058946473992) (lf 130305886871749) (lf 130305886871749)) (node (lf 9224444023324234301610) (lf 738665108900970504) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112710479093893) (lf 3506559) (lf 114357799878704) (lf 112710479093893)) (node (lf 93091568025198314593337364) (lf 116559775957036) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 117112149942421) (lf 972862741596012564) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980549861) (lf 1071931486695702536) (lf 16980549861) (lf 16980549861))) (node (node (lf 12147925139) (lf 16913031292) (lf 1062958372301406278) (lf 12147925139)) (node (lf 1466539) (lf 7527082324569524437036) (lf 1466539) (lf 1466539)) (node (lf 104576584825608356753915930) (lf 127553751547952) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 115457138711704186634747998) (lf 882783596853985294) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 1466531) (lf 1008922875703066708) (lf 1466531) (lf 1466531)) (node (lf 1728707) (lf 918839882200711232) (lf 1728707) (lf 1728707)) (node (lf 942181) (lf 138001997889606) (lf 942181) (lf 942181)) (node (lf 3375405) (lf 8560181045397803286550) (lf 3375405) (lf 3375405)))) (node (node (node (lf 9597689991) (lf 3473755) (lf 7969876236634862157862) (lf 9597689991)) (node (lf 61026184060967) (lf 117658213859356) (lf 61026184060967) (lf 61026184060967)) (node (lf 7449747527) (lf 747682759690207244) (lf 7449747527) (lf 7449747527)) (node (lf 16980484269) (lf 8560036922513145774088) (lf 16980484269) (lf 16980484269))) (node (node (lf 95667176464522) (lf 864770297789153296) (lf 7674728341350577111096) (lf 95667176464522)) (node (lf 65424767508519) (lf 105565196386356) (lf 65424767508519) (lf 65424767508519)) (node (lf 47834326425623) (lf 1130534358420930582) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577880247) (lf 7969732107153134878732) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159251) (lf 878307492130979886) (lf 1108015259296120940) (lf 12282159251)) (node (lf 8389107757) (lf 9298077842039919706156) (lf 8389107757) (lf 8389107757)) (node (lf 1810525) (lf 1130522266074546232) (lf 1810525) (lf 1810525)) (node (lf 3187075) (lf 8560226076996030562318) (lf 3187075) (lf 3187075))) (node (node (lf 127005875364007) (lf 85771570872336) (lf 127005875364007) (lf 127005875364007)) (node (lf 98531217821732469624815622) (lf 9371909865326282195008) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8929278100447367282850) (lf 118757658722392) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522869) (lf 882795691481890852) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1335429) (lf 3227973) (lf 9002893903664964468772) (lf 1335429)) (node (lf 7046832165) (lf 7527046280379342618640) (lf 7046832165) (lf 7046832165)) (node (lf 57730333745221) (lf 9298167936022699835476) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047274567) (lf 7305541231908302716936) (lf 7047274567) (lf 7047274567))) (node (node (lf 9597722763) (lf 3342701) (lf 1071947979370119206) (lf 9597722763)) (node (lf 3288719377) (lf 7084369465202851627036) (lf 3288719377) (lf 3288719377)) (node (lf 14027432081) (lf 738675560569667598) (lf 14027432081) (lf 14027432081)) (node (lf 16040927441) (lf 8560172030501967134728) (lf 16040927441) (lf 16040927441))) (node (node (lf 44533509398537) (lf 954852741669879836) (lf 8560181070686570725444) (lf 44533509398537)) (node (lf 4362543157) (lf 123158187999296) (lf 4362543157) (lf 4362543157)) (node (lf 1777753) (lf 882796790993436699) (lf 1777753) (lf 1777753)) (node (lf 15638143161) (lf 8560181039900245147660) (lf 15638143161) (lf 15638143161))) (node (node (lf 118759605043336) (lf 918841539252813888) (lf 118759605043336) (lf 118759605043336)) (node (lf 12953575599) (lf 7527091336166825705524) (lf 12953575599) (lf 12953575599)) (node (lf 16980353181) (lf 1044942872669356059) (lf 16980353181) (lf 16980353181)) (node (lf 3244303) (lf 7231952420594004721684) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630585349) (lf 3539277) (lf 936838891037130788) (lf 4630585349)) (node (lf 11745452171) (lf 7527136352371890192400) (lf 11745452171) (lf 11745452171)) (node (lf 59928551710733) (lf 137997836484616) (lf 59928551710733) (lf 59928551710733)) (node (lf 15503777959) (lf 7231790284410349322248) (lf 15503777959) (lf 15503777959))) (node (node (lf 86321394720907) (lf 3375485) (lf 1071964470836232240) (lf 86321394720907)) (node (lf 1482805) (lf 9371864809538799108124) (lf 1482805) (lf 1482805)) (node (lf 48933972254741) (lf 1071941932995690510) (lf 48933972254741) (lf 48933972254741)) (node (lf 16309182643) (lf 8781623031379431981064) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161207443) (lf 13690830915) (lf 1071964472044535876) (lf 14161207443)) (node (lf 417819) (lf 138552693194836) (lf 417819) (lf 417819)) (node (lf 1777877) (lf 1107976778201088038) (lf 1777877) (lf 1777877)) (node (lf 114852675792889672658419772) (lf 7305649321597894688782) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6509797393) (lf 116561319460936) (lf 6509797393) (lf 6509797393)) (node (lf 106115624304824) (lf 7822284278442500816950) (lf 106115624304824) (lf 106115624304824)) (node (lf 6510288977) (lf 1130522267014070342) (lf 6510288977) (lf 6510288977)) (node (lf 3211553) (lf 7674584207470803320854) (lf 3211553) (lf 3211553)))) (node (node (node (lf 13221798021) (lf 3408215) (lf 1044926379994775590) (lf 13221798021)) (node (lf 130303739125901) (lf 9371900831738748370960) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306155323589) (lf 1130534357481406472) (lf 130306155323589) (lf 130306155323589)) (node (lf 68726792233005) (lf 7674584199774221926408) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7527046280383705464964) (lf 734172510832263184) (lf 1098997064119550000) (lf 7527046280383705464964)) (node (lf 101716973625493) (lf 139649520484396) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510330671253) (lf 1071941933398343700) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443547829) (lf 7231763265011608305676) (lf 16443547829) (lf 16443547829))) (node (node (lf 14295474325) (lf 878297596391964716) (lf 8707836094666878156880) (lf 14295474325)) (node (lf 2056363) (lf 8264961094718503436332) (lf 2056363) (lf 2056363)) (node (lf 2056413) (lf 138004682096688) (lf 2056413) (lf 2056413)) (node (lf 1148555360443678942) (lf 78073915899918) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 99517413499013) (lf 1008923975214694486) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926090784102505085681668) (lf 1144019866924679232) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 106994141370981130044981282) (lf 1130531063778312272) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3506477) (lf 747687701318516772) (lf 3506477) (lf 3506477)))) (node (node (node (lf 10134610055) (lf 3375457) (lf 7674737338654227218470) (lf 10134610055)) (node (lf 91276186993368266130636814) (lf 7084324429206577840156) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 7449665551) (lf 882790748511567884) (lf 7449665551) (lf 7449665551)) (node (lf 139104127393965) (lf 828737101985349640) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9346855575561) (lf 954842291477438480) (lf 7674737348549831868472) (lf 9346855575561)) (node (lf 93696104730989123407855654) (lf 117659824472116) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038939215151174) (lf 137999715532836) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577781975) (lf 7305658327697637818380) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429905047) (lf 954870335063883822) (lf 14429905047) (lf 14429905047)) (node (lf 12953559197) (lf 8265105209906579554348) (lf 12953559197) (lf 12953559197)) (node (lf 6510321693) (lf 1071957876786708536) (lf 6510321693) (lf 6510321693)) (node (lf 3260675) (lf 675621311187435540) (lf 3260675) (lf 3260675))) (node (node (lf 1035927981531652258) (lf 702640711539064848) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 126457193447558) (lf 954875276826345544) (lf 126457193447558) (lf 126457193447558)) (node (lf 7315693637) (lf 1071984265065775208) (lf 7315693637) (lf 7315693637)) (node (lf 3522871) (lf 1044925280483147812) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1335431) (lf 3162439) (lf 7969885242734605287460) (lf 1335431)) (node (lf 3825606665) (lf 7084333429808762830864) (lf 3825606665) (lf 3825606665)) (node (lf 48933703852041) (lf 9372081014206750490710) (lf 48933703852041) (lf 48933703852041)) (node (lf 7986798663) (lf 8707493781512778776584) (lf 7986798663) (lf 7986798663))) (node (node (lf 13624270987) (lf 3195253) (lf 936849882931986480) (lf 13624270987)) (node (lf 35737416605713) (lf 7822284264148849655836) (lf 35737416605713) (lf 35737416605713)) (node (lf 5839167571) (lf 85221681004558) (lf 5839167571) (lf 5839167571)) (node (lf 130857723298000) (lf 7674737322161552801800) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 114908697059469) (lf 11543273516) (lf 8560226106682844512324) (lf 114908697059469)) (node (lf 12953526455) (lf 14227767368) (lf 12953526455) (lf 12953526455)) (node (lf 53332287332425) (lf 1130512369261789222) (lf 53332287332425) (lf 53332287332425)) (node (lf 1108019664322756792) (lf 8560262104693537964044) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 1286299) (lf 963875884313002048) (lf 1286299) (lf 1286299)) (node (lf 17114325167) (lf 7822284277342989189172) (lf 17114325167) (lf 17114325167)) (node (lf 794719) (lf 1062957274601717828) (lf 794719) (lf 794719)) (node (lf 3277077) (lf 828743703887020052) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483200005) (lf 3457359) (lf 9076770951952484466724) (lf 2483200005)) (node (lf 59926403964965) (lf 9371810759746200797200) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928551661581) (lf 1130511267736879112) (lf 59928551661581) (lf 59928551661581)) (node (lf 1908967) (lf 8707529810309797806088) (lf 1908967) (lf 1908967))) (node (node (lf 112710479093899) (lf 3473789) (lf 972886377069330480) (lf 112710479093899)) (node (lf 64324987412517) (lf 8265105201110486532124) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974726248130400632900) (lf 747682760227078164) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 68727329300533) (lf 8707908112678497615880) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 46731190509587) (lf 14362001475) (lf 936857582734803014) (lf 46731190509587)) (node (lf 1548467) (lf 139652339056726) (lf 1548467) (lf 1548467)) (node (lf 761931) (lf 107762541953072) (lf 761931) (lf 761931)) (node (lf 139104664527037) (lf 8781388847497343172622) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 158336117080080) (lf 954875284275494988) (lf 158336117080080) (lf 158336117080080)) (node (lf 1597507) (lf 963870381587365942) (lf 1597507) (lf 1597507)) (node (lf 123710025179345) (lf 1130533262130511942) (lf 123710025179345) (lf 123710025179345)) (node (lf 3227941) (lf 747680004737122326) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2617319431) (lf 3178841) (lf 91268055433254) (lf 2617319431)) (node (lf 1062952877763674276) (lf 94568469331996) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130305886822541) (lf 1107970729612066824) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726093) (lf 9002749773083725561864) (lf 15906726093) (lf 15906726093))) (node (node (lf 1171471) (lf 13087408144) (lf 1071984262045827120) (lf 1171471)) (node (lf 9002857885867424759972) (lf 11677532206) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002018649834406036) (lf 1130511268676403222) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2023543) (lf 8559928838321111941132) (lf 2023543) (lf 2023543))) (node (node (lf 99516339626117) (lf 918828892922937388) (lf 8707908156658962727000) (lf 99516339626117)) (node (lf 4362575925) (lf 8265006130714777223212) (lf 4362575925) (lf 4362575925)) (node (lf 2056415) (lf 10402922544) (lf 2056415) (lf 2056415)) (node (lf 9408965512754617893054) (lf 7674728318260832927758) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1026915284114751620) (lf 1144031966183538774) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125908377247941) (lf 9298077853035035983936) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876163) (lf 1098992668690514000) (lf 1876163) (lf 1876163)) (node (lf 3457327) (lf 7674593222366639472676) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13355901063) (lf 3514795) (lf 7969930279830390702118) (lf 13355901063)) (node (lf 131404458746023) (lf 8264916049926136627228) (lf 131404458746023) (lf 131404458746023)) (node (lf 1712209) (lf 936833944040112140) (lf 1712209) (lf 1712209)) (node (lf 8523735143) (lf 972852292208689160) (lf 8523735143) (lf 8523735143))) (node (node (lf 26939175854089) (lf 1008895936393117712) (lf 7969930289725995352120) (lf 26939175854089)) (node (lf 135802102669479) (lf 105565330604086) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415303) (lf 1130512369127571492) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204310323415) (lf 882782497342357516) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 12416376969) (lf 1008905283517022260) (lf 12416376969) (lf 12416376969)) (node (lf 16980091061) (lf 7084369475098456277038) (lf 16980091061) (lf 16980091061)) (node (lf 8389369933) (lf 101165472677944) (lf 8389369933) (lf 8389369933)) (node (lf 3482023) (lf 7305649324896429572116) (lf 3482023) (lf 3482023))) (node (node (lf 3288653861) (lf 98965710602256) (lf 3288653861) (lf 3288653861)) (node (lf 48933166964805) (lf 1008923970718318664) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906709733) (lf 138004279591016) (lf 15906709733) (lf 15906709733)) (node (lf 3473723) (lf 1107975676205858852) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1597579) (lf 3293511) (lf 9002902910864219226148) (lf 1597579)) (node (lf 10920940896786848202788) (lf 7822230214356251344912) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 99135164195684672269221896) (lf 1130481580922486792) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577798375) (lf 7231763262812585050120) (lf 16577798375) (lf 16577798375))) (node (node (lf 24740957921293) (lf 3211639) (lf 1098979471933243440) (lf 24740957921293)) (node (lf 3691421747) (lf 918820090991411228) (lf 3691421747) (lf 3691421747)) (node (lf 14295916691) (lf 882790748645785614) (lf 14295916691) (lf 14295916691)) (node (lf 1990771) (lf 9076689871766028861448) (lf 1990771) (lf 1990771))) (node (node (lf 936828446616682632) (lf 12080144436) (lf 8707836088069808390212) (lf 936828446616682632)) (node (lf 12953526453) (lf 17046683720) (lf 12953526453) (lf 12953526453)) (node (lf 1549291054346960968) (lf 972868789379727398) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 1040507) (lf 1044912087954685964) (lf 1040507) (lf 1040507))) (node (node (lf 1946329101) (lf 1008913531800387648) (lf 1946329101) (lf 1946329101)) (node (lf 8657575999) (lf 954862082686779444) (lf 8657575999) (lf 8657575999)) (node (lf 1040479) (lf 1098986071620747332) (lf 1040479) (lf 1040479)) (node (lf 3277079) (lf 8560172037099036901396) (lf 3277079) (lf 3277079)))) (node (node (node (lf 10000343173) (lf 3342675) (lf 1044925282094219300) (lf 10000343173)) (node (lf 59926403915789) (lf 1134986279256653840) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114947084) (lf 1130517864806744072) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040960235) (lf 7969669054559328321544) (lf 16040960235) (lf 16040960235))) (node (node (lf 95118293082253) (lf 3383707) (lf 1107994367903711280) (lf 95118293082253)) (node (lf 64325255864341) (lf 100067101294636) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726246480931749908) (lf 891797948303196180) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16980549875) (lf 8781713103371979554824) (lf 16980549875) (lf 16980549875))) (node (node (lf 10182981059645553156114) (lf 15033172035) (lf 8707908146763358076998) (lf 10182981059645553156114)) (node (lf 1564851) (lf 7084333445201925619756) (lf 1564851) (lf 1564851)) (node (lf 778267) (lf 114359611818032) (lf 778267) (lf 778267)) (node (lf 1139548160517701820) (lf 6789149494732342476814) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 352291) (lf 1144026466477916236) (lf 352291) (lf 352291)) (node (lf 680003) (lf 8265096208204882935862) (lf 680003) (lf 680003)) (node (lf 123709958095064) (lf 1098987171132375110) (lf 123709958095064) (lf 123709958095064)) (node (lf 3326247) (lf 972859988790083606) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4764852231) (lf 3342681) (lf 7969822193439333613606) (lf 4764852231)) (node (lf 1062952877763625100) (lf 105563585773596) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8707854109071898132620) (lf 698136016963354636) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16980484325) (lf 7231871349203642138632) (lf 16980484325) (lf 16980484325))) (node (node (lf 96216999387275) (lf 810737552788455440) (lf 130850474541104) (lf 96216999387275)) (node (lf 9002857885867424645268) (lf 123156980039726) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1761367) (lf 1044920335768289302) (lf 1761367) (lf 1761367)) (node (lf 13798732086116386390102) (lf 738667307924226060) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 1252030384766599174) (lf 1008900885470511148) (lf 9076861052532334362712) (lf 1252030384766599174)) (node (lf 4094074925) (lf 1008900880974020652) (lf 4094074925) (lf 4094074925)) (node (lf 1728667) (lf 891813891691561016) (lf 1728667) (lf 1728667)) (node (lf 70926889394241) (lf 7674737325460087685134) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 3691372583) (lf 1144037459110920259) (lf 3691372583) (lf 3691372583)) (node (lf 1026937276495052932) (lf 9298113881832055013440) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892547) (lf 138002668978256) (lf 1892547) (lf 1892547)) (node (lf 3391797) (lf 8781397866791225835556) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4899086345) (lf 3228003) (lf 8707836071577133973542) (lf 4899086345)) (node (lf 1071952929991475342) (lf 7527055294175667142684) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 6510223433) (lf 1130531059214909452) (lf 6510223433) (lf 6510223433)) (node (lf 17114718439) (lf 7231952413996934955016) (lf 17114718439) (lf 17114718439))) (node (node (lf 1140957193) (lf 1144003925214478352) (lf 8781623057767711047736) (lf 1140957193)) (node (lf 9076653869361651925142) (lf 117659958689846) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804653068439) (lf 1062939682415673380) (lf 135804653068439) (lf 135804653068439)) (node (lf 16577896665) (lf 1044912086343614476) (lf 16577896665) (lf 16577896665))) (node (node (lf 14563844233) (lf 864791194952532022) (lf 14563844233) (lf 14563844233)) (node (lf 9298023808193998979228) (lf 8265006131814288850990) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15101305037) (lf 891820486613844036) (lf 15101305037) (lf 15101305037)) (node (lf 3211529) (lf 747678905225494548) (lf 3211529) (lf 3211529))) (node (node (lf 3825606695) (lf 112159850332176) (lf 3825606695) (lf 3825606695)) (node (lf 57729796874311) (lf 8265096220299510841420) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443613413) (lf 1130538762238869612) (lf 16443613413) (lf 16443613413)) (node (lf 3375425) (lf 7674674287159932289060) (lf 3375425) (lf 3375425)))))))
set_option maxRecDepth 524288 in
private def p32480 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49cc0bc8173204a49ec7eb9279174640b293cc06509c249e49254ba39ef240947ff86fd205e170c81582db0b620afc5d1527b82f240941dd81c30c4607cc0f882f902ce05bc816861709c249e41f3805f1e6228ec4d8808501be009293cc8171156215c933902ea4ef1ff442f5273a4e63f5c7ff927583fe3faa939c623038607cc7d79015103646fc7d7881b204a138c7ff8feb07420ecc5e551bf8de614225d0c3c10bf60f741ef8149004a08bc05980df237d206e7ff87030e1214ac0bf902d20560b6c7bc84ed057e2e823c7c035025612bc0cf813c82c3017c1dd84e307ce058440d800511421e3c06e527187820f7a934c58903491e6e455879aa3bf49a48ef44578782012422b5261903e4984370480d901a12bc45688590a3d49be31e865289f318841e184f8a4db177c2f0802488af115c1ee526b89f61592266c3c30c3e1332934c10b1fd5499e2d8851ca4cb1b8c2f3525980b2492a8efd02724ca49647ff91df1fae08047f552578e8a1b7a8efc70f204a40b40e1862303e6477c1708faf24ae472480a52578c2e495a932c70524b5498e3fe88a6a4c321b4452525f838607ca92ec8ab1139496e7ff9259842e3faa92bc0590776138c1f38817103a22ac448877d0f3e02040008162a4ab0bdc0f9524f8782493a929c23106a5482e905880ca4a300bc8ff524f809a0f7a926c62323bd492e1dd861709c20f9a924c0090032181426483de903346b440c52478aaa11628ffc3b90be612b41e9450b878647fa284c5090aa6142a922c07922f5490e24d8506a48312bc1e9523f8c0a132490047bb87821eea0b0c3bb07ce058491b881ca47b185c27683e6860718ac03683f086030c0419f8302a477016c0b052398ea61a2227cc4f907e10fae1e183eaa46f22443cf42df80e60fba16dc2df066e0b6a91ac57d0b4216f2428c07910a148ce0a7858909ad227e27b83ea90fb173c36f887d115a227a918c54f0a920e543a951db8dda476a917c1c1008e074a916c71d0aee028c221864f048e48ae45b87cd91261f323e8c8090fa148a61128272a2f318240ed4f4b898e159277dc39305f53b4e139871f22f13b367668efb1da604147a545c58ba2174c34486968b8717142a485c28ff70ccc40487faa44f0bc4912c8c30fdb22a43f65223878218141f0858909a245aa0d4c19703513bee07d80f11df5488604780cca43f066c0cb80cca43b12743584897915a225a90dc08f01c93b3607e810702223b3290cc1c50456009290bc38f0755485600b85e6a4270eec03283e69133224444c521185420d4a907c1c30c52179a906c62900d607c2905c8ad0efd482640b88ab0ef9481e20c83ff1875481625b9203916a21164548844a4030f048ffc04307bd47f62f387270d5615928fdc383075147e61ae872e87a30ee41e851f79156205a8fac5510ac6116a397c71d0e5d043607f810d02163bea353c7270d4d47ce1dc85eb08160f42353c6a70ac91b4e369873c81ab108c2b5843a81a3034400580d4a3e31c942d286f90ea5110e1b3864f0e6510f621e8537088547be2b485170b6947b639185870d921d0239fc58b0e7d47ae391873d0e7e1a942ff85e6876b0704020860705a207621d9c3b5066a0eca3b5c04d07b51da6003876b0ed147a63228428a3cf1c9437187530aa61ac28f2c8bd10dd478e1cb8756a3c317ec1ec51df83860bd40f951dd86361c628edc3950ea1133627b83f0898b13142668564a3b3188c0f951d78b0a117a8eac3c30c420fc242ec2a105f91dc63b8885d0a351d5e392875687db0f0c1f651d3878207040278024a3a3126c2b24cb1845209523cac8ad0f2932be6588caf0ac9473e304804f07b9204e436881287db13e41f647b98c4247223b9c7730f711e663b987988133066c04c51cd912221728e5c3c307d947261e183eea38f189c8e2c62f04f945ee1e191c4906f45ec41b51c58c5e0fba8e1c62d03e507d60e181f4a2db160c8b651c186f2069a418c831117e21ba8dfc427013146f60a48153004946ee1148280834f16240d343f387860fca8dcc3c30c5e0fca8d5c197235546de0e1862f03e946d61b783b0a367203c3c4c8a10f1146a60cb91a8a36322fc418488990221e5e44887968fcf2284444477b8ef61f9a8d7c7230e7d46b6456880c90a318bc0f9484d917e21323bbc777106d1f2645987c88eeb1dd4428519f832e467a8d5c58d23530dbc0d451a78b1611828d2c80d115a21628b7c58d22dd468e3f088a90f4d467e2c7919e8ea31c943a851a1833603928cfc37d035146763f088a91169466e114827ca2e70c748b95199868e0a128cbc1c5038e0d4a8cac22904b545f638e917ca327019c043800b01c91e9645987a4a32346141d4518f90021f7e45987dea31b0f141e385648227065c0d28187013601ec089518b8786189c03b83eea3130a848c3c22906e60d4a8c2c8b11001460e5308ae923030dd40a6916aa2ff06b44fe517d8af61cc23ddc60507bd03a645587ba81cf039c00980e890f723241d488078ef6201a3ecc77b0fb11d9e3b3887b0b9d45e68bc874aa2f7224c4625179918a1f5e44987d68fa722fc3e951778936135a458c8b3116122f645f88bca2eb026c12d517386d60eaa8b8c37304ad45be0cb80c922db0de40d447798ef21eaa0d3c197029e069a8b5c197034d45a6323834d0ac9) (ReplayFast.packedGroup 6 0xeec1f3474d8e3e1d323a4c71f0e911d1e38f87468e631c7439847338e3a1cca3a5c71f0e952026207886c8fdf20243f747ad90121eb23fbc8770fed212643b8874905b21dc42447fd90ee20b23b7c7fd0edd1f6e3fe87da8f6b1ff43da47838ffa1e0a415c8931055208e4498822904322a441047e191521f823e0c8a90f811fd645987f48f8722cc3e148279166209a41ec8bf10791fa645f87e88fe722443f947b391221eca113c8a1044d20ee450883a8f6322843d84787915a1e1a3b2c8ab0ec9173e44185ce90cb22042e7486390fe173a2a3c86b0a8d21864328546907f219c2a3483d90c2151a3fbc8690a8d1fd64318546893320fc24c47f3907a1262199c7f506651f163fb83328f871fcc19942278f86089a3b7c7c5044d001e3b780068edb1db400347658eca001a816c19724d140ae31383eaa04f148491a430387860c0a812c40524b10b7e1e182dea02b07048bc50098e4e48727ffc3c523d11cfe391873e8ed70f043b543ed80ee0fb27f5c3c123c13f5e0cb916c8263066409846b18e4e1ac2119c1c504651d3e392874e8ea71c943a947558e4a1d520f8c1c303e107be0e181ee88530f1421441a3832e068a0d2c197034906ae0cb81aa83b707040ed41d9838207620eac1c103a9075e0e081d683db070c0f643db87820f6a1f0c3c107c1191e39486468e7b1c8c39e473b8e461cea39cc7230e710ab60e382ac894b0f1c25241d38382074a3a0c7230e813ebe1b4917c87bb0f041ee43d987820f6217cc07505f10fc631583f09e6301d492647bf872a47c22e3c079236d0fbe1e091ce84bf11441ee41f3868e0d0417e416584be40542e383ef0f7e01947eb81651fd608647ff82f500d2070c0f986290c661a6a67cc49b0a05097e8048fd70f7e2144798425984b20ce412f48a5826606223dfcfaf0f7e409c1f7806b00c645ec80a47bfa04e0fbc3df85c6910b47fc8d2851e90db00e467c481f80da1fe631391c88f7f01b48bd44578c02115a3d5c39323111e7e3d5833310ee1fe2370c06b03864834314827504ee40aa36fc7fd0f7d171e80485c68c6b152c28145c787de3f5c0358165202a1e7c81284030c1e3cc45d0902d09c2492c40f886d110a229431a83ef00d62e8481685c70dc20b8436f479f8f3e05fc1f7502b83e60bcc1a95029833e02a23cfc79f204f3f5c804cfeb040605927bcc6a109da1e8617587a08f3f3cc47bc8165202a183c1f7806b174240b4804902508061384925881f103a21b44488885114a1e7c36f82e105ea0f7c7d746df87de01ac5d0902d038605940f98629205240bc3a286350b8e1b7a804c3ef03063cc27a5c5a523c51e860b186e124c61e8217cc1c305f2470a798cfff02ca08647f542f783860bdc31681ee9743070c5d0489f8c56227a772c871108722cc4214cf9877217ac92046a7877633e2097c6a70aca04bc2524e4f80f246e2267c4cf1e950f4e1dc83d287df0fbc7f548518386214267cc4e307cd0fbe1f78e4e90a30bd44284ba18c5a49521f7c21b02cb05947f543df8256058a0b2c3df204e059431083c304020fbc72749cf89fa49aa453c7bf0b9e1ff444144f980ee13e21f8c3c300ee14041f843dfa04e059431083c307be3f5a451c58509ad206e31087bd87860fbe03683ee87bf01e41f74165a04e405440d805302ca393c034806b00ce3ebc7eb8f31037a186c1ef8fff0e1e1c143859025205a40ac27182eb0d421b8445188910f7a078c1328fea87bf206c0b28e4f00d649d47eb41659036002400c901502ca409c20283fb204a40242fd852f07bd206e80a8165204e206c3878705204a40bc816840509c2393c0bb831b1f5e14242e185b11782273c17591d91fad206e80a881b204e3ffc7f58ba10c46229a5d0cfeb02ca40941fb9009204e10147278fff19f22274453c1ff1fad22761e085fb00860f7c1ee81c303e207cc0438ba1113a1c5436085e70cfa195c34c489d85f2062240dcfff202a496c7278feb204e07fc7eb8623204e1c0c816870920561a840e181f302fe0b847bc82bf1036227480485fb0a5e480244ec5f3096a1af240dd0270e1240ac0b28703205a1a8430b8895115622741f286e08f1b22ac3c64817847a17bc21b926e8fe317ec265924e89bb22fc3f8833282cb409c26e8053102e01e403b8fd71f5e206c38787050e164094816902b05d6186427286a10dc2229c3fe87a102c9206e03680791fae393c1028ffe902f13740299027202a206c40b806900d63ebc7eb861b0e1e1c143859025205a40ac271924b0d420bac930485f87220ec240bd02709ba206c80a8e4f0e1e1c14812902f205a496427088171156215c933481ba02a217c0358fd70c363ffc0348faf05ca0eec029881b204a138c1f3881d11221e7c0b2485f9ffe393c7728e4f202a49cc029807500e23ebc79880f5202a40942718e4f205e217c000923b0b621e8493b851c90bf138c04087830ffa217c93352739ffe49cc7ff83bb00a63ebc3818709205a40ac30b84ed05d248f43509260a4e701d4772c2051fad137626e80ed1fd603ec0828f3124363b9226ed0270f7213728efc1c310a12e8e379830089bb477c7279027202a2e8c38787050e164094816902b09c21a8426e81771f5d137630b83bb00c648f440f886d114a1b8417082eb1fae070c8ec44d989b2152c26e4ba3a02a)) (q (ReplayFast.packedGroup 6 0x3dec003816508ca11a47bb8ffd0e120b6c80f82bf15d111960c184648b930dbc8b544b39ef612cc797889d1e4a3ccc271800702ca16bc2e18bf689673dec003816508d205942e184b28a3b13b481b44eb9f6213847da44b39512405a232c16508d245e209dc81d239a1472003c89d02ca001c440817f03063dec8db921d0f1e016c232813b00d6188c92f870905c211a48038f77203e04ac01c82bf096a057c0a087950f3904ee440818302fe3dec8db8709236e1c0c3c7921d00b604ea232cffd07ea3fea09dd22d07ea3dd48088fd3201e04ac30b8f78800f001c01e8165027611948f18f2f0bf60ff4450927088cb01b48ea91b9239e3cd47938183040e3caa181c06b010d04ee00383c1007a05947bd813b02fe05f443a91e10bf649c41ee81490606020c059916903860092181c16501fa483209dc007007a04ec181839d8bf614bc9384303827648fc0b28f7b03060b6c8f48f3707fe3ddc80f82bf08fe14c4578413b9ef6001c22b803d113a05940c48875115217ec93883dd0b0a11fc234901720361c2c382901f0e72408c2e18f3b0e5a304a045c89120063f441018fe4800f22740b28007060605fc0c188ad11123dec2e48c91191a3b2c7968f251e463cac797808b1e6a1c2479c82db057e12d42978b9e815316340d2408b80c6067c0958433006a20648e184e709d6203c40887890f621e5c05480ad027a04ec232808b06be12cc15985470ff60e740da45c982ca3dec2e484691dc517260b2889d000e0c0c0bf8889115a3dec51d83b9176e016c0448035086611a47bb9241025602a43c287890eca203c2e483d0947711a48034889915a22248ec8645243922267bd8469200e3b8c920803508660224054878b0f6611fc0db478f9f5a0fd47d54303800e22740b288810f1e3b2c7968f251e660c0c797806309c6206479a8165110228ea40cc0350c1e470c40c83e68f1f0594456878f0c8a001c44085c3024648d23c7cf7b02ca001c44088ad0f1e00fc234900720323b8c8b691a5006a470c407883b09151e3e0b2889d000e3dec5db878f08d2405a3c7c469200e40647718f77006a470c444878e9e77138c2729020976f11a47d64a898b5e2c6a440c87f00da47548f9900b081640c2003c043000e22047658bb702fe060c91f8f231e563ce416d819f057e2a2481681a50b1a0f6a5dbc89d1102001c0b28f33176e3cd451dcf33113a3c943228f2f09c60594456812314752ede79283031e5e018c271860f07ce20748e685af0a390c0e792806d060646e479d8f2705d613945db831b06012206003804302ca3dec80e817f030648fc23482db1dc63ff47bb901f234a220415f81a50b1a2e7280ecf7b000e059480e817d247a22cc2348a6124833b8c0cf8f76a47b0594003804308d23b8c8b6923d234a06942c68bf0a47b3b8c8b68f77033e2a9280ec165115a3dec003812302ca11a480e8ffca46b28f4234916d8b5e405a268c4d10f753dee03691ca914314bc799464580da4752003c043000e17ec938852f1ef601ac03680170086001c2fd927107ba16141e0816511421874345845f0ab619142f386c109ae05f48b648a1914205927bdc0431ef545b68f0916d245948360b2847f0b8628128f0cffd07fa4002454cfb107fa3eb2003c89d02ca22a4036806b000e478a7bdc123010d3cde234901899ef109c04c405f99ea33dc2b2400790ea060c8f4817f241a0eec1ff805f1f663ba47ed8f7b05ca04ac0448031037a057c91b800691530594454804302ca3cdc8e58f2e9e6f22b48e588751dc647840bf8183011246947bb91e90062067c1d080a91e6e06d2906d01923d222fe1038fd4913b48d4034920d23aa227401f803d117e059291ac069241a475444e804302ca05e443f522d9faa3ff40ff8fe8a43b3cbc1fa8f2ca2f345e47fe520da43a059444e8043007a483401f88bf82f2021445f520d80d2483290ec069239548368e591b7a36e40642059006a3e71054204900c913b01a48e5889d02ca05dc79584691ff947c631383f2a3d3400c1ff8ffca3c73cd41ff8f2ea3c33fa41ff8feea3b33cd42058f2ca39f3ccc20a8f34a38710cc8f946a58e361a9438c51b787fe0fd480651a5885610cc21a90072036462630083dca2fb0e4c17e489d80d205948e58179113a170c8e5917d08d23ca479985af17ee07fc2708f2705f23cea8bec3071fd2405c1d085af07662f328bccfe904324062440c30705b63ddc7718881203d2276043830702ca21d443f83c10bf60f7409180b322d2070c3118025033222728b4d16922db0ff47f681ff1fb145a67f481ff1fa940be0578024a03b0c1c7f483a1076628b279bc7b30f1522fe4568f3708d23ccc79188bf1d953cde80b8ee31eee22fe2d7819f147a27bc459c5830349228645588a0915b03f40838eca915711a42338f3691530ffc2348f3491433cbc235901c90eb21d480b83ff2061224e2a984d6912322447f781ff1fb5224610382191f9d220e31481f09103067c15f8a8890ff21fc80b83f5201521fe20483fd200d21de3cb800690eb10541fe9018825f4634097486d80ce4722435c367245921a6394916884bf0f0412f4867877648f2221c71d08851b4e39186d281ab11ec06a47358e3a1cd20e6c1bb039906860c881a0879b0ee41e643cf87720f3a1eac3b907a9078e0de81e287cf) (ReplayFast.packedGroup 6 0xf2c21c8829108a12dc24a85651b42366c3a28da4a3671fdc46351a5908a12da8bcc5a10a4e16fa8b6c6c90e7945a61c783b0a2cf1b743a45165853e13728aac5a122a9458e1af8571014a458609c81a0a2bf14b42be85bea2ab14842df51458c4607ba895c7d91071440e41587a8a1b718ac3de508d8ffa22e2820c60703a940de2148564a043193c22180a5116e20ac21f501f817e06a280ec4d709a640460269188a01f067c7ce4ffb8096074a18cc31907653f4e2fe81d49f9b07540e985d1001207c21e9c0772395093e1c6824e807312bc28f91cd007220441e94fb58bfa3ec602081d69f57210425f4f6d825a0ab20fac07103e93cae24b84b69d8709cc3eb87c4973f01cc3fc478f896a1e3a090c60904bd029e0908b9f0a3a029c846451d80e21472053c0a71e563b0a790c4dd0f8e091a6ffc04703ad13d630484f48243436c090908d014e08047614a8980963de2354c6a905590bce304804f11e50b3602483da84ef182402783e08243029c7618f6d21b62e7c3148fb122c21a3c8aa91671f6a440c54481f10d0604841069040824337fc6fe8b9f0c52497c17981f104ee09d41a99155014e3b0c7b690db01ee17f46488fab059a011c895845d03aa3c84090836d06f610cc5248a470eb628ba544c07915113ed605382171d853ec6053821b1d8513d6027927089e713d427985649f5b17ec12f4fab809e3242268c04d09a1097e024825e9f4f10fc41fc82b107d058e0b184df07e53de62fe82cf03b13cee03c87b89e7301dc3dc4f378c420b7a797c4250c8d3cb615082fe973f029c7618b9f1e5e458479c8f371e42011c7964f39a1b6029c7618217041a440c820804f22561c3c208915e9e6f3cbc8b080270012029c76190db0402085c1068101211a440c82086231e62012c92f8fcd1f4e0b8402a812b01021df43cd816309be47548a284e30e1e457a797c0a71e5e3b0a79ac62f03e13cbe10d90da973f029c7618b9f1e5b410410690da973f029c7618b9f211a3cae10090da973f458c0538ec31bfe37f486d821b22c2324403c8071228a11bc7b64819a4120202053c0a71032060c8814819a1b620640ff908c9033436c5cf88189e4f12ec792c84510c12ede30381d8973f436c6ff8dfd16ba082c82046a785420e4c17f413d8a92141a053c13d00da029c82080410d4e07643c2c5d123911a9e86d813d0d4e1e148b0478d86e646523c2c2190406440c846831323bd1a9e40d813c8c1f030c22e416182d204c209ec161228a04f408a811b173e3db20b0c78d014e41040208f2102c207641b9878482c3457c8a2816122c2100c30780a720821824303912b22ca1c5c01a91ff101647dc35381771f991e163c6919504b605848b080a72082010486d8f2506820d1c03581ed03e20c4c17f85df02ce48620b0d145014e410409e915f02c20fdc1fe912b22aa123c1f741619bfa37fc053904116ba423402085fd03b204f486d81611eda04543c28f210f1a0dcc8a280a72082457c16781771f4e068c7e68509033e138c5514161a28a37f46ff80a720822d74846861b027a03b48af90db04ca05840ff8fcd02ee440a5aec04100d6324251dc5fd03ad1e3605390410082074c0eb85fd0c0e0c8438b478583fe440a053c13d014e04648aa81150392096486d8f21047228ec3c2878c9477019c3fc87b90d2d029e86d80a70f1b28ec7e640a79eda029c8aa8469228a01b42358bb68f0b05748af91450a12138c1fe8b5c814f3db409e80ed21b6046c79080331f4e05f410591028067022411c803300b6067c05387850f161e343d980dd051a06d2765c5530b7904f6765813c87a712bc1e94ecb80d2436c6ff8dfd147641040208177220608640ff8eca9477083c0fb820b22c242347989102903308648b043e780d2021a09ec13d1e4200f41f38b9322890f9e7e68a3b1eda04f4790803d22be0f9c181908c87cf138c02d803d21b6186c101916107ce207491b81ff220605f440c8fa687cf138c1f38f2307ee455489585fb04bd3c96101908c947704f451d8f209e47138c1fe83e69477019c90d413da2be04f47b680670136436c0438043008244ac8208259047228ec0828a0c9477103c1fb8a3b22c13b2e8b0908d1923188c2fe88f3a4be07c40ec87ab03ad229630481d8827b436c079813d1f4e05f488183a1076627ea3b6c34104b504f686d80f301123f3402d809b025600c4452819f027a410412c81bb0472236405387890ed904f67e6812b22be01041da808722ca01b425891450a1204f41dd84e311e621da646c60903ad1dc635384e30ee22072609c04103a52ede3fc9162973f11a48aa4b9380da021a544c469228928ee3dc9144915b010c0434463829a0dd42c6916a88bb11742a6846283eb09e431481f48a3b09e444144eb89d6138c28e46a780c61a9a127c317075508ce1278643046522a63e687c491430a8416a489d8c5a07c2448c2310bcd08ce048823291133cec7d648818bde022401a823d015646cc1e84875840640c240cc12b2475203601c80fd011210cc8144809872a0d4a09dd24b09c204ea3fdc5810e711ec640688088f3b00d48e1478f8be60f4a3b2cfed09ca3fda259c04308cb17ec1ee4007800e12cc0bf818308ca3c8c7958f2907421d9479a870905b63ce415f83b317251d9679582191e511196259818302fe))) (q (q (ReplayFast.packedGroup 6 0xd0413f5315829e40b2970c37525c1110e2b5923b08854c4e1439311844a091a987c49710794c1e3419306a61b10dc876530b829e1352984c1f304f94c1e1cb8754a60b160c8c05303829a4bfa980c0c1233d4bfe1be916aa5fb0a4c96a52fb818206922dec5a10a5216f297cc39122e54bde2c091aea5eb18b40f752f38136068a978c28725a921ae112828b10d54bbe35c82c6a5db128c09852eb807e021a1c7c38f23690ebe19183aea5d30dc48d752e780e207b295ed2bd11694b963f082c4a5c70e441d752e1829a068a895c273225611d296fc38f22e54b761b291630d721eb445d92c4a5b7089479051ab813646aa96cc4dd0f8e090a96bc6cb05ad4b561af829f0616072c1618af904954b4e30181d4a5a31bb43a952cf86de093a95ac2b5034110b621692b4a58f467416251558afa45528d5c1330345460e30386030e8145fe06091aa962f0dc43fbc6650e7d10b63fb842d13fa45fc0d98a611636160c8c1830f162d4b1632785770e6947ce1be91ae962f2b0c58b89fc963315dc2214b178a62160c14b835922f2170c2df8b1908ee12342c985a3162a2c7c05184230e3e0e1458b8b1d0aee193c3ad843f0752201c4174b178b060df48b581a70e7a47cc0998b170d6615c424b843f104a20a441e87e1065e0b1a959c37d034d47ce32491ae95f31f843e54ae98d7247ca216c42d0fee2b0c5748af915ae0e0c1128289254a2c6c0d89183055e29843fb8ac303964acc3af85b1163a467c9178feca567072c1878359075220043e488b10482026c8cf81a5163a053c2b692af162d2be69528b1b03622ba48c18a610fee2b0c1ac8af9061e4acc8cf81a5163a053c2b6875f162e0a4c8c892aea5674a9458d81b115d2460c157842d14c21fdc56180b903a60a4c0e58fed0b623fe2574d2a5163606c453087f715860d642b3858d0b1e162458a8b1d162e193c3af8733116a22dc45d87e10f9a20ac40392c725662b5c574809b25812ba657c835905262ba496283a895f30e141c08b1f15f24b3634191da95d304cc0a68ae90d720c3c965c3a906520b1a959c359044a0a248fd92cb01364b140a692b2a58f4a9458d81b114c2163423d8b14a58b068c1ba92b3861e2ba2216d2a5163606c453087f71586143c295852f16322c5c2ca84970ad24b149638b1d085a163458a8443256622e2965c359259510b61ac8a61258e2c7438e856923064abc35c88af116a22dc45c88450f9a212425d84b70b6a04cc0d2809b01822c54327842d107a0cc4965c293048d4b2609984b8a58f29842c7837d233e45ac0608133162a15a439e86b30976210c43892b0a58b4a9458d852f162e15a42958b19092e143c0d88a610ebe16cc58e858f06fa467c8b5873d235e026c06081330d66192458a92c38976211c41592c1884610fa95fc5310b7d490629885c28fef4ad43fb92bf13fa45fc0d98a6116360de48b791c10b062c5458b916b230615c4099818124822c74960875b0b7e168c58f52c18d720d5c18392af23e622ec194880705320ea295fd2bf254a2c6a95fc7f706422ba418d8af9053e0c1c95a81b114c20de48e0901f017e49a458b856703462c7409986b90ebe47ca95ec84509754aee0f28efaa573198c95bc6590bcd4ab604281269aab0e143a447f7a56a24b43fb8b1f1aaa2c6c0d881b314c227f41bc916f2382407c05f8b15162e15242b3858f03462c740a6875f15d24aac95788af117246c4424811d024e035c23b8597084611d42da86730a221d3c3758b189aeb0c3c8fd4d558fee2c7c95a85a30a6216fc2c18d5514c11fde95a87f70eba1d6c58d92a716393556930917e8fef4ad41c2892d0fee2c6c0d881b30b3229844fe837922de470480f80bf162a2c5c2a585490ace163c0d18b1d0266053457492ab255e1ae408e8127115e22e406b8477117a46c442492ad0e9216d421184730dae14441f1850316311fde38f92b50a624a9c93085c3163a45fc2468a61162a47042c1859f084615dc58b918322f24abc58c88b9092e1fdc6ba83a11aa94ad69268b06a5672124958c47b0b694abe1b186b90e614ab628788b5108a12ec24b852b16314aae1bc80bf034605140a58083243249ea954c3e30a054a8e05d92a2a54f0dec92052a58a624982951c0b100494a862aa845ea53f10b425b529d8c0249c294dd1910e614a661d491850e654a5e2ad845ea52b423421c42f185e248943a45293884610e2948c15509ad4a362c1928ca51f168c2df528d9fae45ac02280b5028a0092945c29f23e70d8c8f98730a51318141ee52878c5207ba942c683072e09f4941c07105014a0624f8130a4ff07ec827527d8f5a212a93dc0bf0346096c12a814b24ed49e612a92778c06076293ac36d10bd49ce0a682d8a4df0db48b4526b89361412934c0bf233d499e35982d8a4c7077c17752618922170a904c57b2411496e2c09178a4b3108c23a525582aa0b62927c0710049493619183b2a497019c07552418b0248f633391aea47722e442485b4a46b19a4061825aa45b48ac12147c5853e077c3e287d704e1487631583eaa41b167c21191e8a4130a7c1b186b902720b1c3f287e10ef222d40d087350136192412d51ff8cf21d2a8f9d19d058d47a63a5883708e9478e3248438a3c3026c12c51d98b46457a8e7c31f0765470e4268824a36f1b2c39e4da18ae2) (ReplayFast.packedGroup 6 0x2d065a4823d032e010c01f8b41197604145b1c19f010a27a25a0c5510ac6010c230803f008208f421b8b61086e15442b1846106760d243fc8b5b197e0fe4664870905ba2d025b0c19726a92d262b185511836010c020803f08c24cec632820f18fa2d2434793470e12318463785510abe31e426a84af16c12d266308c6518de0cec2a883490abe321c16e84db169122064408767043631f430e8c7d06760d3412d8201041a085c6338c6518da497c2fe831503a925569a482790402319a440c767129e25545b18881043632a49a4827919a308046914881843622046c8804f16cf083467e488182020fec4404b638ff2086c6d84b47824e283a4aac20d12a92d062a8856308c20cec0cb855f0e82136c5b18b4714e62d9c5b086b9027233424aac95500f64d1411e894f06760d3412d8563033215442af819b23a6012c2fe8461042e2d0499a84db0402344465b8d2d086e12d45b04b638d1e4d1a5a0c2011a15255610b87670c3a253c19d834d04b607c45a0867d12a9220621b88809683187492f831b19e12556008833b0692012c2fe8fd3241e255436182d892ab0d242af8ba126b51d9e4a7800f00220cec1a6825b0ac615641a185510692157c4348b4104fa33a4106821b042e2d8c3b38d011bde25546b74b638692157c6328c7d18da25562fe862317424d723b3c5510ac6253c2ac855f10d20d341a18b4104fa33a4106821b042e4d4c2308281004e003c008833b04b608f43b3895516c610dc79b8d7c96c708f45624955832e33f46c8804b086e4d5466447678ece36442f78817086e0fec443c88d10260f423b3c615077608f431e862316c633c46ad85fd0bde205c21b85e7110e255434f876696c7188c1a4855f1e622e845b185fd26bb179c9add3350d612d8e2ac83e30abe14346798cd31a0610dc2768b62a6a7003c00883490abe013c67e935b19e133a61a68343168209f42a885590ac6157c434894f001e00441a48ce926a60f245b4820f04163114618935b8c4617ec5d085e70e161ac29a9cce9183608f419d834d04b6158c2a88461186a4ce621b8ac499d30cec1a6825b129e0d0c5a082810ac61544021804108c24cec6748119268e2b12674c19b069a0d0c5a080e505012d2625a82c116912da65b4804f0086309a5b4cc35008233ca5a0d33916822da46139345043607c43118cfc96d32d0499c9345041a083c0f8862318892d0699c8b4118ca083c0fb8c7d269e319a071c19b01c52d062a88563129e010c230833b069a096c99c93532676010c9ad8cf3086e2d041338b6919d14d6e021820f03ee4d6c21b8d91269e34429adcb41051e4d660428a0ea6a7340410781f726a54d5e0758caea673253c19d834d04b6158c0cc81970aa2066c8e9804b08c24ce46cd8c83199e10dc11e9355833e29ca9a9cd291bde4d3e31181f0a67315442b1819b0332474c230894f00820cec1a6825b2672306c1008c6703e2188c10d8c7ca673066c11e9339086e2d045b480eb26992da65a08559068607c431687570cf22da299ccc35040234440f88623043636424abc4f705fd253e19d834d04b64d0499c833b069a096c0cc83430336255c99d894f269e09f29a8c20d1891253e99d894f033603ac0cc819b269a4d3e0e1891900494cee9a7933b19014d3e11c823d19fd4d369a6826904ca34a29a6c5630ab215442af8c9304ce32ba9a4c19b01d5255e99c833b069a096c2b18199068615440cd8d4b18d235346768957047e11841e08025038609f4683894f04da03ac64b533986760d3412d8563033215440cd93391a9631a49a48ced12ae117c23083c1004a070c68381fd0d1e351a4abcced047e06640cd8957086e34dc1e080250bb20f729a5c1fb18594d2619d834d04b64d060cc819b26914ce699c833b069a096c0cc819b268208ec11e934918c94d0619d834d04b64d029a4c1d70382175c01249578332066c4ab895900494d1e9a38435086231ba9a3cc77086e36129a0c199033624649a05345a68a07dc1068c28a68b33a41008c26a6874d0c107820319d14d0e67e81f71a454d0648a8024a67b04648d0533986760d3412d933d0332066c6939339004a07049a0533986760d3412d933d1a4e4ce49a0c1f719fd038e08c80e2a67b158c0cc85510336070c01283c10bae118499e8c812682075c67f53418782365c11c895908663744107868f1bd54cf62a885630782118499e823b12b24d049a1820f18f94d0e2a885630782118411d8959268231bc218868f18ed4d061e08437086a361499fc20f0d1e364299ec5d707824cf411e8959086e075c679533d83ae31924a7c1990336253c4a68024a67708ec63253398bae075a369c58706ee1b4a99bc1b326454cd616881d48cc31a048e446578cae19842f353338c0217fc269503b86fa163c81d91af0d7e4caa998d19f008a4bfa997c22f05014cb62b592c0a657197c32a85e69da7089406c8ed2a653467c2c7837d22d601141f092230cbe1d02769c28b064b0e2c33c8ed28497156c2aa8506848b092c1928244a617149498553278b322c4a992c9fb264706bc52f5321921a06bc472531fa22e3a941fd9132a5ff163c97f531d829a0b6a98dc35905124c4298cc58f20770df439e4fdd9caa40ec1048fdca33b467416451f38b1e47ca981c58f26054c5e1cb82838dd616943a9427f8506)) (q (ReplayFast.packedGroup 6 0x30d461084d5188210cc2578cb704fa31341338b84996f17dc1a4855f0c7e179c38587050d61319e5c78b6901e6158c0cc85510abe066c5a58201042e4d146338d191a16474c544870f08b6344426a8cb71a3e10cc2578127148533463458c82998f08e45ad4b8f85ea03cc6688c4496d303cc17a8767188a331c1a68b8f06862da414082011e6a348a663c2f50ece311407981990336331c674d1d316cd331e6d88c451b2232e61fd842c990f085c6b44c619a5234542378c9298a700a40178c6e97e70e841d38d7697e3083410b8cf097df0c5416c4b8f8d1a000a5b5cb6b080a0fec6c54b6b9afa10446d6402d805a00a463242f580062dac346842d01e606640cd8b8f23a60bd45a34b8f971e104c20c8d84971f30f42058c3496d703cc10d8b6b168e03ca5b5c42d01e60d340cc83430336474c17a8c3507f230e45b4828104063cd46144b69869a0d0c0cd80eb238a0b7a5b1c4c907b12d2e087810118ed2d1e1078c2685eb086c079417b8c7e483a079c0f31a8e0bd469a8b4701e6351c0bd8003085a103c5b18b6885eb000c0798d4702f60bd45b4842c85eb05ec28780f31a8e15642af8b4b1a0e2e8417a8507085a100c8dc8d3a85eb143c0cc85590abe0bd40b888510a052da620784151a6e2d0469f4b63808634da5a5c1fd041233b40208c2c92d70854676417b81e6351c6348d4312d62d2c69d817b185a010c5a48d3682f7009c10e84070412016469a8d071742354c0bd8cd501fe206640c8866969703cc6a38b4b16c630b25a5c96b01e6351c0208ced03fa2d2a5b1c209169745ec6834a73839e09524b5c96b01e6351c0018b411a6e066c0cc8a73004a0f0c69d8b4987f210b2539c0f314e6351a5a3c21d18592d063008a75889e0f724b5c0f31a8e06640cd896b004a29ce0e081c3137f33b40fe8d0692d734fc63485630aa20f0469b845b103b10cc49840f398d2158c0cc8551033603cc40e802507820f0c69b8d3b0ece34fc22d843307ea26b24a7cd43078634ec1e08d370ab215442af870b0e0a35442698d530a0612b427089c4903b000c348881d1a860d340e180f3000617dc63485630ab20d0c2a88d3f129e34dc22d84330d16353413e875512d619e44df494f838233b419d819706921fc465c92710992354416e82c1033e242a40ec50f000615642a886911aae16ec69f85ad127913362a8855f0e1649c40be84d6886b06640cd926c81e7000c34880f31a6e10d461684cd1a8610446348d3f23ea10cc69f8d430ab215446ab85bb0b5a2fc2266c435185a03cc69b80030d2234fc2068c69086647d42ac83430d161c0c6a68d570eaa354c3a28bf2886b000c348800301e620746a18d37008233b401f833b069a09546348d3f23ea10cc21a81cb099a34ec440c3f50859133619d8343069213e4266870f19aa0bfc6a98d3505aa0ba45c746718bb619c240ecd37007e32e463485510abe143c25784d50d2234fc8fa843308122fba3b3c691000503ce0278043009a33b461680f319710f7e20b842c81e715642af821103f634d46838ba11e62188c92f8d5319aa0b8402a870f1a86141c27283df246e207481291d51a75000e1a6833b04b6253c0798d4b18d2000c69b804f008633b46168767042a08446a3870f1a691d9e0218c2d009a32e46a1804f19da08fc0cb85590abe085410881fb0ece351c69a8d0717423cc43118d530a0e335492f84e514ea2dac09c831316951d9e0218c2d009e33b402685510abe135c10a82111a8e1c2c69a400381e631a46a5894f06760d3412d85630aa2157c1e485ef086e1184440823f19da01040258c2d1972000c6a184d5082212bc5f74003809632e40208c2d0792009c0cb85510abe29cc3b383d1101e20543c4878303aa181c6a884db096a2aa404f80028ecf104c1fd87671a8d29ce0208c2d00960cec1a48b410826351c3878a7305b12d060258cb9008230b401383d1101e20543c4878301fe000e0408003205129ce20887091a8527a63039334910315442b183c908c203cc6348d4b06760d3412d93388ecf1ee469d4435832e29cc01f819f197103ce4a7833b069a096c2b18551086a32043b384611b2e22046248041267627a46da80f3195a4cf46e8843307ea2d6a538ca0d14e202845ad40f3807e33340cb80f316c527a63fc8435129e2204624804113d233fa019c105006527a61a6834303ee083c6938deb0c4607c44368280910310d419d834d04b6220410d8dea9103083467f85fd0402085c0ea8d271ada188c3dbc31524bd1d9e027804326a233fa21ac94f06760d3412d8767110227a421a8551008600fc2b18461169208f43db843716c2331c5a387f9197d1ede021823d16d24cfc6c2934702124d6221ac33b069a096c4a7876711022d2421a87b7086e2da43478b408f6f22043b3894f06760d3412d8b4913d21fe461c8c41047a009c0cd8b4716d230d40268c2118a61edc3c48c6d183a31840724c6d811203cc0554b478ac615441e483f708c22d6a5a0c20f188910d611e833b069a096c2b1855108be30f421a8109168d27a6440833b069a096c4a78767169208f42b1855113d20f2421b8461158927a619d834d04b6253c3b3888116822d2411e819716d230d40268c21020a067c63089e898a717c411e81cd0416083c1608c31188a1c2c6294c61839204749a482792689) (q (ReplayFast.packedGroup 6 0x66c691827d04ce4d0c0ff8603008207646b48025076a0b3c6f984db199212d44b741378ece00b6001813702c600b43458dcc805b009c0168163026e18a4079800324be1324301804103b2086418a8d628993058c26480f282c71e2401681370ce6009c0e182e103ba1e746be846902c51e760cd8199005a070c3ce802501e604dc28e88190212158c2a8802705c2116c219812311d91e763c480f3103a00b401381370a3a01041078c8f08d233d23c4c0f3103a000c016802703860b8409b868b0a3a20640cc819b07860094020803f10da1e744078789041e323c4068cb490db01041e7481d800600b42b18551004e070c170845b026e1a2c28e80f310320d340cc833b03363644219881d07860094020803f04aa33f4664823916c1207665484691b61206609b800310321a2c63e481981e600b409b851d18be009c0e18199033620640208025078611a46394819841e3192264c20f02c904de09b869a879f36441078cf282bf01049a04137804e00b40e182e101e60d341a1862303e20a04436815f046a3ed409b83cf110231dc11c8164879f207463742f5863605bc37982fe82bf066c1a68343005a188c01381f10502158c2ac81c30006497c43680e50aa20b8422d80f306760ec42e0815f05ea0c6c2fb864917e60f3c37389290bce196456043cf85c206641a185510692157c0cd871505fe1acc0b984d5010a00941a185590eaa0d442b18551131e26244cf8995133626a4211847b0a26368217ac34306921c0c387817905fd057e01385590abe1bcc28181790a1904de2b185590aa2157c639823900bd00b6079802d026e4d0c2b185590aa2157c3dc815e85c306640cd83c1008600920afcd1503ee017a016c02d079e057c1a1834d079e09ec2b182f5067604dc12a802d004e03cc00185510992206422d82e10866331c455481986860d3413d84c90332066c0218025103225a2455c469191d13260cc819b07ea0b84021802509921a2c9a6894d047222aa488ca3913de029450644c986760d241ff83fd253a33f46f084c9099608e46f98cc905ba0b044a842f585ea0f3e1a68137000603cc1a19349079e09f240ec23919e50bd61a681370006158c2a883c108b600b4079834304f6057c17a8819a69a0f3e345934285eb25b421982e188d2327a0afc46918bd04de016819b0332474c2b1855108b607040138041004a04dc079800302be2204637415f833606640e08041004a474c301881d1a2201040cb85510abe057c1da8d9f03b20b3c65d84db033e244410184b11b221c3c6c5415f83fe356a09bc3c318e620746be409d83820104012402d9a3231dc01380f30332065c2a8855f0336080c0fb81ff1b9a05946b181c123a6010454483b5004a36146618dd709b612d40cf8910804f0d341a1819b16d2009c09b8da91356374c016827d01d611bc652402d96d204dc61e80271b5200b40798b4b05ea027402c81990336083410b81651ac6474c7988ba11b0a33746ec83fb103104de5ad813701e60bd45b48027013a000c170815f086631cc1e7895485c32d6c0798b6905ea009c04e80030ac606642ac85510abe066c8e9868b05c2119c1068d0092ab2554639402d8332066c01691d318a504de09b8b5b804e30e44d58467189926ae079800305ea2da4013868b013904de07980270ac606642ac85510abe066c09b8401081a35f48e982e1841a017a09bc0f316d20bd4013809d026e0b84639495588ce320a1e7c46912aa317a170c00308ce33420afcd7d0d162d6a09bc0f3041a03cc5b482f5004e027400185630ab215442af813700be119c4d5413781e62da45a582f5004e027409b80290402085c68a8d5f0c46497c7988a8905c233640af8cbe82c7366c1e78c9e826f2da40b180f316960bd4013809d0006085c09b43cf8a3a344209bc3cf026e119c234868b0ac60d342ac83430aa2157c0cd827d26ad04de014862324be3cc4170868b08ce04dc0af8ce496b7119c6cd43cf80b200a41008d0b079e1e1c6368c9b0a3a119c6b74163805203cc5b4800305ea009c04e85f7046a08e40b1877f0efa46b48fb8b5b170a1a2c0cd819923a64d040258b9d08ce357c6be8cbf266a1e3c6df4b9d9b3604dc6b7878f266a38025c2c5630ab215442af805f19e201649a28f311742334c4338d0296b7085c07949ab8d1634020b1c0f316d20bd4013809d02c6016402b80551a2a3364798879b842e357a0b1c0f300522da45a58080826f34046b78a89199d02762b18199032e15440cd8c7d188a37346d88029169610041dd805902c61e6c11c8cfd0382474c22d8d91153e26ac4d6809d004a012c6648137079f1dfc0404137a35a1da409b83ce8f3731f46228dcd1b622d2c0b18059080200a42b18199032e15440cd820d19fa07048e9845b1b222a7c5ad89ad004a012c0e78cc9173a04e4040920b079d058e0cc819b086633a46c8402785ea03cc0cc819b0f72311467480f305ea2da43dc8dcd188a2d2c0cd819907862e140e18025004e18bc6c8840d041a33f40258cc9190e337c0b182e123bd058e02a812b01021df43cd8162990f2144643415f80aa04ac040877d0f36057a633c6bf0e7930d635f86b0971f1c142834b8598ce30a45b48c3d18362e3c3108003078603cc2b1834d03320d0c2a8855f033607fc9a28c310382474c544870f08b6) (ReplayFast.packedGroup 6 0x6640cd8b61085a04dc07991d3000e015c4b783fd10cd22ae216818302ee019c035806d169600240be85510abe253409b88ab253a0ed426b4b619a46345468f8b5b880610b25a5c5590abe14141a6834306921edc3828285060a27ac63089ef93de32846e18db91b5a09b417584e516f127be1a185590eae27bc70182eb09da2bfa4f7c46f194e32cc27182eb16f219e45e149eb991227ac66c415f84a6057a4f5c46f19c926fe01e8026915722ac43389bf08d2015c68a49bf995207f464948ab8ab2158c2a8855f02ca22ac02f496f9bc207f468f48679a3207f46e6477da68626fc6a3443587ee10b202bcdb103fa33d2001c003001210d46cb842d12de349c02b8cad00e6019c3be405792de349c21684351b2e000c004805719c601a403b877d989236d420384051bd63794924877d0fe217ec433498f8e1e0b6202bc0d712de349c21a8d970006002402b8dd1069a0cec1a1898f189227bc4f5811b1a9609ec12d8265191a4cec55d49eb82ba25bc69384351b2e015c6e8819706860d244f58c8113ce067c666817d1ada0bec17289f893df10d46cb80571ba203b44f580f11901263e4c7896f885a10d46cb80030012015c6e8807900d636d462484071bd63eb41a6833b1a96096c1068a3b19fd10d6216843518920fec6da8003003200244f7898e886b000c035806d1a4e36d41fb8de50306352c0ff8d6c800710d4001496d8c0a2d8a21ac4351bd6015c6e8834d03320cec0cb819b12de046c624842d0826365c8e9804908a225b24b7c4351bd6015c6e889eb1b2e25bc01e8c4914eb104c216496f886a37ac53a8db5078606640cd89ef004a25bc6934a75886a37ac53a842c93d701244f54a7580ae374420383f91892365c01e89eb88a2487a3c7c34d0676065c0cd80cd01a2011c12b44358006015c6e8843518921ee47d68d97197236d23bec1fb19fd10d600181038236032e01e808680af1df465689eb0f1e015c6408049019601b421a40cb8efa040c02b8c8108ee0d3419d8257024a032a4f7c1990336070c03c80248f1f1df465689eb020611dc2a8856308b21df402b8c810f1e04941a6833b032e066c01e896d84ae034a3c7c4770aa2158c22c810319fe015c640921f007a31240fd82151a4e3cec6f5477d9a96040c67f8057190211dc1a6833b04ae032c08a93508197158c0cb855103360344065804908b1040e02b8c8108ee158c0cc85510336011c0818d270efa474c22c921f1a961e3c08a820118911e3e02b8c810336011c0cc877d038200941e1878e8efb25b46da877d1a96019c62481030402349a4b6c06d1892040c4c7486786760d2438782d903b1040e081807100f21e3e4f58cac8207015c6408047038206640cd8025078636d4081877d88d232b2081c0571902066c0238199038200941e18db50a3a119c6fc4057813627bc656810300ae2d6a081cb4b14ea312423b85630aa2026c22f840d07de365a02bca751892015c0ee8029020627bc656820512da35b43c7807300de36d467180810efa47dc43387051bf91e3e5a58a89199a17f453a8c490052040c0cc819b23a6365c219819f01021dfc8d687870f1e02b46fd823526692d2e4f78cad01362d2c5adcd2700e2009a5a5ccff14ea07ec6244a7593de32b404d8067000502760cc819b013927be4f78c4908d611a46fc881f1b6925be0e0896e93df026c4c7802700f227ae2348db4931f263c69349ab859e135a4c7c2011a95262629483ea886b10d48e4496f83fa33fa4b6cd27041237aa40cc07101d50f3e0cb8819032e0f3a4b4c57b06d21cca4aacd57040234ca4a8cd4d040234a24a6c0f300da060c09b487780f23cd2401c7cd100521b623584691b7120762b185590aa2157c6528caf08ce328240cc9e703622812406c80d1a0e086c691480d840208246a3479d97062f3c1468d0703be2eea3c4c2171a1513260138009185a132460e80710f3a0cec1a6878904b628ec9a247898f3a009c2648c1d00e601c40378c29185a0d341a181ff18621edc626827d04ce1c143c447b7802e006430e8cb68f3b009c2648c1d00e230a4616820318891e266118c29187215641a183490abe315c182850d09da0bac5bc476790ee0502264c027099230e46168079185209941a180d7069a09ec3b344c98992310406b8c1b185a00b419d8197068604744f3819f184206041d58c31074227ea3b3c0d7005a04744fa44c981ae306c616802d004e00241a68197068604742648075185209ec13289eb268a080c0ff819f188a30c47bc8c208993143c1f185590abe308c28284e31405038e3758502805b009c0168c6901fe03c46168067192d00b6085810501f6306c0338c5e804f000c013802d01e6038a1e7d3251465058e216813782c604dc1fc840f1b59058e6be8d910806362a09bc1631b6103ce300804314e9038e09b80f30992009c3b3804101c604dc079842d268645ec1e7476781c603cc0cd8199004a175c1e181370406086421a842d079e07643b383f91a221edc6ad47679a2a1edc6af43cf841e0f3c1fc8cf481c7009c3b382e101c51d9e09b80f3099307040e1934281c700b4001868d01c5058e1fb8de081c704dc01380f30006058c264834d06860a0407144c9805a4cf401340e3826e37bc016802701c63cd4654846f1b61058e6f78d91069a06641a185510abe))))) (q (q (q (ReplayFast.packedGroup 6 0x167c8ff40018286000409f4ca9838e30e2653c229072e1a0c2298c270c5a466a652c30d1305328604d86490f19327e2a492a099371ca41168352992f0dcc0e886cf05ad324e1e587fd0879323e0338086991b077c79f4c8983a21b3c16d4c8789020f9423943e7831e0f9c0c44c838a4a126c9194c8183320a8c8c34c77963242345dd4c73839e4882636c07503e12eee2bb864f177531961c18ade98c3077c186904498bf0d1c19c834d1121316e0a3802498af15cc39a4c53854a1ac2626c2d705b2012c0eb496392be258c2f34c49854a1b0c8f34c458aee15ec5554c3d8dd63d2a61cc2a3004930c61b99187232e0a942f34c2d83be3cf2614c28b044a0d9c2bb864f01462a243e787fd1739309e13e8c21050130768b58c1d035122468cb889106a5308e1c08b0085bb0e0c16e4c2180e2497a60ec045019d0b761c08b7a84bb097416e4c1b86a6465c5f9c22d0bcd2fc60e882588d571aac2f34bc380d607b25ddc0a3173b11f49604a898c9e2a225c7c22d1e5d2e1635984d881930de4064825a97071f3498d4b69845a191a5b3c15509b12d8e37389d696c3179c5a38b4b83ce0bf212ec34704b92d1e37386f10bcd2a26051824693df091c21f89eb8ffa1f3a4ebc67d0d02179a0a0c767255500de01b81408f63103c3d841598da205621d7c371075d26fe24d930a92df11ec996496b8b3e3b4a3f9c37524e5018e0318f228edf0efc3f94499877e12620dfc1bf0edd089e0df82268f3b0e243ce45ad86ee16b24aac06d02050f3e2d483ce92a315cc957494f882249424a6c367258922ae1bc901e913f0f0c44f42cb86de069a096c2cb025921b60278c8c90cf0dc497b481d809e4052406c3ef08ae09523dbc1a92662033a0acc2a102b22fba3cec59d22cd1e6e37386f10cad1e262bf848d0b751df61bc928c8ecf02fc970473f81824c52354c6ed05fd19be1ba81a68063022401887668c77108c2b885468b7b1b4494845ad8d961cea2b1c27d0502023c92745598dd61c52264c58d03511156337873e88a70e5c3418750888f1ba49324349888e11542b243438bfe05ea0a0c4b105820502096c12d0d510c7e301825103ad0bde247830285e701ac31682f285c33ca479e81fb1c390b4600491c884a701bc07541bb837636b46d484091af906ee0dd8d8b07fa36120ddc3f707ea37220b1c3ff0859057e00c9214800f000c0af8007101a058c02f802700f2057c003816300be009c40680710376086c6548db108de11a46f7868d1b9906ee0af8007101a058c02f802700e234ec64b846f08d235343468d3e82c7058c4b58d4682c7086c5b3400782be001c2648c2d188a017c5a3415f8d16057c02f80070992058c0dd8d4d042e35ba0ddc00702be017c2648163004e06ec03c82d100e211bc12942d18f3634ea129cc9b042e325a0b1c70504a6057c02f8027001217dc0ec80070992058c6a98217040235cc69787b70c460c541704253800e057c02f84c9004e01d403b806f03761edc4a8825308de34ec1008d1484a7325c1008c9282c7058c1a483430c460c142ac861d0eae057c2fb805f004e00240ec80070992188c0dd82d1151218744a8834d068609f431085510abe1c3c18f84d7253a25545b587450f39058e0af805f004e002451d85f703b200640e083490abe094c168816285c30d341a18071050207ba129c5f702be017c013800903b2006400384c903820d341a183490abe0bfc0dd807103de0a0431f85e70d861ac20ddc1bb0f12341a0ddc201040a34d20b1c6b1256d017e023805e82bf001c0af8163185a309c1058c311e62001c1058c3118b6308c2ac83430aa2157c38787050a0e310462b875309ca1a443458c3d0b7631342d687451829058e003815f0ab2157c0b18ced17e23cc4669870f0e0a141c67d8d0309ca33ec68285590aa21a440b285bb082e16b45fb41638422083469a825302c60d341a182f725062e820b1c3430ab2094c3aa8d571a9a3cc466a81bb0c46070c2fb83490abe354c79d870b0c261d1469d850d1aa21ac41dd84ed0d4217d40b142538c46070c65b870f129d058e43e89d70c76179a0afd3451a0e4d2c67640578e1a1cf2016c16f0311001e003834d0686015c033806b04f6020c0168d351936342c07d826513e900b602b8083000e0d241a1816300d60bec033800906760eac0af8253005a03f407d84531a7d094e4fd830d13f1057e64981ff192d017e301825303ad015e013803d02be06640cd805f004a070c02b877c80bf009c1a1800706760eac1e182e111ae046c216805f07ca15442b185bd1271017e003805f1abd0b860cb886682c706640cd8069004e00f40af881d0efa070c1708025078605e40b1481d80d2009c01e805782be001c043810300ae1a2c3dc881d10da05946b1820b1a7d158e0cb84cd9252241c0d8894080bf158c2ac85510abe34ec013820b02be017a003c5590abe060c0bb88ab000e070c5d082e10a0e13348dc816290cf24a40d68906879f065c99b83ce88a7114c90f44cd8c46027618d925e800f05dc0c185590abe001c04e8b8f0c8902764558007078602743be40079156001c8d08057822a009a003c8ab000e17dc0bb85590abe060c282834d06860d24382830500ae0214266868b04f627ac4f78d151a3e10d46884057937e021a003c1770ab2157c0c185051156) (ReplayFast.packedGroup 6 0x10404353678082323a404c72505422022801c187059e06326a1d00326d24d9c0fe82151a854da6801821d040e350a9b3ce4904123f42801d00326ce07e41088d42a6cf41840fd8e84a007400c7ed82051ca54d969b2936703fa085473253679ca208247ec5365a0623aac0fd907c84bb0dcc024804d04b9413e9b29045209e087472d5365a6ca39e41038e6ea6cb0824102909aa6bb0a8c0a3813080df01bc0388cfe98734cdc4fd81b113cd0a569ae829497af15b42b58bd6967f465c61c8352941701b4092429594162cfc14a8a16a6c74d8c9b0c29926c14d8e4fa828d13f54d861478ad489930304264535f95aa0a1c560535da6ba2aec14889f2a6bb0a2414b89f4a6b7432c11fcefd047e3fb29accac1052a27ea177c38105dd246649889191632251a9abcb19140d4d564358ac0a1ff426482f826721fd498e1c39262980315b42b5856918014d4e146829315754d462ca84ee94170a3c1438a0aa69b1624455534b802a00240ad4dfd8d8237f2454c58711514d261c28b3aa68b0a1c9a2534784b6012c93b5345844a09c29a1c86d25a64d06917845ca67f14bc8de818ea67b3f947fd8f86a677009c1a9533985d609c299ac29f246d4cb60b581e506014c969178ffb03454c2e2fb85ff0e25217e1b7885e937f16244df52f78b1206a2972c3e51ebd4b462c484d4a58b031495dc14b034503be0778f529c23043470881051ce94ade48981ad13394abe005800901c94aae03f924e8d57463435585648cdb19b4356c6c70e750ab635682aca44f167c06c922683d707ac180516186c215d48b052a183da2f0c03a8184a5230644534528d8b0e134a57ccaf9048949962c6814b24c9495658781ad14d121ee43d879ca30b0d741848951230a47ea159c6d124a90ac60c882b105660682941c20920ad36d61c48db4a4ff1f7c16144dba0824b4c917881d1ff6136a939c09b233d0dc61b8824ea4db0d5c1635265818e0692929c35d0e65494637284a10a05493e73b8e79080639ca921c6e50dde4ae28fec62b23f948de112835f0f85032633480c8a4571ae459652278cf211d28e9c3630e6944ae2d38564856f1f243e182b7048511561bd845498cf0dec633460b8d9a182a29fc6eb23a509ce139912b0faa14fc3e15165870e4592910c29f23711abe35784a30559487e3338dfb0e75485e09982c2a42b0aa417e520f853e0b12905c68d04b147fe3ad8b38a3eb135426b86cd07b936d62ce8db4a3d314ac379871893bb27744ec516d8b0e45b223ac42308fa11d28eac2a705fd474e2919242a3a30db41d851c58cca1ce28dcd2e5066519ae2c5866aa3430ce46f94e038d92380a3a0c6490d661d028c3c1e7050919ae335917b8d8e1ce28b3c6210bcd22a6364873885670aec15988a904810ac61af82b0856b0ad412042b18f461ea426e87cd065a0ac4120502987121b74913879ca04b095479ec6031e79407e0f2827aa02b08a48ca8f7984ae011c7a7c5fd03b13d2e1548f3f8d82402279ec04103b13cd6379816f174621dc6824f318bfa0962305c3d70c153c8e09c92ee9da715ec09c8ae89c3b1374111825a9c0714bc38a48a5809e2292700c7a70fc20b0a6ffcdff17220c3c5d94dff86160c345cd4dfd8d9a179a6fdc25b04ae011c5db486990d2057a022c047008a0b526fcc359048537ce140827d00e2486a6f7c0130012033a26dc58508c2156c26d4deb86ea37926b9cd7300820b526f2c14d1b0a4b826f0c43d211a2c626ecc36b242d375e62a872d189511a62348f528e5f08bc05b8cf6846f08dc3974dd3879211026e8c86d08b937363ad8b729b931d6c63b4d338c6e34ca6e1c3e521e127764ce875b13b936fe0e281c304f936e6915872e9ae70b546b981d6849348ac1244db58dba1d326d8c2a10d9e1b0c5b04da18e52494a6cfcd9b00ea09ea6cdc28104f618a492f4d9786ee46da6c8c58523a136166b98dff05a935f61ca92d09ae70b5430382d89adf209c421843b0a8212da6b6c367048e35a691587349ac704cc97f4d5f85ae180c6264d5b8146193c12247f38fe60cfc8b94d57844a09026a9c52322ed354633991da9a9b0d9c4a6922b1511352e29587189a8f084c8274d439cba39141098e669a7f19fc3a84d3b8a92135269bc7cd048134d60c781850a5605c2699c62d0e25348e6918fef24fe39e2691cd23041208547e74d2f8b3e47a2696c06700d609ea694c16b2575349e73e905703f63fe2691ce4703fa396a68fc3e104ee012412a4d19842e086c10090609a2b07fc72f4d118c6e1c62685c4a10dca1b0c6294d079d7a083c72c4d058a561422681c3f91d2d34067368e7d04063af267fc2a105f533f61e5912299f739f40338f4e99eb0dcc0ab80c5034533ce4578cf1917a1e72674c34704a9331e6638e6c81df03bc7814ce5894a1592671c52b0b8d337e8318e6d04223f8a66ec2a10dda0bf266cc03d04a9335694392f50ea1334e035889c99a30a0413d8629199f01ac92f4c31872e30c2666c4ad21d933261f290b68b8f4bd42e381ed00ea1422663ce5903fa3af265bc2a1192e1eac3938cb699870d743984c938f9e121c6494cbf86ee1b2c2d6865f189932ee1bb87f6996f0a843d583930e522d8265ac6d11967055416d40ef81de3a1a618c6870d0a30c2657c6ed24621cf2656c6670b59050e3348258827f)) (q (ReplayFast.packedGroup 6 0x379c6f481ff0416420c5ae903880ab111c7a7878d0d1100ee1fe803b1bba377c017806302ca0bcc02a907a80c7082c863405583fe431a01dc63907ba01ec01782f70d1e123c4568c8f0076423c2378f42807707fc67d846f21bd00be31c87050e064404017803b00aa0f740318e87103643d41fe90fb0d1e123c8838c8f27b9018e20290f51e76428c100906280ab440400480431d0e10143dc90f4807700bc38286fd22121c0c880863900763a1c218805500c63f1403484b3085622b424790fb0b5e147c245883b10b5018e382802f00763a1c40d90f50c721c0c88086fd221210c41e0861f00c601ac831861b0ee1018e3b8861b0c2a418c88381c3199e2d8c44e40558e0a00bc01d8e87103643d431c870322021bf48848431008603b418190630c3601543b88fc480ab03b4017870500763a1c03488ac80771c1401d8fc500aa018c78180290156020408090a281571c0c382910100763f1405590f509c600bc37e91090c721e048e684310a35018e38280ab21ea00bc7d690fb08d21c140178fad21f61c0c880803b1f8a02ac87a84e30dfa442431c8431079a215c8fb810900c6418c30a851d220d02ae382802f0c3e02ac0778fad21f603e416f8f5281df01ec79b80ee81571c14017870300f600ec7e285cb08ca10ac02a863902be43ec12f8b411e6e3c0c8828f5300520224040877f0f0e02ac11e90a282bf1c0c30f86fd0e0a18e4017803b00f6172c23284770b9a49c46bb8d7902be11243c184ce82bf00bc31c87030dfa1c1403d803b0b9649c430f84650b9a131c2c28d771af2057c1a4878389fa0faa0afc6390c3e117c90e87b9084a1b940af45cd80f6172c93885851aa60faa2e5c04d031510c625384b124e201347cb403b8e0a0be483187050402428a017c70500763a1c851810b005d0f36271851a805f1c1485190ed0e06440437e910900763a1c4a788150f0600bc9e9820120c6020402a82f91f8900ee38290a30e0a1c0c880888721f616bc01d41098c36484a01dc6fd0e0a1c0c8808ccd221243b42f993d3110e43ec01d8f0308660f34407883b0212122a01dc705110e43ec9e986fd21da1c0c880803d08624414884805f200a00ec2d7888488631c1444390fb27a61bf488490ed0be61c0c8808ccd08620f3440788110fce22649ef86530b9a1af415785cb1e9e40122e5c6fd0e0a1c0c8808ccd221243b42f993d3110e43ec21883cd101e1f9c9ef86530b96202c8fb861f03ee418c17c8ccf1f8a1bcc03193d6a7bf08d411d8fb52009221e9e987050dfa442487685f30d221a3c8829107110e3c0c08d93de910f10dc01a8887102d4f7e01e8955191e43d49eec46f1ea54f4e38290ed0e06440430f93d2a7b743d41fb90eca1cf43bc1fb90e6a237446c1fb9136a7b30f9474c41cd807607329ebc64521e94f5618783a8999b333488453d387ee104474387bd21e94f462be84d2a79f41d41fb906ca79b39c4740c3f71ce539fe73f83f71d01397e73083f71cbd392e72583f71c994f2e1fd900aa5d7156c2a684d290274d2c97543d590260f529e4c06b03e14f1e72786f323bd22162568884a2434484891872d223d4f162be84d32787154c2df53c1a0460fdc80953bf87ca405a8bbc57d0a4245da9dec66511514eee18483a8a7730e5c3a853b7a6864ed60e58164a76718841f553b192a21ae495e407180e24d3a9ccd3990826101c8524cdd862a33723f9c31d0fe519b61bd866c988b15b4622413f871604fa0acc37502b136fe1a680070c920cec12d47c5870e1f122b1cdbf0ac549ee1bc927aa75f0e245bb53ad841e07dc83c53ab8de6140a755ce8d08163aaa16bc2d709a20b529b9c3670e6146fe0b791be981b29743ce8a6c97f32bdc3ce8b1297eb4dcc49249b193622fe42888bf49363145428b8c0c935f27144d88511135d4ea629583f2996b0c8465a49c58a2a145c4e24161828e05829d3ce7503f6412a82cc929120f06c44834d159a2a41641008e7e9a2b085c68a53a59ce2411c1029092a74716642ca8b36a7431664504539f87320d4a317c62f0bcd4e7602483dca73739fc1fc8e80a73342ac1fd90b8a72f43ac1fd90f284bb09741ed539590020ea29c9d37526ff3a349bf8eaaa72339e473883f91ce54e3e2e883f2a71b156c2a684d6a7170a2c5ac5389867e0cd416b5387829a063a9c2c01b001a033a731c1f7041a398a9c0c1c1270131ce1b9825718e6096a362c2a50d894e0e2099114a09f14545954d199a32413a9bad375223a0fec89c5381838a095a9bfc3f91d314dd6203841322192f462b5856917a14d669ac829926e94b9e27a845c82c3128c0b04f2da5ce2274796537d8ad615a45215357a6ae27ca9bdc3ef07b21dac30282da811f163c8cf808f0f6d17e62fc85fd05ad4de608683da9c2317ec9384bdf8ada15a45ef49b78ade15ac2b48aa884bb013c12e41578ad615a44db410d86ea055c02481a2820f384408681070222382a68ccd1926f2080c10c8e5ca6f3346473381ff1d0939969bc8e6503ee39429bcc20d04023f629bbc0a114ad02f605e80248547180c7d8416185460582338c5d10ce12ab62b6856f0ad62ab29bac9f305264d62362c6c52011306e1b98c1aa6e706c44815371867e04c29b7cb090362298a9b6c28d1a45180630083d898b700fc62d535fa6a64d7a9b5c06d26d3) (q (ReplayFast.packedGroup 6 0x78a133c69f0ca6311c03687850d3e194c623806d00824dac1e187290ac21c9c1a88557068a153c1a581c10be647f42f381d91a4a37d4313877f1b9e10246f181790306338417f8d6b05d2099a3bfc1bd055e0ee41a785610696157408c811b195631fc04c805d004a316c0948131199600c40bc84af1bc51a7e0e085fd0055194e2088de30ca60fb434f91df0ee334941008d488d3f1c1c1a2834b248a0c12329c3ed1ad60d141a5862f040a349227bc7270e4a18ac27b462fa3be255c72745f38e521c9c1e1862e809f013c1a7833d0be51856394834f068a1c943138b9f04f61a222f9c1211682096a015c7290e4e0f0c8b34029805200ac63143d1886e0f4227bc4f70df517366f184071885172e6d383fb18b9147e62c8dc507f6368a28ecc2b1a2e0fec689451b8a36310c6d783fb1b19146e28d8c37080a360228dc3f7082230ea27dc4fb1b1a102c6e544fd9ace100c6b044fb881e10546c344699872495450244498dde140a218c43107fe102c6c044319b560fe46c3430386060fe42018d8c860736bc2078d8084cf3524692834f068a09f46f882671a9235ac19e834507560e845bb42799b66364c1fd8c4681ef1234248868d0d1e034407b84311e3e3c6c77f8e15103e3c3c13c8ed708923ba411d830301f62832181c0d11dfe3ba4181820b1e010c0e18180431e160fdc0c18f16860711a41818ef088d307dc77f44499dae3bfc248848d07de3c2c21683f71e2e0e9c07d89fb03060eca13cc68f0862124424680d101ee385413c80d126ce3bc477f81f71dd110c607b8491091a0344346843108d210b42248e05173e383c1fc8e0d07de083c70344499c2e386c27d8e0f07f2100c7068e1307de16e44b68e071c321ce411d80fb089113ee92284c784063822245c48b07f2100c784448b9e0a103c786446988d2124424680d101ee10c4216881f09160fbc10782031db9122e24583f904063bb2245c2031ddd11a640f8491091a034407b8431085a122c1fc8468898708ec773448b8916083c771448b80d64da2234c3030082010c1078ee08863124424684311c1509e613c80e6886310b440f8ef918d231ac1fc84031dee3bf402185b70b72021c1ed801309863ffc2b240f789221234068868f01ee10c477f82091dd510c624684910d1a1a3c0688469085a101c218446989221234068868f0d1a122c23486270ff20fac00980090b423ffc27d8c7f18fa13f478b8411098e3c2a27ec5b909e513ee209841b09f616e429083db18e231bc27944fb8b423c2463d8c79098f0f6c1ee84cf095b18148bb44699e1e11a420d8f0c891703dc248848d01a21a3c346810b141a28e4245864f147e219c1498a2c89173c6c1018ef281ef124424680d10d1e1a3492280f688d33c4478a8491091a16e4085842d08263c141f7896d1dc63c4c39c823b08931cb450944319e363c7c1fd84051e163c5c4b683ef0b723c7477487390e5a08ec0858a1281ef14742188f1f1e363b5c77f8f0f01ee083410b8ee91e020fbc4f48f0b1e3a0fec39687fb147d10c610d8ef9084b101c21643d58eba35521a4c36f0345057e3928c3081f30ddc2c091b681df0e443a9408189b2126c0b984d30a9249aa031c06307aa3a8201dc4fd243900be31c86fd0c3e1c0c01d80110012003c040804d008600bc9e381f124be03e45a386910d1e08c47978647271a3faa017c02f007602040218705009e03ba07cc0f902be44f4200915082bf101420b913681f33ad475483fd1d4103be66f820503f23962055c0f9226e444c204913c810300ec01787030102010405593c701de082c17940ab807602040208703001200bc0af80ab01dd0bce86990c107ee42ca0afc61f2391020630f803b00121c0c031815f23920f5201dc6390c3e1c0c01d82f30dfa00bc040870502be0f549e383491a2a42ca1a4c4110692420a1ead113082244f21e6c1ff1cd90bce381861f0dfa18e4017803b01020bcc75a913d1e76081484143498402434a179c63907ba1c0c30f86fd005e00ec040815f082e0bcc2279137218e3cec100907a85e718e493883dd0b0a00bc179868f088a0d2410b90c0869318e430f921d0f721b9427d84fd10d10bce10b90c682bf3a8479d8e6d005e07fc73e408180c60f0493883dd094e10ac04083fd080a3b247548fad16821a3c70d8ec51cfa3b1c11e85ed0c7a194c4458899041639640e08f4f03ae0abc1b986bd04b61a7c5f940819d6a085c869406380c63ad41fd912280c70fdc2028e94807700bc381803b0102018c1fb8da71b4a42cc10581ff20262d7483640f981f2448c1fa915081f30f8c1fe911a81df4f0481c40ab83f2082c9e7904c810300ec30f802f0e0602043de9113227a102488d8103218201ac0ff9074810300ec37e87030102444c89e914b1e2a17cc20484ad006a446c348868f2182451c8a48817086e0f5444640818c3e1ef202acca5133900ee31c802f078249c41ee803b010202ac02a8fb501f2082c0774055891e161431c861f0cd2117c34c8259084a070402a40ab97260c0c83a80ab005d04260958030810300ec04040ef90364302040cfad0c720f741e0861f005e03bc06180811f6a03e4105810183f2415a07cc81b204503be5c9830320ea02ae0ff90c080771c0c017803b00c7018c8694081838601ac667889d0dce1e6c4eb869880c7) (ReplayFast.packedGroup 6 0x15942d0849107f600641e0801f01ca3d6407a8344863b0f0c74c83c11d1a146c18183ab063a006473b80ad020a486c70943ab89220c1218ec31d068b0f9447a431da2aa1684478918d079615fc476430587860f041828e8d1d320fd4751430587860f041828401081a4432182c3c3078244541fd913086070f0c1e08b6b188109e61e183c7275506de0db83c3078209e2142c4131a0509e613c8e8907fa3a2a13cc40907ee3a5a0dbc411036d09a62bd929512d1038e1e183c701c5099e211929484cb0f041e393d083a31eb431d41b99a2a4e920dbc3c30782105c202910a82530fec85b4001833e0002090d0d109da3efa06ecb5d0d220962056c0ad021603ec71240ad9e9a03d473b4089a7324e42018c5ef0061016e107805a80ef14bc26c4067893e4dc202ec48526dd016e0298213212d014e87c820b2189013e7b480891f92016c06e87910f6606dc0dc819f07423e940be90fc80673da478b90c925c20214027927b03a640c410590fd02fa05dc7d280331f91013e19c822903464c940be9031041643f201ac8a50da213d2018c03507a100a62168031009e0fbc02e802900ce18dc029406780ce10041fd8d8680cf30fc1fa8c3680a700c402783ef00ba014c28d80290bfa172c387870903821c9c39485e7067a0d143918691075a019c6178c331bae0e8c4d2405d8062013c1f78053005217f428d87030a3e1ca439387230e4a070461d8d81081a36ac3478dbb1b8e1d1402e86230bce1c2434889e51b821cb46db405d8062013c1f78053187614741008d3c809f00a402e88a509ea0554027405d80ba123402e848f068a0cf41d8854f08d245bc8c0932480cf0fec69c82171ab901762b0854f08b6017c22c404f867a153c1a5855d0da2263c26b4029809e00c40298279188e36cc43688a507de13d42028401046a0abc21584a70b9a373c09084cb18fe332c01480ff033e02b400087970f15013e0298031240e017420383f9186e013c61f405d80a600c49038c3b1b56104c0278d808063014c020803100ba3d3c45280671b660c0c0358d170306081c6b0406780ba22940208f4f006201ac03b80671b2501de1fc83f71a92378c0c1807680cf344c1018d38809f013c436405d868a00c4033806900d600640298729069e1c9c1a581c100ba328c68b8cdb025236cc2fe85e704f634f430f8265060a37141758ad2825300c4029806b1a2e081c6b0818302510176018806b00ba100c1fc8267060e081c19e834b1a42344c0bf81d084cf0cf41a58129030605fc6ae81d1a47e0b62094c0530a9e157418184fd09ea0ed44d5405d8062020c1a280670aae01a40358053069e157413d805d0252187c30e850d064207446a7846f193107461a2834b060a0744673846f191507460e88c9503fe32720e8c1d11a1a34c469584ed05d209a45bc41d188de07fc6b84129868a0d3c13d8d4900ee0c749b140779a4a07fc6b5405d868a0d3c018806700d609ec04180190e521c9c0e085e70bfa07446a49173052900c60208053069e0cf404380310782175c0eb81d90ece0174081825b00ee0c0c3488de31b660fdc6c94077868a0f0402e917302060cf41a5817f0306181c384807702520fe46b082191a7904a61e08d391aba0e8449440779bee332c6b58c7f1a920e8c0cf8a5e80bb0cf41a580770862181c3848db31b260fd46e740318082021c1a78561067a0d2c018805d0252099c2f588a4825315841a78041010e00c402e801b00a60cf41a581c100ee05fc0c18129254636140e941298082014c2b0834f010e00c402e8077030605fc0bc83450132037c27b8f2d19fe04a414283f51a2e35840ff8d3c850b0cf41a283ab0a9e45ac6388d131a7232f46ae8cd7033e0e841728a8e825335046b281ff1a3501760818119013100c6020808700a60d3c19e8345069615740e0802502520a141338103023213dc1578c5b026205dc0b38d731b36096c95080f3006235146b381ff1a4100c627d8d1718ea328c6c08cc1037a01741dc84af006113ee1fb8d131a7207fc6ae426780a6153c2ae8077114a16f427a407780ee099c6d783f51b95099e20483f71b5501de6c08d8707fa3632029c26700ee0104036936b07860d3c2b081c100a6255408c8099004a13dc0b08f7a89ef0d3c19e81d303b2180c12d428582f205fc098405380a6099c03b84f7068a0d2c14284fb02f2060c3178d5d040e344a142c26700ee4dac1a7833d050917ae91f860689ef4dac34f834f067a364c142c86d246a0fba133c0530d3e099c6c9869f038218242f9877084cf014c10d820904ce49146894267838218242f98d0880ef07040298c370c1217cc615869f0c2a311a029c3c30e520d3c2b0872706a2155c1a2854f0e4a0d2c0e083b904ce17ac20984f70be647f42f3860d0c4e1844029807700e601b41f48c25060a0a1460f8c2b18b2313c175826d037a2de45be81e30cea1b64453461184ce104c0e084f70be6103c2058611185618561018c2e8c2307041e185f3069e15841a5855d00824dac0eb861102f205fc09880252546026408c8d410406346a308cd4504063482303c17f03060b6227bc267081e104c30386030ba217ac1dc834506960b7c3c2805300ee01e40368c251856310c6258c55183e184430a8c4f0c7a09b43298c590e0e0bec27b4653837a1a8417585cf0dbe)))) (q (q (ReplayFast.packedGroup 6 0xbca1eac68305010f1e1e083c725a10f461be81aa876f163497d43b5815643b21d5c6cb07470ddc16c436b85420e543544345a736101c20990e4863b3fd47f082011cad0c5e1ae929a86070d8c8c8895085e71c8c0cb858f23190b3e2cb847b0885099643888272525075e1ca8cdc839b16641ea41bda3ca16d20ddc0f101ea385a09bce2701fe3b62090c6d50e3500ce10781f720f9009e09090b6803f16842824019885a00460198027003e0064008808724c2493413240dd874242d2019c02707860f040198137039a0372055c3a5015504de09b81bd0375073600f801902fa00440bb8087004e0f0c1e0870b0e0a124426c8509063906f620783f7078604dc1d390b883770f0c1e081bb08060e9c85241bb874e42aa09bc3c10375037606e813707420bca0ddc1bb07ee100c89341bb87860f04889840f228504de1e183c127b504262c185be81bb009c1e183a501ba0e9c84a40dd87820fdc055c3a72125013e85c840f214900ce0138033081e0f0c1fb840922660f0405580dd074a43ba019c3c3078202ac013804f0066037600f802707860f040bb817d0e161c1428484d90b860c72019c033074642941fe90a6809f0f0c1e0804f221e1054885404f88060ff488b403387860f0487383fd21c9009e2ef85d7078600640088033005207640278321004e36b487888f303fe41c2013c5d7002200cc0ec8019003e0424190804f03ae0dcc0148087026e040c08c868f0d220ecc01380dd232a06ec0ff910121fe0e9c4b341bba10211bc7a0413780220064019804f0bae07642ef8321026e0fd401483c3078206ec87b88f303fe41da09bc5d70022177c01480190782362c87488f303fe419a084c04f006600a400880190bbe175c1e183c1026e23cc084911d0406419a084c01f0022006404383c10606073408c8103006600a42eb85df078604dc479804f03b20abc1db83f920fa3c5c7b481bd00ca07fc87e8177076a0b3c7e491591f4a12d40844303802200cc01480190bae177c1e083c3026e23cc0279139040641c2027c3c30782013c11dc303216d013e0088019003e021c1e183c1216e013c08c868f1e9a11bc8664033878600cc85b83c30066405c2ef83c3003207dc1059071013a43c2019c3c1006608ec181d0c907f242a211dc033078208ec02780110032007c04383c102061a4424782591dfa42a41a290ca847700cc00c801f0476040c348935a84770f04027d0c307ea42a2019c23b00661a441d54033803e004400c80870782073408c810301da177c18190311e2e07dc105907d21fa497c0f88177062e09840199059009d08ee0088019003e021c2ef83c3078a0f041b583d1026e0734081811904b208ec1818de3223a40c48ab8f1703ee082c21b907d21fa256492f81f10dc20c4c8d3831700660dfa11dc3c3078208ec1fc848b047a447a11dd0310476455a1e8c36b0d1e0eae00c85df07860f041e883f510fe0eac0fb831b24be419a1e8c5df003205940fb820b20ee027487b436b803e006434c810304b20daa1d5d00b041643a21b5c5df07820c0c1b580110032007c0438119091e0f440fb820b0756419c04e90e887a340d42378f32875707dc10583ab04760eb611c8f188757177c00c801f07860f044ac83e5079625744ad91bf0102497c385905e86d7004400c801f010e0f0434b911d2062455c081848f0476096478b8345886e2562181c3f9041e402a0e6c1cd222a0fe48a641cd87fe0fd488e401f803e0c0c0e6820d068907361e083c3003e175c2ef8303039a2dac28d8019002223cc1b583fb040241c21b5c3c10402419a1a2c1cd003e0f0c1e093cb202d0c0e0e6801f07860f04094c1292151073600f8411080a0f041e181b716d6146c00c8011214a080410690651922401a0dbd375080a106c208910e804716942b2401f86d61cac0db85d7004600441e08345003e3a341d686910d1e47cc2d68ead1cee3abc0ec815b0bde18f47288e33047619444478773039a082c1608e830e163ac200fc36b07860f040db85d700220c0c348801f0b5a07643858e4b1cfe0eac1fb820b1ce10eae1058e7286070f0c1e0830304f30fdc2018e8e803f007c1b58345063a06dc2ef85d70786006400883c1078e1a442d6873903b21524725850304f21c1492f8e7f03f2397a1a2c6c906890dae00f894106d649341e183c100c61d643af89a901c6266c28a93d886d70f0c1e08063249a26943ae89e506d614541d5436b87860f0403183a71ced0c161b592e2836f06dc18243ad87860f049bf43ab81c627521a2c3c1078e4a3218ec9c513a6144c4e540e38b4a038a132c3c1133e145428b899b132a26fc82c401f8782007c132840507ee0f0c0db806308063a3c1e384911ce20e9c18e88e907660f9447a85a10e0a140a18ec4910782006407d81051c3e486c70643039d120b4e2078e9a84cb007c0db83c30782018c132849107860f0420890a502160e9c169426587860f04031801f036e124473983a704ca0b4e92688e884cb0f0c248801901f60414710921b1c1d007e1e083c30a360c0c1828063063a12441e183c1003e44349ba848d216e042c1d388ed11d20f2c1d988f10e16099200fc3c107864dd40118011003e0fec1a2857d0afe16042c18491019a3c2407f88fd11a223b480780a502b6236c348912105a609621a2c3c5078e) (ReplayFast.packedGroup 6 0xc6c17e49ab822e09622d1c5a3260d177e2b685de9353162c8e249a58b321d2a46dc75f0eba278a1e8c58f07a1235e4d288db11ae3eea46dc2eb11b641124d2d0a111b63f02080c1c303823fe408090a2933f070c0e0828703be072c7e7499b83960a1c7fc479f8f3e458a2e5c1c30382172a18ec31d134a414c0fd8e7a90eb21d47ec443183860704218498f840a3f3a4abce6f03f6411248ec967122724f49268bf4871b0e34489818f0e12255a489c967131d0e364b38913123a0e344c7c323075f2fd449e438d927a17842ec81c3001e005c01081c7031e06149d4852b24e22fd40b8838d075e0bf438181c11336267c4c783fb08263e8a489c9671352063c0c289ab0272244c4ab8bf50e0614ac0e180170042071c0b8838d05f926ae4b3890b12ee06c41d989729353259c19189a9121625dc0d8897293530c8c09c8bf51225269610681f71cd5266e0e181c113661ae44cd8e38933f070c0e08f751f0207ec717499b9efa07ec7c2499587ba13524b3c96712db0c8c30a896c92cf185429885c312ce03b42f085d90386003c00b81c1003a26548bc83f3091a039404383dd019a350c3478691249a02b413f81b904b210b414a84111d012656298896701da003c00b8995010e063a30ac00f0a62170c24685d907ba259c0768017010e00742c180e50bc245e41f9842d00fe266c1bc807f038607049c080ad0d22392c30a92aa933703b4007801d183a033c19a836f01da070c0e281c104f60a5470580f105c1018e031842c8377070c0e3917c826f06ec09b4995801e00842be858302b517f62fe91fa931f38c47178e2907f238d438787091c5a0af471c488987ca10b2275c4eb1112405a4b6c9251207240c0d68967a54a234a4aec30b061e25fa4adc98b0796261a4acc16f17450bc628185050dae05741784957838607046a1453f8b4a14fa4a7c0d91235252e341827c928f1ba437187e71151250632a89410eaa15242aa91af0672191a4a0c335068246bc2a686468eaf1a0c3ab417b850205ec13d493988f627fa49ac2791d1124c60098009019924b628f83ef196924a61508bee92431c742b987f48a8310ec2a084b892331ba434393b8920f0a248fd48e98a6223a247ec5a10b7d23d694f883c91e71a9c4a848f1864206222fec5fd0ffd23b62d2874e91d3160c94748db85d20b9482a48d79f820b9c7db45518e7a15242a88753232e111a468c6f302de3412453c3350351205e2ed8315054217742e888168cb70dec633866d235e196c2f3489d80e6472a31fc63f0c4e179a44cc45d103a0592449d16d11520cdc19a91e70ea219fc3f348918dda4772278c4970b2a13c2447c5a119f122368af852d1125222e0b3816b017919063208093085100460088c1a910f0044654488580224cfa43fc011167d21ce0088dfc90d30044921485d802236c20afc01102bd216e00888909077004462f4831802232da2b1c0110ac5111e00884468f3700443cd417b802205ea1a1c01106851df6008877c903f004495c481780222d8240ac01113ad20460088b46901f00448de480b802240ea3f3c0112655195e00886568f6f00449514141802205023d9c01124311eae00891ea8bcf00442f34025802200923cbd1c90bb610a23c8c5a50dd61d3a3c5c119191d1e1e18a885c8f0b01b429793a90ba2142a3c1c4970f0315cc9d8477f80860f6a353c5fd115d181e22790108277188c667405980b2101409d45d7805233ba266c415085907c603585d103e111be205842c878f126c29084d280df00441c9822905421eac640819b1b7e0114012806f203d0f0602d8aca85e7072c12240bd802202cc05e4157802202e481740e3a6de2c9202dca5703622b0200cc3130d4d004600c805b12720044216405b80b6250426683c7126a175c23781570b2a1444071894b0eba0bcc4a383c10b6a181c43887671162254449043c1899a0f042eb42f39282038c26f82f309991dce1f28d7a8baf49342eb44cda49a00642664771a5924bfa370c84510511b7e1bd866723d917f645e813e878311dc1e085fc8db319248f946a98b461d3a34fc3690341194e05f82548ca31d6458c460d998e07ec10a908a8117022c306820b041e07dc830460d8c1a07e46a3463b830605dc284462f871619e406c8d2e87ff0ffc20c8e888c3b059473193a68c2b08340fb820f1ccd18467e88fe504023922306d04503fa426a00cc5310031004629580108bfb11ec23f89ac88633fe481f82031fc50f1674a85fd1d410f061e283c10861181e4a3856d0b6a21c445889188bfb0fe475e45d78bae24a2218c58d0861143615d90388787101c74540e380b6175c071890700b5038e02d83c30a56038a1e1c597078e11bc1e183c1135e24b44988939126a0f9424b83cb222635fc3af850d1ac6251a2f9c82b10e517be1f284708bd7026c4b745df8ebe330a2ebc1b311ad0f561cb83d48b9b20c42da405ba49a24a2029c05b00a511d606c84748b97410c87081f721211596382869c86230c441824557805223ca28fc6d10a5e2d9a1e3c14f0a5e0f1a28ec66723e5146e33291f28a1b0f0c1e08423079615c425c8d7b1e49122e2c7837d23e61fdc24544fd86f6199c39d44fb86f648f227bc1cb05263f92265d1f30917199c3db4345868a4e5c742446f878a0f042c6848f0863030422d42f38b4e)) (q (ReplayFast.packedGroup 6 0x34c0cf8ef4819b00dc4eb802102fa4bfc4894021806e28e492689d70042254c4af812b03622422010c1c30382033469380371472493426581c70042239447b875d11fe252c1d7898b11ba238c4cf88de804307040e180cd1a4600dc51c924d038e262c09580210d2222a41c6402182560084093412b8382070c0668d231a4e00dc926931923e61c2c34886110c3a16cc1d2899c8043003c0e081c3019a348c2ec8037025649c40e38a3913161c8c2f185e1002e008400e80d302b6162c33287f7091e116439c8699066a156c2aa87090dfa1c2c8e492390a0606ec0b8818a819b00dc4eb80cd05260b8401b8a39249a070c0e381c1133a262c4b981cb063a07fc1008203145a0bac729431d838607047228217043628b47ed82eb8e1e25c473242e1806e28e436982e1256603349de924d038607041498973121a072c70382011db90b8601b812b9472003c00e92b3277a034a01bd24d006d01860e181c1200a07dc8314037924a00dc02ac293019900de01b896d00c100de02a80370bb2070c007810105c2236c2d085270f120f7409581b912ce30c40aa895b13210b8602a8037002e0074141839701d617840e181c1011647243c8868f0dd614ac68281730b8604944ea405585c2259c190805485c30154030c037038607040be89431a4d01562f0801707e6040403082e1063a236c1d7805505d50c7661882eb930e0f944cb42e18c22172c080412b801e005c952808680c3070c0e08fe9209207e484a4037802e008401b80610256236c1d782e1066a0a0c0b842e1875e252c0e18017004207040b887910a560bac4ae82e101164264347893d0b5e425a170c017003a03ac0e181c102ee348c170868f024a234a175c1c703820c8416a412b92ce0c844b380610386005c01081c70382022c16a82db135e0cd41ba87090dfa0bf4481812b0f1216840b8412b801e0074069890d1419018603081c10386022c4b68943006d018601b81c30382018438787090e060b6c18088d712ce25fc44d898480c300dc0e181c100c23fb482681fb0b9639da030c0370386003c00b81c100c23dcc7bf81fb03f238ac7c3870505d6021c18d92a50b62260a030c03703820c747d4843100c21c2c7fa406182561c140e081c31f9e01843b28ff70c321a843d0443183823f944a782db1fea0afc218431d806e0c744a781c105b61e64160843192ce10c24a7c1c30dfa0c0446b897f130a30c444dc75f13051e660e1905303f2427a18ec037038607043cc889b0e160c7244dc2c118660c8461884308f3300dc2e5c00f002e021c9528942886325cc4bd875f12ed00de0e181c11f1a3fe421881011a4e1c2c382870f0b96438c86982c1096217d435086bd11361e640bb8fc3025600da175c1c31efe3e2c1758f6e91a7253c46943af872a0eba487cfdd121e42140fd8eb6921f08540fe8e688593072c164438d871a264448781b1138d30ce190897280ab0c3402a875f1309250e49289430ebe24f259fc3750991242e48581cb121127664ec8b3f12ed30c64b393051205262e1908cbe875f1bb41d7490d92a62434052898a93bb0d9c58c864f245918363068cc71fc6082481f49a78b42149c3c448db91b627724d0c56d247625424abc8b511761f8440392ca91b7236c4d38759134118460e181c10c2228b44ab4c2f90da30ae02584d894ab1d7452a4c25a50e4bd43a74c1f8dce0aa417f45758aea04e425d4c1b8b0e1b24454865f0caa1cf438883370c6e40242f345478aee108c2a34bf58012472a5f9c64f1bc12fbe38a802f0e352e8e24685c2914f15244534b8f94d625445324b7d83321edc6df4b79914a11725bbc16703112dae09981a080a7014c0b24b678cfe476a4a3c52f23b60c6c376867b0cfe21cc38a4893928e1b244494b6387260d1c154817a90bb0c5442e44f18ece49ea205c51109e109e62028278850b102c1424b5d8052324259fc377167d256618d8958911f14844474757872e1d5a1e3c57d078d0dae18a836a869f0d041a7464180522d72225c44b0c81197632e8b8e856f0d7c15b42b186ca0ac242ec39310b90976300825c96c30da47914b478b36321a544c367151120c618a88308b7b14bc2de4a138cde4de24d6d33724a90ace19082b290770c6c8f4434f869e20ea48dc2a90d6124563648c8287230e4414148cf893e1352064c2290191185665a886d0a3d0ebe0e381c3135903365a38915019a0db41bc8373075e18544b38a128c2b233c47240cd923607140e08255019a02fc4ea8615019b4e0433481c503820954007801d019a0ebc48dd169123528e61bd8a388287030c0a14b47968e2452467c8cf0362240c47b4b47a49a2d1c146828f11c92d1e92681c50382194c1d7d2a5075d2d061e480d48ca70de43294b3f838e070496b438d801e00841c64431838610c459f905703fa436259fc1f7041e422a516c1c3038218440fb820d1cb90e360ad838c899728b428d8a2d06fa163c076801d09952a3e184829f24d928e63339380945b49344eb8a13a56e03b40d993209297070c0e2894a92e3264428b898692bb25744b9830d12e128360e181c11dbe3bac0fc8ef493cb129481b49e38d1a09fa4ebc0f912cd275649288d3036624f24e9ce6103fa3a6a4e5c31b1e69252e1cb894a938b1d643ce49b38d6e1ad42e749af838e07041b982d4935b) (q (ReplayFast.packedGroup 6 0xee41df83bd23e64acc98c81150c9214cc359832f096e211c415843908f6274419389de865f270c4e683278cfe1e42077c9051136142c497850b01de0cbc193848925fe04cc0a7919f013621cc499432f864e23ac23d92ff0266053c477927310e50c9e4a288dd064e0cbc44d85950e1a239c475875f08f60ee41de85b5088621c446c882706f24bcc21d432f864e251446e881507720ef41a4809b065e23e44dd84b908fa10ea25cc815059627241dc83bf1052211425b86b30d721fcc4bc432f864e0d2404d82cb128a23741dc83bd0b2a24cc19788eb08f610ec413885f10e2234c2da432f91ba24bc1a4809b07720efc1de8489087620a442284b70d661ae43f9891e864f2514099814f029a237c43a8535013624cc470859506de237438e83b9077e0eec25c87e71082210c193832f109a21c49a8840b11c620fc2da848912e9238e1dc88dd077e12e4425877b0b66093c439898112ea0ba497748e1902a27244dd847d10e5237e40a893f029e053446f813311ba238447781b3132523862ca83b9077e12e4421887111c620fc2da848911c1238e3af892691bf20544dd898d136a238c4ba4535928a21d429a892e90eb05340a7881511f223bc47088db10be234a29ac36f029a053c09988dd102a0ee41df8535139225e425c86b9108a22d44a691d312c2192443a4535829e12242ca8933112623da077c50b102a03bc16592b3262a14d446e89bd0ad6276a46ec8150ada15dc4dd4535902a14d449f47a182ce05ac0ab45358f422512077c50b01de14cc44d893325fe467c099809b07720efc25c8847105603544974533902a237c4e48571137503be40a80ef0ace14cc29c8c01230214d44ed40ef928a03bc40a893f029a04cc46e875f0eb2249c47bc85f129103be499881501de24fa472c4b724062532077c0ef128a1e849708927123e238e3af88da8f43026c05f85c987720ef44938917125e1d7c3d040ef87720efc1dd83bd0b920d242a4809b017e251448b892f0c9e1104412882b109a22dc9a886510dae03bc4a448df8ad215ac4da4535902a272429a89788a1720542c6850b0e7e45fc0609181233e0edc49f8133128a249c3af88dd877e24cc3c0891e8a17146c28582cb11362354386c1b3124d142e46a8933113625142319265123e165426f83b90776236c29a86b90b661c346ea8dbd1b3a11442858c8501fe3142386c3b907761eec6c48d7b0e1a393c687470d87721c343848d8f040e356246dc573107d14d638e83b9077e0ef42b986b90a691f9e1dc83bf077a15a43f345cd8b9a11c246bc5b50be610ea469c8fb0eb2240244dc815127d142e036938f0a150e8e18a83a2912715a41dc83bf233e0d244a281330eb212e477285b491171acc25e487387720efc1de8872910b123492048758eda474240ad24d102a249a439c5710dc310ec37084b890d31a64430c6bf038120562988814906301243dd481597462054497481f87d6472c2e8800907b9205e1ee83c6902b14c441888e91029203e1f5921d101d2056920881f102e124440a92b31209207e40b8949103e4c548e0809b128a0ee43ad892b122e11e45f9483f87720efc4a886b92409205e40b8933107e207a42ec513085920fe2c1892b0a2645e449b4831a4c220544824817902e207e48281ad254a235240bc9490a62160c21583b9077649848bc88d5102e2514953919f265237bc8e5910c902f14c421583b90eb631dc8918917059a3f5a40ac1ad11a9204639684b6901f19fc354480b8eb604fa3f3cf2509711ede37084b68f572fd41ed47a19632193c3cdc8b7105611023ccc83f08751be637c85088a6b469443044bd897a14d4260441386ee1b2c657424d806621d2067c24d019d0fee209912707f6450a209c413080e444a3becb8f14b50e8e15083a28e6f08a46fd46ab870e077c147826e8cb74e2467f4657828a055a02ec05d085918fe2278600811f0df4047461d9cfa081482b461980963d3a308c3790351179e14f8ae88bcb0cfc8cc45e3872e466a007c00f1835178600788928bb3003c5be45cb801e251a265c00f11151166007863e888f003c32d4431801e205a037c00f00dd055e0078156817b003c05e402b801e00aa1d7c00f0d550e360078884863b003c43942eb801e21a2170c00f10b9080e0078830838f003c22341c5801e1e6a0e1c00f103d070600788148377003c408412b801e203a08ac00f1015040600787e681a7003c32b40cd801e1eda030c00f0ef9015600787aa806f003c2f34025801e0092010c3370e6e1ac200ec423168d005e0e5847f02c9003e01b8a39038e003c4c592ff1239003e01b89d714724934007899d12a600840e181c7038205f40bf8173131625cc0e58017050e259477d895d00c216c48004017838204042d88fec801f00dc4eb802114721cac2f185e10bb217940e08055019a0404007817f074a3f9484c85b113b2072c4b1400f819a00dc51c81c7197e275c02a810101a6003c00e830f12ee1d744be400f802e003c0108087006e178c2f085d9038607149de86650fee123c9388699066a1174344811504f5034e00b800f0042070c0e080cd0116021c01b8a39038e32fc02a924d0e46178c2f085d912960ebc4ae801d0b164ef433287f7091e26a49388699066a1bf422c8555247100767c381c11fca003c00e92ff1216) (ReplayFast.packedGroup 6 0x18dc3478c26928f13d412c49458daa1c420d5c37911de1ecc0a581aa92870c3c1868a1892830aac97644478b1e1bbc22348d191a249144ac493d927a26fa09ec54b027924fe3238036927b4a246414011992e00421e1d31f050a0f0c8854937870a0e2c9d743fb8f6602621e2c3fb078924ce2e886d4925f49145cf919a9257006c2519036924b02d448b401982de006248bc16d124923be05a88ee920b15a42b58b2091e71ae459046f58b521bd437bd24d08d116f624d85850b791bd647986f724de1bd448b8905262e28da37ac8f324de06cc1bc86f50a3a1d66589875916211bde1bc88f30dea1bdc0d38a0122de27fc9d0851d1226281c4fb89511172249e42488df885a1d5e24291ee8def0de44799169124d1bd611485a5072e1a0c3ab86f50dee237a493c1b322de2c242448379034e2c2c479851d1622244c5738927262e2c4a493c59901de2682492c1690049247e0b481450311244e67a8912921b1ecc1a948f3a49a2434479891f122f1d7c3ae8a07122e282248fc90d13f523ce46e891311e524762cb847b1341245e46e891691e724341bc81a70a3a23cc2d28d7d13f628044fa89f7140e27e49b1918491e7282450089f513ee23cc503490d91ba244c48685b122de06cc584848906f2069c2958ae716162b541bc851d16221d6435c8b130f220a0c1a080e701b23d947b5868d1bf5243646e890d122705340b092e1016a00940b688f18a5623c2486c1b3121a2c4c46e89131622245e97f919f028a02d4012816d018f1bac0638d04922706cc573890d162645bc58483790366069c5858951115e46c456a85a509121bac3a786730b2e036492c490da2de06cc584883715a9242e29d87808ee30e2c3b849058e8614744824909816a02642a68610920b24143af8a54920b28dc3ac8a34840f081c4b74903868237ea473d24d11b7280c46d88e71619236e46d85a31406467c04d89030a3647cc3248b0d15922c8c14b930525662bbc5958571173a20bc3e882f29207168c95388da920312547d3473786f6199c39b84fc91ff1a0c4a093070a92114c37486e311ee04048bd48fb96ba09fa47cc66d038d23de0e393b8856b1f241ab8383044a0ad491b48ef818a0092018c031098123ae31686fa8b4749342d148e7835a299a2d1c5a314060a6458645a38b462cd2470c56b1809234e498921a8b47493447088d30b462c3444288eb140606b450188ef11ce299a477cb2318ee2b22473c8dd23820f6c21690b316460f2c59548d3961a234c0d68a0291a72c3447088e7140614c42e1848d11a623ae3ad8b3691a72b744698b2291cf23844748a6691c70f2c21d48e1a49a236a46fc1c31be6465246dcb3311b62c3246ec3792589236e0d98a0291b32bbc35c8b2a91af151476148d58262009202bc0571365218e02b88628b9f015c2e7486580ae21923b4c0570ed121f602b887c91a720dc59b489b8eb620da127c36d049d224e2b986b923a521d6145822515111d1e166876b11650ade458871d24a647e429c82b68cef19dc3a3861708e121ce14f9262906f489c41b813e907f1d643af8be6851f0a3c61648158a624a3a3f9d0ed074242ca3f3c64f16321e6e846896e8ee319e423d920c8e1b077c186828d20891b460e99041185d1ac60ab92ba8cbb128401b460983be41ba2f9c37b08aa0f6430086050e75173630283d88b9318dc080405780ae226c0d8924d124d15463898639123600da29ac6ed1afa154c299923123b619fc33d810122f600da299c2a91869147e2958d0b0b5a1b2c19081010dde1c52285c7231b2e16b41bb86cb0a96152432f86550aa2071c19f86b10e9e19fc08044b98a5e0c8428f8cb50da2182438a81c7125a19ec32e886c88b3003c32f865508571bbc372803687c3192445443bd8cf6250202bc815127e015c48243b9a31e2a3a02bc05707720ef2063c7910c4e045205bc0b7018e00921dcc3b925662512086c60507c2043436a43bf8cf6071a1dcc56d077e0b2c8e093150136249c2e480c107710efe02b83bd9266145c49543b983662352197c14d02c24b840ab816d0106061a077c5170859015e4828057113603bc19787590b3215b41dc83bd11aa06cc49382cb1266236c48f846325c224bc04d848911ad0cbe21583b70ada1d6419781a3013602fc1df85c8865f0edc1b78375065e247c46d893288571d640a7893311b6053448f43bfa2fe15b41dc83bd077e026c05f892f122e193c3cd8650877f45fc49791a90b121664499847b1125081e2f985b481df081c48280ef25fe49344d140ef81de2414103805711360efc2cc871f077204cc0a7814b0856268c4c9837d26321f9c295851b24463622215c0ef040e0efc4a2890506460d0a1dfd24d1331081e44d89050366251446a92b3260224cc4978207077712142164343822a14ac3778d10865f16242b6934d034a026c2e44057920a03bc02b8949065e0d0c42f899886870e44493432f928a2054197893f0ada1d7c1a1893707760ef43c886730b2e11ec2e64343926e23544978283066a1322197c815036624fa02bc32f23e6015c33289c080af0cbc02b851b1371015e1be916d263247cc2c780570fee4ca2103c56b07720ef410392730875081e1dc83bf105221143b840578d7e17fc1dc83bb0f2211641a1868b221a41948878057040e4392197c42b102a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc348494333a33e026c8f98649263619e43e387d314310ae6548930317210ad65b98ba906ee4c0c55c80a50b5a45b43248c1117fa4c6c3e787fd11c5087e10f8aca85630a7c38f87c506661d143f6926284e31c8c0cb858f06fa45ac8cf91f3263208cc096c12d273d087e1ab8c6f070630dc14482250faa15e4052821f0e3e0ad415888010f3e0ae414f81df04e10ae6052857903220abc0e582410f8e1f3c26e877922c606845df82b911521b249698ff4843f02940c8822505120d5c1c1872b178a0a7c1848c6b0ec2232c44b821f06ca3c841f08c10843f0294112872103be072c12087cb0f9e1f043f08779043e483c8b185e90d7531ae112828906ae1e7c40087c918d51fae09581868fab1b645344271844a0a241c187d50fd609c43a282ee8db30d5c157858f06fa45ac8cf93190266026c3598dff05931b641644c71951e1b6611282890fc61f3436c824698df31c46378be715e131be565835b0512089405282ff18dd0ad6144835b03221e9415a81a098e32b2c6388a6926062bc2638cc7114d131ce53b9303169907ae2c7837d22d6467c3d0865723e6195432f8115063607aa17fc31b11520bfc7014c718b1e0df48b5919f0cae1e8404d813306ae47cc98c86490d664c6c3e587e10592197c32a8307022a07ae0dd81ea986f2b7c5658535186e31c42858af098e30894144835914d202942f08c6f965a458c3d487cd18d7072c1204c378b1e4c0c1be91f322d64c648cf864902661acc04d8dff26361f2c3f08c3715e131a611484f0856f0d7418482b727290956114919504aa3cf408e4c678162033448b80830319318e38f8497236636d243dc38510f5317e0b7852b031931762979315029e1e840c44c5b861e0c0a62cc309241d31561868b0098a30e9c62846878d0e4372628c3a521391a1e1d0910482a3020c0124147828e054401246859afa1bb48ed831b0aa6152434386850a6600dc363930b0e71313e2928cf8988f458493e8574864b089414483249707193c5c18b18988733cc58c4b83970622da620c59b261d238e2b8842308f2238a61fc68308a61ba461345ef8b36108c23c85ee98771a343aa41d18322458c24b81d0986f0d641644c358c72198c34e4c33867208bc60e4c2b98560faa618c571173930be93f8800985b445c8a684111d49282e8e482df141530ae44e8626926b4e4c0db89349837144c67e46278c4e3016922827e97eb1bac35449c78c7200da3bdc56d24a50dae3bd8a8e83af476c0eb89c706d52fc61438d5697cf0ddc36585ad062a0a846af43d197020f449884baf907e2f925d6d1d10682487a47cc3bd09f613f42a4866d11f21afc3a78b8f8cfe00da5bec68323b6329a5aec0d712b92d0652b8b1914d521fe3928397190208a41b983d5250a037c2ec80cd14e621fa59bc22f14712c161ab8293039637e4196c32d05850e8e36583a295d333c44374ae393c647ca1a8c47b03790bfe32f865503750bf638c82ff05fa18dc636406f84060d4403749d993b22a3a544c4a118692956504875d13f528e61c9921083d307a413f4a3581be03840124a2d87964a4a3acc7590eba1d7c59e406f862a01ba3cdc64f0f3528661c381df268928362cc813f118e21242da89df88fe10b24ecc9d90fc5276e28b89a093b320ac4b749d793d6091a1a4d1b50682473c1a4436f8ff214221a4c36f017e194c9a3834893ab0e2c38f933493a3028c9bb49cd967a2c6456749c98cc62fc24e3c62918d9076e24181da938725ec50449758f6625d2086d32902191ac600686b08a8f1c742a3499588f626524e0c583257d25ce1ab89728e6f32b439b45338dce14ca218c39308610bc61c482f0911b15f4446406f86e601ba4dec383070a2b8a235c27108d609ba4ddc09b168105760ae836a937302ec12c83ef1855148e45e91b1071619e43a684710dae4aa222cc52308b222a2483d1ef08591e7e1ac890686cb0d940c8829f0f3d06f60de813e936b06f43a543d1a7162e020edc47b145d012e68586cf006d011e0ed804b008e0f4230ec2a9006d0f361e690a320c6080474343cd8c3a085c1e649b39396338a4d7c5a50f7e30924d1c2151ff124ce49987129327264c0b2490d855a2432406c3ef101a095a4cfc21b0402422a4cec21b041a40fa4ccc58507ae13524cbc1ef250e188c34a49958b2e49624c9d3ad209607f486249918256063a37cc8770b8e05bc37c40238e4a008a4c6c5f71e61261e2a49246930b0d1c09887b29307010c01f84d4930301a4036926a92ff4bd40f692490e2525f65538517156909361268fed209a07f4864497b81b22b8a281c5030a0d25e67bc825a8893152c2a484488abf157c10981f920f1157e87c81fd20b9140e79c850286a7157c1a94977845234b4043804119b11abe366899482431a9409044c7898e38522aec25b0c0609521a9c55d0d5e0d4a4bac02511de0262484c22b121125ce1b18361153525c696391d292db106c2078e8a92cf0c9c1de803692cb2ebc5d683cb175523ee06c8ad4839f08a41b9878d04ae31cc34a8931039e23ea4b1c69b0d3218dc0e149618d9e18e438d425d87b2181412e495f870a0e04582495d8b2e108c23d847292b711fc4fe4953863600b24a5c56d0ade2a6a29fc52309361694375853f129623b24a7c56f0ad22a5a4a6c5071297140c0b687f89293) (ReplayFast.packedGroup 6 0x2db4295804b264e147c5888b1314320cbc4968a5f12432c2c254c1910ad611ec211813f037a2304458892109523eba5b8c369014a193c58c88b70f9a4c4a5b6cb090b5206cc071832f13fd286637a935513f516f62de8cbb14322dae5868b3f8ebe2cd250cccbb0ab21d622dec5bd16d62c323ebc1b114cd16f64658abb167e14ac2de89cb0096275402d8a19036229b43eb8a5c94332c4c57b87d7827e19e446287d71431275624789d495872b1c28b8ac28097342c37583270f2219ec02580370c721c425b5c1b1167e299a5b1c22b0246492c0934b5f8ade15a45324b3f967e2aea5a7c56d0ad22cba55dc4631871232e56880cfa49a033c56a81b303621d7c4fa8a590cde1d9c231832f15b62aec56c88cb15b91e861508375029a4b8410fc7a1043d156619083270ab21e4433d804a8ab314ac2ac432f8a560cba067cad515c206c45a74045808a02440674b4fa6062962571c3e5226111b624b85950fa6213441e826f08da102a55cc47f15252a96288851517912a463598d3295074c6c4f5896e94ef06c454649d5818619a49738142932311fc2da498b86b20a246ab446b844a0a241c1830d03be1e7c3ff88050fa6212423585b492db14441a848d5891e3742465c511059d2266186887a912f1b9c7a54869891e030c3348b7902851cbe93283b70992051419b8d290e5d20b62928990849315ec38e835f014a092458c88af117213743bc92b4846f0a7c1af8801046e1f7c90747f78d061a6a13ec34f04f9131e26582a70179086e263820104363bc2124c64f014a092458c402d8a4a00b211bc71d0ffe200426e88b1046d1f9624793428fc702140be88d48fab4b4c7e98694856b0ad47f2863318263f3468c47cb9ff23f4c6098fcd21b24a0c68042439ad2090a14ed22f05391f1e4a886b9027246723e2c16525a622623d8c16723a91d861b186b90ae61d8424b851325791cbe01280df0e5d1d8635c8c568e9b36e41214417882e395c81e82091fc11c8664f8d7c8bd310542f446d9801a00240b846bb9b9a2dc220bc41703fa08547354417a11207ec75c4415882a25b461644158812105420b8e8e8bd33aac7514543809a0f72291cead22ae082483f44f783962b2a26ccacb03962bc2111c7550ea2154c2a4870109ad07460e8845503a20dec11191cf1759088e0e88cad03a21cdc5878223164912fe0b581670199088e1118af0896b0a7c3a6922524c5091603a818c83a3074465d81d1239e4c0c122424780aa18b413f421f9ae606120e8d24d03a2087c28d83c0843f49340e88b57043e2d920e8caf103a24ef4959924d048b136458741d1a49a12fc0e8858b0a3619941da87390d6609146ff924d126e1c7c56f929106be089458081cb244109160e88665249a2c3c18d848f096a07ae18784f683a312fc3a1835f249a07ac1238bdd17aa2ecc14f81d1153237fc12241d1a49a2ecc0f4852303a1091e0f5924d043e2ef4071924d03d21b6412341eba49a2c3c0f584d9a49a087c07144bf897e2cec1dec58b0cca1ce435f87f7066a19ac1de81c71a7e00da25fd24d097e23fc29a84d9161d148e8f992ff233e1924099809b25e11366926821f170e038c92686d8897f49345f5821f181112d640e934088c3189c8e4444181be4cba153c2a702924a020e8cb7f03a22e1a1f0c6550cbe04042158a88876b162c332848f0cd621a439c43ab872622a48b686550cbe2d8c19c81bb1e7e05ea1b2d22f1826047216ec9d511810b1e18d8c5e85732e340ef8bc4856b426c7e98fe4853b20749698460808f0df42c79183008d088e10f837b0cce1b7c47c84fb09fa152c2a485670d660a7415c82dd058e2cb416e819102722b7c2cf84230cf2088c2958b0116362a3c23c85230fb9088e2cf84230e3e0d5c15a829f151e318c3ee87e317ee1374415822322ea238a15ac42317722f041e582b4858f06441ab8bc518222ff414f830902720f2c16387dd0fc61f94415882d11c612fc04d85431c390ae60c888d116762cb458d8b330e3e04e41e58423056b125c6208faa853b49a4534421f843e0a7457883210d9616b44c5865f067e0d1c1528101038234cc13e429d95960ad414e82b906122c0215ccb01053e02942bc83570526072c15c833303960abc59688a90a5e003c32492d31fda1c1417992d51fde1f3c3d887fd08461102199d1630272380215cc293055e13dc9178ef4856b087c53481e98b1e0df48b5919f022a195c34080e103d101561de8453260e152402a429d843e2f9c578829d07820c3c14e831b05fe2f9c15a8b2d0526072c09c933c856b29dc5598a8b03960a4c1878fe51ff621b48208f87212612d484f429d8b1e0df48b5919f0cae020c07081e515c6049210fc21f15bd07465bd8b43048e2a0c1ac829f0612074422c8b89048b458c09c87a70fc2072c16141d196f62d0c1238a83171a1c7c5c5859d03a22e2445486c90c92108c149852f16862a0c052857916f6072c96a824502661f3c26c87fd1ba5091e5a1858f06fa45ac8cf930323e604cc04d8b750c924bf210fcc6f043e091c5a78b4d06ee0c848b68b6d16be4dec1e5830d0769091e637821f05720d6c2bc8191186e0ad438f8383051208940528af1064216b432482471e421f3c14e877916d60eaa15ccc73057230dc15a828906662a2c1bb832122da2acc552937b0796)) (q (ReplayFast.packedGroup 6 0x4dbc15bc5e116e22c42124c17b15c603ba0bdc17b0b520f04017873313224dbc02e932701de297c5898ad503220e2c1128249186e0e2c297800f0dae0bfc3a482dd033505ee02e899101de16a41e0936f14be2c4c052865102f630da02ecae900ba2644077802f0b520f0439981b126de29641c18289044a17842e58c370336193c15b4a8d83962a32574c05d13222ba40d8936f189a29643538b4095d301744c880ef03624dbc629842d0bee313452c83510a2a11643eb4ae387aa08c41d5c6830a5e4c1c2a9854911ee18e4999869482f7161c297800f11521b241d584590baa45b419a833902f6127480e405d932203bc2d483c10362298402e8597048e30dc5c485150a7e1f5a02ecc4d070a314c4c8805d036229842fb936f0b520f04077842315c62d0461b88af116e193c5c488bd105610fc9498515134a026c1fb840f0fae19cc08e88d104fe04ec922829321712b8e1d584590fae145462b47f788fe2b8a3bec31b02d6062a2fbc56f0ad6298a077c991005e1ccc2d483c101de10b462f851716d9057634187f7175217dc47b40ef98be03bc0ae936f18be2d7c2d483c106b206c4017877c82bb317c077802f0e6616a41e08ae90fca0a4c0ae4ae995d22644287802f0b520f043998b6da6de26dc52f8c5f22c61e944388b76848f0f5419c824695d326444db850f005e16a41e0873303624dbc1af8c5f0efb2ba45b68a5905121df45bbc59725611df60d8873310e221e445888070efa47ec184853503352db69b7802f0e660e5c34182810672091c48e8c3695d3314c02e85b5085a31341c2936f005e1ccc2d483c108f621e44038871104e0d7c1e588e3252608f49ea499193be00bc4c84aa383961f12506ca6f091e1f949da4991891e213246aca5f22c2317a426c7330b524edc1e047338e662b9a3d0c7d716be315a3c1c31b265a0e4c3d880248e6706c452d46cd853e0c2481445698a5e053c2c4923309aa1b349ce44c7863a1c6a236c51516d9104e1ab82e2865f0e0c1c28a8485c70c2443d42798a221e0a117c511134105760e58fec816716d48f78511154500be0178567230215a42b7861514c900be5fb80b306ea460497084630a9202e4057822f02ba0c84197842d1426379419f88870ea6020c017921d078908be0a683750a1e0c843d0938682bb05740598bf70b92118c981832f085a4e8c5d6899082bb2fdc05985c908c619bc5678abf158e2b142cc832f085a2b24574875681672fdc92682af0b520f04059804b0b2a08bc13c82e3082630dc1b382cf26de10b423f83e50b6a21bc438884d11621ccc9b986490d6611b462f815d081511b61898155196623542658b87098d0b8e9268bf7055e02cc025822f0b2a16a41e080cf044a066c1c3842d141a32ec2478c370e3a0d9c190861518be4d7c23f81df0b6a376c87d886f09ba0b8c2364a0d84f2493415780b3009608bc2ca85a907822e242858c3684f3493415780b3009608bc0678a0d189908be288861518bd02ce11780b3249a10b413c8515262e1f5a13cc42d262e1f5c61583e5227908be28780b30b5249341e0859711fe08bc61b419b95ee06c452e40b38b5249341e08bf718a60c8430a827918be318c1508019033634a43eb8c370a222e24059848f028e2ddc05e4c63a49a2fdc30a8c5f18a616a41e0842d0a2e315c3eb81610a3e30dc5c4848f017931366268b1298bf29940d88b0a84f30c849268c530b520f045fb850f0a561f5c62b82a1033634a461b8b890166051c247827905b602f4494800d063e28ec34e4c57885a314c60688c710922642606cbf903623032629c599264e31360d88a6c986f2c440d88a6a97fb0d3c32347d78fae2c325fbd24d055e2f04981866f08c62f9c5fe80cf0096165461b887112722fdc2da4c378f9222c49ab81b3162221d45604bfd88c64b846f79385029a0c8436580cb819634d25fbc511158e2cbc4358a0097cf2c240d989fe93e706cc4f94bc1a49a30e25dfc1af03662a5a49cc9390366076a5dccb1303662822117cc39072e1a0c624822f17134dbc02e84428ca31e6c32840bd81662e2407080bd255a0092401c80313150b2e52b82cb15812eb64378871117a22c44d18b1915f62c8c3ce8b2893472c0c59e879d16691e8604188871ae51b2e0a68375032e0a841c989a31251172618987a0848f1a0c12393b886ef0ddc365873d0a961cec3898c530b91066e19083770e46066c1d14ba98d061a6259bc397259a30fa00cc6f300310b868ef82e124bd24d6338869483370a84694814703362cda218d25f04fd109e1a78f2e845f123c50c40b3845e037c21380b301310b86316850885a7070450c427988621b3c36182e1069e034c0e08f2e836f4e4c49a81b704f20b4a5c6ceb31c7e13b474c4a738a964a5a4d1cda105c126764d1899d1a0d268e86c89a31cf9267e680899f250643622fcc5f918991bee114837314e517562ea85d10df52e260928123010602f25c3c08303092dee28b8b6c96f3145c0de4b73810a0542025d1cf00952db62cc847f0379286634c869b0b7b18dc069404b9196012c46d8b0d0b7a06c453393030ece4b8459a8ac901361d7c5c145bd8b7a2c8c025c5bd119614ac28f804b0eb228645b6851f06422dcc4e589b303621c3452e4b73865e1bd40d992e1140e27cc04d8b82943314ac025851f0eb2) (ReplayFast.packedGroup 6 0x145c805811f076d0cae1038485012614ac02e802f065602e40578657122e061c08d8c1327690cae171805d040e15ac1ac931506de2cbc327830f0526072c94c832b13b90dbe02e931501260b8c103856b006200bc28b843316ee4c54295887110f222c440385af061e1e7c570846b0dd60dbc61e44338a2e081c04982e30ad600c40b78b7706b200bc43888791162201c2d78433160512965798b190c9e22dc45c882b1092129225dc29307024a62252c42d07760ee457643bb890a15ac1e587570a7a10e2171c05d25fe467c32b8083012602bc9598207006200bc17143298ad612141e58517065221c42da853d0a761b82194c82710861502171d331122e467c04d92ff02664ca41be858f0a56031c0c6831b12be0c1c2958359065210b41dd8afd05264b543a082e287770f2c28b912286530d6457a8aed0b320a4c1d489271009081e103803100ba00bc04983290773053c4df902d009224f2194cb2715d62c842d788b50fc21ae41ac829303960c3c16283290605081e0188be7006200bc575805d01264bfc8cf81330cae020c0b6820685c70ee4179420786b214ac0c6830706362bec14981cb053e30bc179409385c6017410392b3029e06cc816809b01260eec5038b8313e90eee049805d040e053c816809b005e0b8c1dd92b30ca21f9c1ac8b0315c20e041848289075220043e483b71315024e02e8207029e40b404d81b305c64acc0498a070f364d5a1ddd2b315e62c6445b882b0c9e053c2f5902c8127024c1cb805d040e19440d38339187d0b8e018802f15d601740498207029e2f9c0d3902d0ca20cd419c809b15f60c240e58c3f15b2200c3cf42078b2e00bc018820700ba024c4828aef05c62cd42d788b910922c8c46f8b2a85c72c8c2c7837d25fe467c39e813323e6026c359847b0846192421f8829105e1f843e88a8f26362bfc3428adc840f024c1718031120a081c1dd851508590eee01783bb0b2a110c2da8af310de21e48d88807094a2c0c8ed86730bde10b2252c35908670a4c179c3812775081e17185950062241402e919f23e6026c324842d08fe145410342e38b2a06cc018890500ba00bc57589ff1642125c28882e3164e277c4d042e3a5fe467c09991f32632026c32486b30976211c3e6931b03d22b62049c1b305c6024c02e814f006200bc959902d17ce27dc50393570136193c45b87cd26b20bca049c2e300624df446d93a3005e2ee45f389f714021c7c24b85110126281c9ab86b90c9e268445788b5108a23d425b833108664d646b6409385c600c402e81970b521c8c2c7837d25fe467c60e8145012604542ee84a522550d562b688e085c70174018802f06aa053c816809b2566194426087e706b22bac5918b2915f60a4c17144c19346130446446518636317226bc47b164d0d561aa8031005e135a2fbc6731349135e9d184d7089610b226bc8711162135c2d7cb190bbe23cc57544d790f21306403846b86b22cf4579838505264f52225c90508fe47bc82785b4876f072c579435580ba0c962d482cfa5fe05148cf858f0e46065c8f981150b4e112c2ee8ce48153358c25d4031806202a415bc9f315810a9e23f89da839b0c2c90740a98152165c01889fb09060a9c58880a9005e2b9c02e926500624d640e981cb02ca10b44ed8b0b262a11444df81cd16190a9e28d805c82f70cd48d040a9836600c402e802f13ee146c503835924ca4d640e981cb061e02a404d817b140210b44ad816508a226fc46d81cd8a2a14bc7f6417b86b2254418188b7065634da054d3150152280409986b912ae254208fc6b912a2480c260403180ba4c0439f817b17be165c264833906aa0edc0a2813324ca0304076819d005e2b9c56081b516162c443d786b912a246b445a88b7117221143e68849039a047c51a8ad5044a4d7c0e587c517e21d342d7847f006109be0128083023905ee02e84c906720d5419a83b7028a04cc932930101821cfc017817b091e047c06b8a3526a609bc55e8acd059e2b1a137cb4f056e0a9c2cb826e854f00bc1538aec84df4d4c13782cf8d722544187895684df4d4c01788cb070609bc2d7846b15ca0b3c45787d31aa248a2167c77b0c921c82137c02f0f8a09bc2da851105062bba137c225070621bc43c87d3100e09bc0fc879e856f00bc57982a78396277c3e241cd88ee241a0bdc4c906720d541db814524ca4c04060873f005e123c08f80d7146a26f49a9817b157a2b3462d8ac682f726f42cb817b02a2073445d880707520c9418788ca839b0c9456d89511195054657a8c5b1661047e67b8151023d05ee59e832515c1017661c817b054e073401785a907821ccc9b780a50bee017458982cf056e2b5202ec05d01ae0734153856f005e1ccc0bd936f0b520f0405285f708f6108c2cb81910e3e1dc43288ad5186e037c070812b0b0e14bc36488a909ae192448045f798be23543d4882b05bb238c21642a794be07360d881cc8493059c15341cd94ae00bc52d817b14c60734167824914b10b3e98b88ff0fae30dc2168515059d0926144802f03961f2a0e6c17b14c631341c28c5314ae0d642fb802f14b60c3c0e68293075107363ff8801100a22f44588849039a2d045bb86d70a1e003c216875714c905ee4c88c3881df123c34184530dc6286202ecc390b520f040bd805d01de297c1248ad51322))) (q (q (ReplayFast.packedGroup 6 0x49141f58621133d0206018808106e6033c91a834705662752067c04b0b2a00c465680cf016624b40d88b09162224845894081806221a4059856f006209e412a859716222b545848b13027e0d4433c877108f6108c25488c1118a143c06b8b0b104e22c43bb89691f5e11c4583825d0c921acc1f183f701aa026c08e825907de0202163c93717020e1c5da4279816615bc01886df04aa2c1c56a8b1316f62c2a12ecb0715aa2c4c2368b0c84ab06c405941558266245c0c340c78dd614ac4a68790816710b4063803101664704934876706922c4457382a71615031e01880b3017e0de426491c103461dac3b3842d018e2bac57683cb0a2e448c8598181074243b2063c03101661d9c93480bf06f2068c8e084c90282049c3b58477023a035c455813318d205542a48d7d04aa031c01880b3028202fc0938477023a035c455856723820de40d1813318d249a43b384c904f21dac0aa85491afa09545908afd06124a2c12e88390263201c098425d92ba26541f286730f22236212acaf3164e2cbc581851707960c24891818121d905560aa8aeb15ea1dc4465415582aa165c13c89db16421dc4598415595c22c9c3b88b3c82630d5c1468d74816749342168a5f006202cc47c803516fa49349b78a59051a055461b80c30e6604c42604155a1660f2c53281318a5e14fc86985150fad030e496825c81130d141d08088816704c4018803501662ab42cb924d14b2297c5358a6d14c6298409f8351051a0cbc1ae88c90a2a201c02583a9061e1cca01ac66902860eec4ea80c3091e183c8eb803502aa14bc9c64131a49a02cc2cb82c714d6297c530830f08fe276c532852f02620c6c4688c2b14ce14546e14131806208f4530847f0b2e49340598a6d155a0b1c9b78a6b13b6299452f830f070a0abc1148a5d053e04c412a833506f6192417883c907de096404d80bb01aa0f7441285d1117a17dc61342f180622974297823d14c211fc9268a5f04520e2c2da851514ce0bc46688125237609ec347924507890bc624d80df01c224bc0958d3b05e10e2e2978385006221bc43888bd1162269466186730d6646ec03b89b9029228d21bdc423070a494c45788b7117222f48d8882b1092269421c85b50ce60fdc5ae91ba84ab14bc018823d0452203412a8649202a37ec03b817d036e0736922899e826300c411e8a6108fe165c92680b3155a0b1c9b78a6b13b629942978a5f055e08a41bd8337066a0734041808519a2037c497878b146a04ac25d849f026205a4533437b8a5e00c411e8229101a09543249195202a095c6fd80bb00ee1c5c0ec814918ce175212ac42324a622bc45b88b9236220ac424843912de16d41fb809b12ba035c12a42c7806208f4926936f0e6600c411e822906e60c84037892d101a0b1a194c4850a2e47bc1e5832910e235bc255879884cb12148f783cb04c90b1e9268a5f14ba2984532830d0a2e0f2c3d0852b21d108f633481430776030c3c640b3a49a165c018866706f61cec35f91af0a92152c8f685f30cda11544db8cad0e6e0cac11680370c6e1a7434a84770ce61894163823d09860e2c3a588c5118e1ddc42485b50a1e25340598aa10bde2ac2261ca9d156a2a9c1e5828d216508f653d8a85047a0cbc4da42c78b2e26dc53f8aaf15522de454f40c78a2e031a13ccadb15c2254435c8279116a2b743f082c7151e2b4a1d6c0b104520eb40b080cd122e020c8019170898329941538a60897714543fb42a78b2e0a9a1b0c3610f8d12961c9930888d715cc2f344438ad62dda219c35718b10bce1ab82f2882b143c20a43bb90d21f921dcc7670b910eb605d86fa86df1b94544435991962dd2196c2350061012e157804a86570dec90f4199833224aa11fc59f0ced08f6540851714f9081e08c8cd0839b063c0c68153029228d46cf40c792162682049c093047e08f42614093a0660eb48654031a49a00c202ecc4110dd00c60498ac10126073401880c7162231dc4fd403180ba00c410383b901260cac585420780ba0734049802f040e0cac1968b19116a1f84216848515ce110c287851517b6053c328902d1762026c5f9811f07922e12196c59516190cae0e68207163222e442488b71056193c1dd842c84832b9c58686b90a223caa103c0c701262c42063c05d233e026c97f81332566073404980c71615073604980311611047e1af81cb0399024e04989f30126047c566820700622b142b5802f157a0174216848507722b1c56186b912a2276c1e588b50a764692103c093023e2b3402e802f157a00c456282071002209c45889510bbe2b1c359814f205a26ec03b420781262b242ca8093023e2b3402e802f157a0d5c0188ac50ad610b4242851513b616d4563886f10e2053c328902d117a22c455f8569138a0bcc2a989cd260e4d4a08fc05d012600c456292b325fe467c56381330136031e194842c8127031c0498207023e0cac0d98a0726ae193c45a88b711761f843e688070a560d649ac82f3061e2c144fc813312a5031e049811f0656017497f919f0266026c1b780c717720e141ac935903960c3c1d488010f921f7c196824086df4bfc0ba8342865700bc171c1b313ed047e017805d0062024c10382e3094a14ac2b58359085a0cac004808302da24f41ed8187031a04cc183831b03a6047c5978afd0c9e12ea08fc56b0796) (ReplayFast.packedGroup 6 0x142c2d485b10b660e9c0d883a5073e038c02d873318be066c52c8225053e298424b83cb07ca04d433981430dae1d443a783350a9246bc39e86490d661edc94941b58e8600cc3958763119a1ed42f083bd11f2142c02a80ed036a16a40718ac115ce2c2c58380a522c6440c471403380aa01f4019803500aa00cc588894b00aa137c2d98269160e0f94121426981de123c0eb884c848703bc56a8ac1044a297c1b4848f26be213419082690dd218dc33f874f0e321a4c38985490aaa19243598d6d0486026c2af897f08b509a61f58af715aa07bc30441a1872e068206dca6f03962a1a019c033072e4b3406d81a1875603561188c3e8067015403e80db00aa12e412e8973155a2c2458885cb0e3a01542978b070a2a00cc0998ad515ee0e1c14f8a5f0322137c58383e504d21e8c3ee81a1013601dc85b80d5061643c206ac133060e05f4161820d1d3101de7bd91cb00e60472019c5b115ee2b5402a8a5f0a5e077c18580d515ee0c2c56a81df0b620e1c14f871d032214bc26f8b0707ca09a413280770fba20940cf803281ab4a8482f40779f42393c7c14033884611ec297843f01aa192439683c9132e0b1403b870b006509a61f291b109ba17bc135895c84cb42dc727904c81b7015403e8055155a297c5848b111616064438e851108f6108c62088251082036c216425d95ce1d7c579407d8ebe30da02ac07d09be16a402a885f04ab4acc167405580fa4acc02a84df0649091e1ab919f25fe026c0998c7080ab01f402a91f30b1e13ec28d864926321acc120d2ff0266467c04d93030a6a4d7c11f824111962bac5418abc84834bfc099919f0136091c12092d515a5091e56289d9157d0906187835725fe04cc8cf809b059108fe5738ac125aa2bda0dfc6b90c9e25c20cac71d0d723c9a03ed24d00fa1d620aac6b911c901f603e848f0b1a030442f846311560eec05c815483271ba469f415595ce2c1c560847f154502e63af85b302ca0edc566407d80aa01f48e081a70a5e19440a793150cde04fc19a80af017248bc2a9849f0ea633540128083031e1c142d8936480fb01f43af805509be0e7c1d383a5085a2b841f2815516060c6c5b383eb212905565938b2f0796125c1f284df1362064c5668141017e237408e815507b642bc5cf90a483272c9c59783cb092e0f9426f89b109ae089409a81550136238c414882f10421f4420e841f042a262a0aac67325c22bcc14f81430dae1d44453874e82874d4442988550eee1fbc4ae826d05dd04d624b83e50b2a17bc41a88390eea1f64205933909dd01f642f8bd700fa2c4206dc49707962044949407d833a03b40da87af0b6616c438e885f00aa2b545848595084601f48e081a70a5e4c5409f82cb066a026c24a864f1f4e194456a8af719aa077c68e407d960e1c74584892309be2c2c24b83cb00fa090425b918106ea0534190937b0d661cb42a482d902a60cfc6c18c3b1b2901f61e5849707ca108c2ca8841108e46c441e882312ba064c0ca841f01b601f43b44131810618e49b24055826204d41be84530d06091c02a861f0d36045c8cf413582621a0c98385490aaa050c8c0855308a61b5c09a875f09ae137c966813f13622bcc5978b27163a2c0c24b83e507960c2414f935110a6215441187ef083a107c10482ee82a7108c62088251459050e060848f0e7e499422d929d0d3104d609893070a9246046348553071e03bc09f813515cd04fe2b49314826b2f5c26f842d16222c245608b0b06c61ae41e5864f0e6a480c120413183d20e3c3ac412b892e108c2ca871f0fea20cc42784970a2217bc1f2874526a1035e5468a78816704fc09888c8813306240c6808302550206926800480bb156c2a686af2719015e1b982b2800b00c402e823d04aa2c2423d842316fa2c4c38f87371622165c059856f03222c1c0028b0b13b609941948ca115cd0016018805d047a09544968ae7094e2c1c584847b08461cdc5888b7d1626248c2cb8261016615bc19680ed010216d428a8b0d11a22bdc1c48099118220cc11f874b0e9219cc33a86d70db6035c185800500ae1f6c14d90c6800b2bdc1b4842316261c7c491856f033a06447d7928b115e22dc0cf8135107a20ac4b78499000a193443240d788f6108c018823d045202cc06b86b302860f241f7880d04d20cd432489ab2375050e24d852f00ee134c0a981490a9228d46028c4e81af14bc05983690ade00c47d788b5116e22e43f0882b0ef2050c06b86490d2225bc38c819f060e4a2a0a1c09b017602c408d81550341035e114825b04b20cd40e491bb0882483c0708119060e20b204cc52f01660da401882290ade1e9441388b11f5e25a43598649137202641e483ef23c2035204cc52f00ee4bac0998149034228d404d809904dd0206018805d047a09544968ae7094e2c1c584847b01661cdc588836908462df4589871f1246165c130856f033a0644196886f10e222f48d8883d116208fc7d789690d661a8c35b864b10ca173c0408005917a2c4c38f8af7181a0a7c1c4876f09ba00140df40818a5e0c6c5f7405d8062020402e80cf8cd2050c247860f077612e427a405d8062020405980cf09721564025859711f215bc0c881b116122c445838b0b0e3a108c02e844a819f020401888f904aa2c445738b07054e2c2c29f852f161a14541f2913d1ef6)) (q (ReplayFast.packedGroup 6 0x35e9268759001f04b4007807d01ae06cc28589f681af035c096c00f249a27ec03e8ae7025a4c1c2a481af2302297a096d24d00fa2b9c02584b91616003c0f4812d16124b8404d823f847e209416e423fa36227ec47d801d160d04b6926807d15ce49340078aba81534c6442186b3015101f692681e9055e003c123851b23e6122c97f919f022a14740478649012204cc04d825d036601f43409359047e0e4c8c3407d84ba06cc0f48247233e026c97f800f091602448f986492632146c959837d0e4649340cb807d02661acc2d985ab0b62003c585812d17cd097603e8255a49a003c52a412d825a272c46d84972585091e926807d0eb1090e8d891650a8a2d1a120c3e51fd107a60078bc083ab0c6c0dd8b4a837f0c6c0dd8718836b072c50841b181b2323203ed24d00f9066e06c828e80fb066c03e800f11fe23e42f083bd012627ec5e88c39056e2f9c14a91f306be0894051864913ae2e720cdc1b300fa003c47f88f90a6a024c15b89f918724c64359824683330364112828b11ae09ca0aac3cb02a9054e1f5921d0bba24ca06dc6eb1a9501f6157800f00fa1bd498b86eb0a5626bc06387112082066a063c7910cf60c9c2d286390cba031a03ec2af001e01f406d85cb259a476c6be86ed06362d9c095867b0aa6152461c855122de499406a842d0f760fac38482b7052a072c7f48fef07f23f9a06dc07d01ae16c400785a3055e30e457b8b110b1a45bc06a830b056e072c21680db08a648744fd807f07ca405c7fe81831c99036e00782b703960d8c049829519d604d203ec00f01b601f461c4131861621ca06dc00f0b4616a49668b6701b610b424983eb001e039c06b89fb11f64b9206bc00f01ad04ae8ed867b16ce0c6c3768395259a224417e86390c39036e00781db0ebe135a03ec00f00fa2bdc06bc75f0366281a03ec00f00fa2df41cb93070a9230cc61f40d5a45e3fec0d240b992322ff447b407d8b52003c2d980b906164d8c03e40b98b52003c04985b303be0abc06b936301aa07bc31b80b881af0a5406a81ef0ce2265a06ac493209502e61bc91c103de309497a85dd0ba2152436a916b03021c42049c9f503662b5203ec493212d016e4cc88a30d820b4a007d24d001d01561e588251082238c8d584bc801f01f4098800f0eba035402a80b903d2147c53b40558262035439b83b5001e1d7403e80b908b207a429582af03622ad45578a7901ae2a9c4be82930796054a007c00f0332015406a87d70a3e1cca02ac13101aa1cdc1da81990172116402d88d10a560abc1af80db01263f4c0e987d50012198402a8bc7175604ac5e44093961606d45d589650396145c04941b586be04ac58440db81b622947e98c1303a61f540048a930cc206da06dca9501b62a5c54985170796024a0ccc13103d20352049d00b0c020b3404941539fda2074854414386be06fa098c1310eba01f405c89cb189a09c43ac4131817214ac007804b01aa04c427e866709f619b435f854b0a920cac1168037085618dc4a68694826301f405c89cb01aa09c4007804b0e662b54560807d0172272c06a82710a560b1c2e38af706be08942d88c4d050e077c1858d1d056104ae0e5812a81ab01f43ac40b980fa003c05c85a904aa1f5a05cc83f175e1d7460b407d80fa0e5c06a8477001e4c5c47f80ef260e15242a98b7d167e003c5f28bd316aa193c0078bcb17a62f941aa87d7027e46045ed80b90796099c449407d80fa003c025814302622bba0a1c07d001e012c12e40b997321d7c5d3407d801e02e403e87d702630c9c141833f066a0dbc1f086ad12cd01f605c807d0172003c0258131006a123c2d9884c8263003c05c87d70b6216a4071853f0b2e16944a58b1118be297c21181390322065424a80c6817302e498c91f30a3649a43598649048102e600780b90f7e2daa05cc00f009604c4247803509924d0c19a80b905062c32098c1310b62003c025875f15c22c0c59a852b0dd60c9c1418143027a07bc19a88ab03be4c9456681cb1fb104c62d8800f009604c4455854b0a92031c58641318e4a2c3429585a50dd60c9c3c882830cf60cd49928143027a141c4d781990352128401b813102ad050e14183350b4a05a40b681570352152c06340218aa6008209ac2870396089438e8387053e0c2c96c872d2371003e926800e82570a7c18583328067034c01940d5a59a03540ae405584ee304c0db40338d321a7400bc67b138d003e007814319761b4c02a8033002e04ac3ae871f032216b432489b70b5216cc071842d02a62c2a095c1b1195a32ec3698be117b22d6428880a506420ddc5e786d70269005e0a1800f0da6015465d89b709be005c3ae8a95152e0c841bb937b15260f2c90e87730255005e02a803314d9003e007875d00660154626400f802e14bc0a1858709f6137c01982ff001e4ef445486c9203a127447586d10caa154c32f872322da0cec2ad83af0c6e066e2d8824c802f050c0cd858b0cca1ce422a848f00aa19ac0ea81b5129e16545528017092e064435985b30e6604e42ba884110961eb48b0809b08ba117c2688421198a20f200bcb9716a6005c5e441b5950e2ae4506419b80aa253c01985a9033606445898c5f01c604ac216419b80aa297a0a1c0330eb104d624b83e511c6470c9a84033836a00cc1de80550bc226dc29a88f911fe) (q (ReplayFast.packedGroup 6 0x1459c8005012200bc03e851b263247cc359864915962c04592935909ee028c57c811e8123003c26f804587264c648f981150d8e195434081e70c6e1bc40ea85e5113a18c2017c737001f0114982800f15a24934049802f008a4c140078091015245bc573889b15d502a60488093005e0114982800f01521d6c4b58abc81534c142988b4518522e8c5ca4093808a23a4007930515e900be9268045260a003c57988e9260a00ba048c045260a003c4fb4045800a2b7c926804480ab33cc3984045800a003c022801d00fa0534190803116024a8462a80e7036101169678005001e00741ba814d02b224a41d186b30072011402a846300622c9444d8b3a80ab00145198a5314960d743ad85730d4e1cc2022c375029a0c6c15088a1032e20249708463008900e60028b38803b0014578400f801e024400e853111d227042e180e70aa6123409f87470072024c3ad805515b62b5c60d8ad881272cc458f897b01262ca202ac00f0122007429885c3091a00e4474805501ae20dc4b58ac480ab003c048801d11d227042a985310b86123409f80390b060de48b5813300aa2c840548b1480ab26f402a40a9892e144c3c0405585220abc41b8150807327042a9813f0e8e23a42988a01015227f460d89fe803b0014048800f06c61c7426f8c6515be2814148801d0b12053c29780390eb62cec2e58b01053e0c248e08acb044a2c6c07380d907ca120412181990f2619cc0d38113066a0f4c1118f508073001400e852f029e2b7c0488a050522003c1b1871d23822b2c112886b164a2c6c01c8b3b08262c0418d8249016e4c5201cc005140a0a442e58b0105e6036412187fe803b001456f8091140a0a4400782af165a1ae400e8acb044a3534592858d01ce036406a84f71e510076002800f012228140ce875b16762cb42b986b9092e2b7c38e837922de2c9402a8b01003a039c2cd80d9084611f40ef81af0fba20944578a8f0866224c09985f122d6068c2a4809b184a238c21d80391e8106be3e9883d06621aaa00ec005092e06cc58d88412362036400e4055800a04ac0d7850f2362015458d41b3800a143c25b83cb163506be8ed8d7d0ce6164c23a419d800a2cb456f829118ca316a06bcacf10d62ca205bc18f031201a405b40a98a621d6c2e18a4f091a039c4e18a490e8e024c5204091a49a024429889c10b86154c246813f0e8e039c4fd8b0716122c2c47d8092812349340184081800a15cc24b850f032a2f342178760801f0204570800f000a2b7c040c0810122035c29889c10b862c742a980e701b2123409f8b2701522cba06bc091140d02a63a380938796144c7ac40918102003e007839b055e23a4017d19f25fe47cc119802e8103001459c800f00fa001428e851b15962c948f980a30c924c6c3e787fd256630c4596407d800a2812007d24d001e2214002800f0a362fa2007c00f16221d0c157858f06fa467c97f8031254e3074048802fa3e6195498c85ff06fa1c8c0cb8531022a1afc31b81bf005d00c60028b0e805f3db49cf400f800a00bc007885f162e221460c400f800a003c28d802fa49a001400791f30c921474959919f013600bc4748a3717c22f645ac847d084615c41af843f13d60f42017c00517aa28cc5bf8bdd16ae11f4211857106be0a2c11289ee801f2fa44748bec800b01f41cd800f0b520204234809300fa06cc007808100621bd4501859507360f3c00291c122de28045f38a09005e281c05489f7040627e44e28927118d02a603e839b001e00c40d980810dea280c8b791c1005e281c5008511035d024e03e81b3001e020401886f5140616541cd80050b5211a40498a09238245bc9be8a0112da2f9a03ed24d00fa003c040819d187101f6926800f0102035c2d4807d135a27b203ec00f01021cac01886f50b4616542b68005238245bc0548b0b161214440de848900f906f6007808113f502a60078081006245bc05481bd161220dc04941bd800a2c4a054c00f006245bc8e080810e561bd42d185950ada001451b8a31145e25b450b407d815216d403e886f117a2fe206bc22f01ae493454d40d7a49a003c018822f01ae1cdc53d40d7801e00c411f80d703d21664241862f0a6e06f211fc0d701da1bd446d822f0a221b7c5df422f805e493458840d7a49a035c007808113d9035e01780d7140d07a60028a6d000a00bc9268bec825b034c01b86390d2d01f61148379032e4b3c573814d062622840148a388097053c97b82490a5e23bc696877c805f003c28e8030800b003c2d4807d000a00bc025887f025a4b84234404b801e0014017837300fa16a4025808108d245bc0d3930325c2026c5f3893903d206cc11f8b0a83d330042ca800f0b5228045038511092e1c74221842310de20f42498dda800b003c040800500fa0b8c57340a98b2a003c1174005815201f400785a9000a11a20edca0701b22b82054c0d7001e02a48e08030815307a4054807d001e236c0d98031140223e48b78511140e06be48e8be68153035c00781af00fa236c2ca800f006245bc8e08bd103b62c2c2888497134216d458880a910e107a600781af8dea00c2096c229072e1a0c6f940d7801e020203ec00f24ea00c2007c0d700fa04b400781e90eba4c0c0d78a6c83d301f406b812d249a4c0c991407d801e493403e8af50eba2b9a096c00f04a9) (ReplayFast.packedGroup 6 0x1da05cc0cd024d02de33289a9130e20c464f40a9808e01f2030c04725fe003c473852b0b1e23f428d8005001e239c48a852b26524c641a1870b02fa124c0308a3c808f003c473852b008e00145878025801e239c29580470049012e002804a804b001400788e7004a169498b8d7d01ce26cc56f819b1601009600280b7004a003c4739349003a2ce45658b3b052e1d6c1878303165a320c35988d101522c0205bc00f11ce245497f852b26320d0c28d86bf021a05f43858493015b0184216408f800a1aea030c5e9082a0184616840d2239018620c9382805f001426c4025a49a003c473852b008e003c473802f00c223748b783790a56009403e82eb232a02d404784930ac9023e002800f11ce245c0c68493191e37fc01882991e8a03f484b4025801e239c0178061045223748b78379034e14ac047851d004a034c099814502ea05f405c8d05027a477c0d488ef016e0f6c249827f015a10b420a868b12f1034e46e837922d6068c492813c804b003c473802f011e147446e806104520de40d3852b123e009405a8611034604f40998173017246542ae81070d22048205cc005144228cc515830901a500962958917004a34140c683e90f79023e5be802e80c3237429583790de605bc3c1813d016a06a2017c00f11ce14ac01780478b420422017c00f11ce011c37986eb07320bac377844711ba45bc1bc81a70a56039c4848917005e1c1405c808f00c245ac0d181870a9214144aa856481730de40cb8015055a326c34484930d2500be002800f11ce245c0c481331bfe00ba023c0e7001e239c46e852b1212245c09e9179001e239c46e8909122e3414295813d04960de48b5804700da14740c6830711a2069c8b78133017200be0698031000a2cec59c875b005d034e0028a21146629445298a2b1496032e3ad846a8173003c473852b11ba242448b824b06f204f48b580471a0a0fa40cb85a5004612843a980c70e22070c48140b782da01cc682408f86f2065c0a58145008e1584486406186f2152c25181ab06a5012e8ff8b3a808f052c0a28974808b2da401b402f800a2b7c59288371675003e007802f25be011401792e108c64e146f78321001e1b2c0a680ca808b0014022802f0642003c3659305029a065c644804725c2460467a854f009601841ae82991602315459d875b10f50186002802f260a2c3a025c229072e057c6408562808f0014017930514090116022802f260a00e2022d303005f003c1c7802f0a622e8c01788e9008a012c047806113ee2bcc57a875b008d018601788e90a62011400784df06f201848e08c2b016e02e457a8af315ca1d6c1ae8299113102e65118a25143e28743ad83e50a2644f2047c00f0e6e023a025c04515cd011e5798abd18ee2baa022c00f071e00bc4748531001e27042e185530b26123409f87470096011404780b9008e035421680d716622b1c57e80d31641035e4af84970d7215cc28980d9061e4d643ad831681ab170c23b8b3d085a2cbc38f84970a262b3459384230796028c2b88d890f31011e503842d008e293c5218a111452034e3ad8c42808f137c61584970a26035c50a8047149102e6025808f008a00bc4e085530a62170c246813f0e8e160c47484df0636024406a80b901a6044c5988ac71b922c82089c497085a144c9ac80d9070a1d6c181850d0f01036656780471651034e597842d0a262b341db93be817302e40698a4f036a1d6c187900481a7125c216851301a6011c52480d787ca1d6c89e40d3941e28541e5875b061e43b2047c02f1382154c29885c3091a04fc3a3800f23e60454998919f011e1a446f78627010e03260db842c808b012c01789c10aa614c42e1848d027e01145888b0715822c2c5848513092e011e2b98154808b012c01789c10aa614c42e1848d027e1d1c474800f09be4c6402291f3022a4bfc998919f008e023c35f8691028a37bc4f1862702e2021c47581b709d6072c5a8404b805e27042a985310b86123409f87470b0623a400784df06f201848b58c2b026602dc064895f0096034c3ad80d701b20a6420940d995fa0c3c14c830281af1d6c4a189f908d62802069ca0916522cc458f83cb0a260a64854404b801e14c426f8c2b0e6e08d44e085530b86123409f87470172012c58e82990a26332205cca3f149a02e452340c9960e2c2c58480b98796144c1f2910c816f0e4c18d816b12ee0632049c6e71235012e59792a7158d00be00e800f071e0014007802f0062012c049875b00fa02dc59d80050d064c1c2298919159615242aa8dff26b213dc37180c9164a0a7406980b9007618e43058b1b165a144c1f28ffd0e0e405a064cbbb13d6356a05bc005012600c4017875b001e2df459d4093800a012c018802f06c6003c03e80930192308c5808acb06120a5c18180a910f62cb43598b3b029e14bc4518553260d024e05b800506c62df459d8b01164a15dc02a91c12455012e0028031005e003c025875b259a2cea025c0050636003c018802f06c6137c96693490096032459d935909ee1674187830307522cb43ff852f09b622f48008d5509c21b5c7fe932d2395012e0078031005e01f405b8005259a4d240258b25165a15dc18786b90125012e11483790726012a05bc005159631dc59240a986c60ea418b8539046d024e14c831681230fac3108152805f))))) (q (q (q (ReplayFast.packedGroup 6 0x4060188109051a040208ac559009504061908109139626cc63081b281f3376408440f78a061c6205bc6590cf61a62027c527128a008639580610b0214c405b804f0c6e1c1438587fb0e7a1a4408080210b75039e1f585dd0bb60a12027c0b706461cac03085810a624a9407c80f705fe45e446d800f01ce1a543958061254e170c31f842d26b2013a05bc0b70e56045403085810a624a9495380f901ee205417f9179061a1a9438d87190d8e487447583d9249a236c007842d036e0bbc409827f255e0f9a186c72b00c214c42c085bf0aaa170c07b86390c6e1a442c0830c816f1cac0308531277a123405b8788861b1fec8d786bf067224fa142d1cb002600544f24115822a0a1432a865f061a14c40df430d822a160414286910c6e040429985530b8104561b881d1061a045431b800f1076236a186c1d108d10a168f9830f01ee1a5431b86390b021fec8d786bf0e120ce401b8647047715542df40f78e56018407b9240846b0a1421640f78e560184298868d23e61cac030848d09224a9c07b82350b0222a418b86c707b2219c186868f04760bbe14a804e847745e48154235846a29c2027c2ef009e08ea18bc68d23e61fec187c1d10ded0c363638860860718dc378868103ce18c217fc6c90a5a22a444693c50c0e170a178c3dd095a0f6a177c3e304760fdc20190aa85db03f48b0811285d749e408642e38a52061a16ecff10e5a3fd216ac35d06ce06620bac175035a08ca051c0ed014506560d781ad032909ee086827a833730d40e0896280c300e492681d108d24c0c03040a393a2028c0cd42d3989200ca167c7bd0c7505be0a6816f11e10b2e31387bc858f436c09e422f810608ba13ad1c72391047e08f885a83a7074c9178041024d097613a81f2808f03b402389ac82d703b497080468147028c12e80a502d5028e051809f032908d611a82c71222027c54f42c9902e0f1c0269176858f274448842c58c6a16fa161c6370c72047a047c08f03310ae6051864f192621d2104c20920e607ec80c4209842a08247ea42b78a963b2a158c4e109c63f2a142c2b107860a141ff415b8f723ce400a8009031a061c190815a85630f0c158840d07ea3a6a158ce8f0802443a157c89f20561aa2156c083010a046c08c83fb16e50a9e62886868537160c007829a825304a49e68e76825304a4208840521490a9692782a5216e106c85c42a5880a101c864429d8c02251a122cccf048a497a05ac0b5122e23c214dd17914050a461a5802905a902060ea859d0a5e020411941438ae6050a10fc2a125c205343b38375043d0a3e0ac81df0481095e25192ed130a0cdc12b40d98236128c042808325da261419b80d904b50266292809885170cdc674422f82ee1f8a0aac155079608ba121c30d048509e6297823284ef1b8c3618c49054a1c4c19a85f884e723b41f54005800a0ae20e8c00503a109c60028c5480b3001402c426f800a37fa136c005269109ae002929084d300146114265800a2d0a131c005180d09760028a4484ab001428c4249800a302a123c0051721090e0028bbc848300145d9423f800a2f1211bc00517fd08ce0028bdc845f00146074227800a3042112c00516dd080e0028b3283d3001455b41e1800a300a0eac00517c506f60028c14836b001459241b3800a2c020d8c00517d106be0028bd4835700145a641a9800a2e920d0c005173506760028aca833700145b24199800a2d5a0cbc005153106560028aaa832300145454175800a2aca0b5c00513e1057e0028b8a82b300145bf4155800a2fea0a9c00517d505460028b3a828b00146044135941229b40d68b12820724c408141318b064604023412b875a4652090c1c1069e0a0208fc7270e5200da086c3350ed904260028ade81df001403b8b0e8103125c35c81390322143c0408c4680ef001495281d1167200149528af1000a4a945348005254a2ccc952808d023e03bc00292a5023e172c611852f0af64a4438e8b010b36108c184829f02422df456f842d08f20f9414681df021a0424132882500ed048600285cb18460d7438e8acb0c9e029409081a115bd048614492da81df00142e5852f01c621a407786d115962b7c098899a823f0014952811f165a0014948800516661ae409c849702420014580859b06d6151a090c1390af635f409585930a1e108c0ca411fa54a001459680e301de21a409080051bfe047c098c00525220d741e08adf026a2c02090c48f01de0c6c376839516ce00cc60f8c6d2429023600292a503a2023459c411f805e0d82089c005165903f60028a68816700140e88b3881130224216408d800a4a9459d92a5011a1d6c00e8005254a038c59980b3006a0eec56f802f078210b461582930481023607e92a5011901de0898e4f00ee396c04d84110875044e73990490822478c4cb410d9ef62f0c8244109853e1fa441e813109d20bb2046c00503a22ce4002871d269215e41ad819103a204245998af112762cec0258b010b3a108c36e8c4306120a7c209879d0d9a015446088c3118a1ad435b88b10fea1f0c3f6877712d2139c177864b04c607844318227011a11cc23c8b1a82130014578800503a2012c59d8b3306362c6c1f2830f01662b7c61590f481fb00149528a6881cf0f4c8e58f7b2696061a06cc11b2049035e3d880bc81ab01cc8f840d38136) (ReplayFast.packedGroup 6 0x391c0c1817f247e3f947b981a51fea0b6c04f82bf032107a667681a91fce03fc222844d0bae13cc72780791a4606a47f380ff008601b40d5c48f010d06a629580791fde29d47238b491ef63fa207fc0791fde03fc72381a91fce2d247f4852b1ef506a607f8e470a5e1dfa07fc0791fde109453a8fe91fce14bc29587aa80f314c407f8e4700f212cc7f3870f1fca3fe41d983a5035e02d413c4079835201e47f4848f0a56008444485a283531c3c07f8e4700f23fa40b288811fce48fc7fa87f11ee606547f282db057e149444481a8813f3f947b98ff505b60afc0d5809f091e01f207fc5310496059403c8fe919723f9c7d68edf0fe23dcc0cf80ff00fa123c7f58525205a22240f4424b80f20a0c7f4423b801249c203cc0790c42262203cc4f91f52188438787030e123fe47f28ff705d201e47f9868b05ba018203cc6730e8a09cc11f830100f24ea2117c7090bf106b61cd817d140206b408941f782fa2804089924d161606b60d6813114c905f69528112814b02945c18108827b089c3ad8232827304348dd41358682409408640a186460282066c13d22f1032e02182f0815f45e42a5813d21b6007a050c1f7019a02bc023818302fa08bc0368087008600f411d828f049a066c05a824b10ba236c183802524b60c6c190813502723b6c05089fb140e27e406589f6827304e414d81ad15cd09360fb822f00da021c02381830afa4f0c4c1423b83ee08bc0368087008e060c11d857d1306126c7bd423b808e02bc0fb818302ee0334117823b14ca217446d82c722f108ee532806d010e00f402189e7049a298a117c1f7019a02bc0238177030605f411d8103045e1dfc1568a650556279c52f8a63053202d485442ab85562992156c28f033602d415680a11e120aae42e82aa855b0a6c7b88f9d1f32138c155c25711b50a6e09c832113ed066e0cd8a00851f27fc0d68b0884eb3e7c0cf8f0a84af1684282854b0b7d093605a8f0901e2464c7ac424ba01e3c22117c047030605f42be822f27861352117c0470afa03340c1817d00864f0c117424184fe0a5211dc1830b86011a117c57d23e9083e8189019086a4032103c54d047507de9528046833706b45854197a15642e421a90c881b342a45ad90a4819b060c5d18046815f011c066817d0b0645ac19b88b30306046c05782b7045d03360238131053501761a0833505d5011e18d801586460054023807d010605dc15a814100ba0c8403b8025010a1ecc06680d91a0a1c1437786e5032e174c2ae833503360c7c34a8c35040e1a220cdc1c304b1065e0ec842b0cb2096206cc2b5008e01f404180cd030605dc0a0805d064201dc17080851036436c3de824b0ba20ab40ec824d1326096426680ad01b221a48c440d9a0d242ac0fb900c802b060c023807d010605dc15a814100ba0c8403b81d1010a05f4976894101b20cfc1a381971036282c86d82750ba204f400a81d90246095c4a28457119d065e0be804700fa0ad40a0805d064201dc0bb80d90106021468286ef032e3cf42b241979282070c12b4067a09a412421a904680bb011c03e82b504820504041808502ee060c1838321034201745e180ef02b20a3c012838702a6167c33c84b50dae1424167881b0ff21744828908703b2083c7ef405d86420684023807d056a05040cb81d11622020c0428177030605f41838869035e0a5c15c805d00ce04ac0cd82ab2501019e114817702fa0ab40338206857306bc114824104660f6c09c9209016a0cd41038f9a856b00c4190804700fa304c0e8802f033a0a4c7fc804b004a3dec10182b191123fa2023c3230642011a152c41108590a76207842c80ff01fc216429788f210b2148c40d08590a16202842c85071004216426b87fa10b2134c41b085905ae20c842c81f305ac07c410185420402132c2cd053901de1cd8076826303b409841cb80121ac20dbc33d052106562fd920082530e5c61f40db8bf6150a063c42d02523fac1524025804a2fd429386eb22f2028c8c5813c815b10242164025832a02b403e8559072200944d640ada62e06dc29f852b0ab21bac1938869018e1e4414180db0e220cd41a082cf1bf6198c3468d1f015906de2ac83910a56272c37c826f032a05d40db826506b2072c15a852b0dd60c9c06382cf0e2227a469141b7832a14ac37c86eb064e031c38c8711059e27a49b64195872200c20bac293051a09920b7c8db25d2168a013c02709c613847e0416b85623f24276915a829b3ef401384e5217d03e67e3913909ca4502051c5a1058900d692680ed014600c40ce82970069028e4968321033a03b421680a301a24dec07c819502ea121c1e584931e0d03e60da80f902260ae4030412b819a28d4091401580360054075411580520fbc27a84451b21006600c89ca82030c5416b40d3885a0f141f7899c818b424c05ac3cb085902a605486f6806b00d4231800f040605bc981803906ce06d432791810ace00c408a826904e24a6201ac19d249a00d40a681b70ece080c03e816b018a02d201ac19d249a00c41b980fd06b600d423481d110fe00e4037826d009605442bd81b304e221ec94c82030c9214ac0954035a49a00c407e826b033a0e6c23481d1007204042bd82030b36074401c871d006a06d4496842d0186108c08983cb07ca11e424b90a501a61e620dbc767001d)) (q (ReplayFast.packedGroup 6 0x143c4b0805f0062044c0ba81290d0608c447b41138a1e031614383a5053500ce01180cf060a017c00b848f26f600c401981cb048500ce01280610e56017400b848f0286008c067937b060a00cc0ea81a511124392019c11300660094030872b00ba005c24781430046033c9bd82b5018a1a0c1cb8441260e114c2a9870326ba2dcc044414387d640ac9d98934822700cc01180cf002e123c9bd805d004a05e41f6814302260ad406284530e060222062c889044a09240af81e1051203120a1c023019e0c14018411387420e9408340338046033c1828031006644041d3909880670e841d290d2802f008c02e8033019e09dc34c869d0cfe005a019c03300460c4402fc3b9032d00ce067802300ba4be413b809100be0cfc6f580330c02044a019c0330cfe286202fc02325f2033c048819305a6180408992e12302017c2a4931d0eaa1d4c36783be82270174018817501c6044c05a8297214d033e1908022812304a4321815c8047033c42f8031004a0174030872b02fa0674101801d11120ac40d98309053e024401782930046050c1dd81b48123024415ad0f5074e0532158c02504062224030872b06364b34048810905120532067c025249a03ba02ec05d249a009406780ef0642038c13282ad839600c2127c0b703eb2e3c4b141cb822602d405587f280bb093c0128379017e1d9c4558141039627540d18549024e047444e826500ba06040fa87550e9e043437186e9038507d634781f51a31017609380c900ba1a3c3aa424f9afa093c2a488ab032d09ce4448202829b42541d290c0806b01f4231800f122600d2013c0270299097e12f8272855744bc8a48cb91d8d0a6e85990c1086a434a14cd0ad217610d48654291800a0a4415e8e6f19724252148d0bd197239ea145d0cf217a10d48584287a126425421a909884f73d347a384351e9109ce139911881e703cc85b4279939e48720cdc19b14c909ce89a8cb91d4d097e12f888105063a4212fd11105223a7206ac69b01aa08d20d5c543099e17440d58013239109361ae875b0bf9092e7568283227507ee7d98e4103f63ee211fd15305223ada119c46f14ea3a9a10dc21b04662d6c2128eac84673a74134913a843b4764388888d0baa150a10dceb722ae0a1489f420583d23ab4748829d1d6d07a60f4911f04d244920f4ca75054a455a0f1c1e31d3a3ab421a8e9083c7078c88f82852221078e1528cb9227506ae2e983d7085100b601690a921860a4473b40f78a92152c07b41a999723a1a0d2c233016a06ba0ccc17502b20a1c0cc4197804a4b340eb80ef08d105260e8807c80b7126c295848f017a052402d4107a166430465c8e7c81f742f485d872d218103ce73b8cb92151036614284351ce102b60cb80d916920a7485b40458386011203cc0ed26b1019603c924d015a03b4079810b01f604149b08107091a06940328e05255e06a40888e0d1e6e0a7470a41a9820a03ec0858e05091a0f742e885fb1842086a0d2d19305963b547688b5b086a3b5c2598ece820f03b47669193020d064675e829d1d29061e75d829d1d25060e6588335237504c64f1822904f504467068e0f086a384a079c079249a04c407680f311a601e42468079015a170a079c079249a04c405680ed01e600f40438ba31261043e0878f591ec22d247b4410f821e3d5414e8f62821f10d45ad8f5a81e703ec03c924d026202b407680f3021e044424689310306061c152828504d23d543dc8f5a830f3d6453a8cb91ed21ee47b041839f5a097c2e891c903063da42128f6083070a141348f6282233d94152828504d23d5c7af8f67009211944d393b281e702b47128079249a04c407681111c4612349b080d1126211841148e211b3610d419a880d1c3d03a60748f171e1e10d478540e981d23c245a48f0c81d32d6c14e8f0480f3493403c40ada49a02b2007c00f11cd02b62988078813f00f4020828a80f30a640184065821604147094015828e06240c38313002901668b091a316c100b601683df015a39c2016ce75054a429a002c0791fda0014723802d1fee01647f480231fca49144c7402d80463f940028e4700f23fb41028fcf050a4f1c7f44023800a391c03c8fed04d23fbc382807900463ea43b28ff7000a391c7f682691fde00b47f4862107be059434786910e163fcc7f88ff51ff209cc01086130c7a17b439686a10e8a278443e402d800a391c03c82851fd9008e0118fef000a391c03c8fed050a3ce47f44023800a391c03c8fed0c66348c10e82f91fca3fdc42880591fd1001603c8fed013e3fa45ad826b086a3fbc0b28fe70966123402380791fda027c7f48b5b1fde09ac0b2868f1fe63fe421a8fe70966123c246804305ee3f3c0ca8585088a03cc2eb8ced1fca00b47fb802302de00146c882e509fe3ea2011c09f0561001603c8fed013e3fa45ad8fef04d6059421a8fe7008603cc0ca84b30b0a0bdc7e7848d0d1e123c7f9861b00ca129c2228ced02de126c011825510ae03a40f182610cf2272c002402d8dae13843a282e702de14244768173005a08fa07fc5a11b21027e3de809f02ca01b403c8fed0ba218847f7829d1fce010c0d583dc813f01e47f684cd10363fba03cc0791fde06a47f3809f02ca058c0b58fe90f0a391a04fc53103523f9c07f844f08a2096476f844d00f23fbc0f48fe9084a) (q (ReplayFast.packedGroup 6 0x15cc07e86510e5e08da023c31b008e1bc434084a4808f0e4c02a80470c721a2c13e404787260154025804680ab1b9c90a404b8382180c0454047806601f4011869a805f00bc002401b806201841ae80ab02a206cc0198149009609c402a807d008e01641018083010a008c083805b003603f4295891e80b700cc0a4804b06ba01f405e812b0111006e019807d003605840b4801d01320a7c76981ac80b300cc03e802309be21ec4448f7b052643bc0ce8297047a06d202ac03104e200cc0a4804b03660544055807d004601841ae810700b631a411e80fd188a049409380e101be026c05d80b900b201dc1018373110e051c02a832124cd016648b8161003a0a7c02c81f70a561faa02dc1510066052402581b306ba06741498081075221ec40082030f4a00cc03e8023024e02f404d80c102c2007402d82ec815700c40308151021209c405540cf9f620a8c2e240c38c7218dc2de81c1084e04b205fcc6909e202fc5b140b38066052402540af852e06ba033c28703f2019a055c28d049902a693b8f4f0d3900ce9268032814b09b41c1838102124b340d9403381da00ca04ec0b5012b0a3c5314075a6964722039c269054a449a02ec1911d6900e6879819521c900d629480ae805308749e240238922493401c81d10046012c01840238052493424880d3004500a6926849100621244014805d006a042202ec07300721d6c2488150805301cc01c875b0922123c014866f1426008c02e8321015500a624881d10072012c2488023005200e424781d1004a050c1d3807300ea2d9c8ed868d0cf60c7413980fa80eb00a42478491004609840d3814f262a04fc2978335022e046c2a9818f04460d94612868f26d901ce24880b2807312440e88039092200a40ce8491249a00c40398491021201cc03a8491012a2e0c052809b262a03f2039c491249a00a4039806100ea0744247847705aa06cc01881b5013a06742bb80fd0c9e2c64211866f116a22dc45d801d0fc220ac4038309053e10fc179809b0472485c816409d8af200e40ce842320410256248848f036902260ce808185260ea440088b1163206d203ac4910052067424880610922123c23b817d036a15cc05a8b190c9e099a039c4910052067424881d108ee123c01a831900e600c401c80750c9e06d203ac1b500ea02d40d640758aee4a4c41588b700962c62039c39300ea020403a807305960e4c44b83030242174c04a4073811201cc340867d012b14bc18d84c681131a3c039c393088201d413f81e503ce01ca040c68f04fe0a040f3834706720d3444b8639023d01d606f80e102320c6c1c64073813a0e3201acb37092208c41d58022802345149a780091e9e0c540084029805201d45be80348053025403a8229249a01cc248848f0232046c023808507aa36fc054864100521e345db80810e3500a608d8dbf00e601d408c80a90c82123c1f78029039208a41ea80850922011c035807b012a03f492684770c92198c12892770aae28e40308c4506d224b40448a910e6902260718061188a18b407e924503ba22d445b87c1108a20ac044819f018608840678d330e3204f428780b51115033e8768b4921e9030e9498271034902a69058182812b31a403ac07502821244926810903a200e4039807527921744247808507ba176c035934f1106334c08d80a9139603bc49680fd06d23114023819708ee1a5438981bf0c921acc0bf8735115e22dc45e882b0112067c04a82751f1e08647c44095834a202c02e4089a582038a03ac491091e01cc92680a9248a074423b8089269e01c403a811d013602fc07e819713960c6c077818d030a24b428781330072038c0848c450d3e033c3d487a7027a20ac42280b5022610f2044c089249a124424780730152025406189cb01dd0226248924d091e01cc05492450636022204ac0bf023a206404a84f0815349148a281ed03de2f0c00485d107ba0224183810917864514064806100620a3412681510a5e008a044c089006101ce05491cf01520db4039811b026a0ec2054c491028a01cc0548153008e03bc4ac826f021204c4075904482ab08b40dd81f282a712440a2848f01c601cc08d8047139202141ee892d055905160a0807282630a3401840eb83be06ca039c49101520424248924d00e600c2069c4b9004a03ba039c491249a01cc075819701a6256407740eb892201cc92680eb01a604a625c802281d71244030828d01de09bc126802502a101ce14680a9091e124405f837909e21d9c0d1934d023a0d1c1a0822b04a609940758073018e060468c870d03720bec30c87090522091a069c49103a2123c02f40a98152046408d8130815300d434185e2806b124492680310922123c92681d1011a09c402580a9006a073406940a98642030c02f9245015100d61148691006a2522046cc6900de2344046410784da00c2067c0d30d221a3c06783ef1f5a0962067c10705560a34067405f864224b406183cd00be06e2008c2a11b7e1a4431182c3021a31b460f8010810303f40e8852b011a06bc0d8815301020682089c72d0979017e02e875b00bd033e0a9867902b102a687a81a921d9017e0aa826280bb089c05a8144806701f401980a8806b0cd480a4023a49a008c012800f08d100ce01a89ac80470184395802500ba008c00b848f019e0c149bd81430066) (ReplayFast.packedGroup 6 0x9e2039c06d1d5a133475380170c66000c039801d248a021c02d8115121d021e0b783d309ca390a039c63307de4914487406d80a601ca02bc05700d902060d5876a80af09a431980570102393c291408184d205ac02b914f0006016c08a82152065015e0b5806900e6015c27a821502c901ce00c91cb07d6174411d4069805e01a2036c63303d205ac88c912d0046014c44e889f205602047ae80a7225203d43a28a08804b168c012816e80d701ac74f8b5b1d7501ae1428269228101a602c806880c7018c1d3800680bb0174039915d14ea448a034c015006100e601e803880bf13440c7403f803a0f6201ec03d21fa10d4875403d87c62d240524039807243ca01bc09d0335007e01b81c117f90006000805300b601a4036801f0a9600c201cd0e5053a43c2000c03900d602840298087007e0624000803d1f223e3c7c9881b053a3e5201ec03d0a02439487884af03ed00f638c881b0111000602980a1010e00fc0c480010a02206c38c4001807e00f402f88d1008200e40358053002e000409d80ab015e405c7bb84af249a066a057c8d1000204ec0fc820b209102ae80381f920c9000601f803d008200e402984df000202ac14e8213200d02ae10990168003443c89c820f1f463c3c15d84af00021e5442c8254810f014c00b808680d7016c029801700a2126c4c08983010d00e602d8053002e00e44c088ac807313d40ca8053002e02ac02180a1007240647fe808700d622fa01cc0af0792014c00b80ab014200e4021808700d607f482d40af832a014c00b80ab0086084c043806b03f241ca055c043172502a614e91428027002c0098086814b43a45ad90e481472d2421a915c813f2d6c893409b80a6011a01ac3a707424c347814005806a0012014c029000902661718004812f032c002409384ae0012048c0cd0009007e00f8004811f03fc002404f809e0012046c9a70009022e10380048113028c002408585e20012041c2c900090206157800480fb27040024077901e0012038c88f000901be8bc800480cf45540024061a2be001202fc8b30009016e2d0800480b316dc00240578a420012029c527000901462be80048097123400240478b860012019c5c1000900c62df8004805f16e4002402d8b060012012c581000900762bf80048037409c00240198a5a001200bd261000900562988004800f03cc00380d92149001e07980d9054a39ca002c015006601f40118125006601f40028017005a4934003801901560a8402b83210292275464b83d9002a008c06a889d00e2017c00e4019802e04a40164017a49a001c0128018802b00149268007006601f40118015002e272c00d402d800a4934019807d0046006e05f80ee802f0054002924d006601f4011801b002e009405b8c35038e00b479f8347013e02a432980ee805b30d41274015800a4934019807d0046005400d8017016e30d40e386c503e900560168005006601f418a800703ae0a841b980230292087c15980830b4e27542c8802f002a4f2444185dd12c500be04185d905420dcc25f817302ce06dc16c8b730246025c0974015800a0c541508c9702aa00cc03e808306e60c0437886e70386096c0588147002a1bfc16c402d800e272a002c005000e49340178019939602aa002c019249a001c01780ab062a0664019807d00460014018802d019e3462016c86d062a0a847da802d045e1c0c19a8786806321b443b8031046a28ec004934e806307c47d8400580324934003802f01560c540cc803300fa008c0028031042608440258877008e39e402990b9279218a423390d6808f001c025803300fa008c02380710249012e92680070332001401881f90422006401780ab062a022c72d8047a49a001c0cc8005003200bc0558315054218dc32293c9008e1c2437e82fd00960cd4080404b80324934003802f01560c540cc8066808f0b6c0b9865a806300649268007005e02ac18a8199214602cc018402f825200669268007033200cc03e802303a600ba003d24d009600cc03e8023000e2ea400d80190d3a0c6c1c9802301861c240498c1f099629ca00cc04b006601f401180071752006c18d872f047a006433e83930292011c1618639018606ec38a82a90d86307c996825d06fe132c99d404b806601f401180071752006c18d804b18560074101888900a20a5c0da4051806601f401180dd21dd0076019807d0046075405788891b5242d400e90ef03fe41ba025c03300fa008c0038ba911a2006a023c03300fa008c003869c803300cc03e80230d32001e003803300fa008c048924d0035001e4688019006601f418c81d50636011c0f281e707261924003802307e6222400e8297009606ba00ed0b521de082c10b821902ca3a5c320913280330c6c023803300fa0c649668061029200643ad88d11c9e06f4046808f11120a4c0a64019806601f402381e70636014400c889703861854969819d03d60072028c3930046012e0e280d68033011c0f38393006601f4025801900de070c03b82a905e9006602580fd00c206d402381e503ce06b40ce92dd0526007400c83f30406180405a88892149012e019807d259a0184324831b009622bc45e80a5008e079401183b9017e4b4c3008151072600cc03e859f0e96355433986d708821ec43c18b7302ae052c028404b806601f492989690aee)))) (q (q (ReplayFast.packedGroup 5 0x14c037802f00a6004c00080c902da00fa000c0130036016c03e808d00a6005c000800502ee0ecc01e8037003e0e94018c09f2245007e00b89fa8027026c00d88d100a6005c02d86370c721a44347924d0066206c0508013011600140449251122e05cc37e801f008a010414a82db00620a1a019c05b00fa014c019870502b60222019d24d0c6e014c046805b00fa234400b8245006e06e2018c943144e0c2c50d401b91a20194037805b00c2006c018816d00a600cc01d803fa3920fc42ee85d101ee0c84027403b8036016c0298061011a031a019c05300b6018403e808d02b6031a00dc03100b6008404688d100a6005c000817307c601bc023808b012e0224928844900ca464c01986390d221bf400f828b04f60a6c00d829880670f8c0564031800a014c017c18d0642016c03e805300c2024c04880990dde01d2016c015008d00ae4e98e4c803b27ec503875b1411006e39681da803338fc71d829d1c81000e01580030036097c00c8feb003a3844024802e8033006c016803105060a1400c914e806300b4001801b226a0f7c00c824a805b000c74e801b1d4e09ac125802b04be00b4024839c805b00b400e801b005f327c019402d8006006c12f802b1d3a3a9c135824b00323faa015c01b000600ac74e8ea702c63ada015c02b02d60a0c89f402ba2a6109489a401b8006006c034821a8037000c00d801503c5006e00d85fb003200b200dc02b003617ec030803f0061006e001913b0046152402d801a805700ac02583ee805700ac14280032036083485d402d80960f62015c02300063a7401581e304363ab4016870b0e0a3b1476080a7005e1a8430b84e109ea384472a804d0bea38dc25882c10d7a2254347925d24ae3afa017c051014e01c4270816e805b00ac00181e30436012c06d818e805700bc01180031d3a014c00dc88902dd000e001801b079200b4102803b00b200bc0158c4b0096014c03080e6805729d4922802a807700b400d8233047d00b601d80ed2766188416f87b9026e01bc016801d126100ee9d9805b0036019c01d802300ae00c400e89ff016a07da02bc053276500ee04d93b2803700ec02b9245003600ae842820121a9006e039806d007600ac00193b30f72002400d8e1080e701b401d9125011a4eca036c03b0056015c001924500da41ac10090ac80db207c02d8081010a002c00491c90f2e17441ec84c5010500ae6f68d990bf600aa02bc03b1d223adc2fd862100ae0b441ee40578bf6312c00193b30f720024938801b811e111400d403b80ae3a440368ead099a3a9c625800300e6029c01d80870c56487404091c900120212043c01d088a) (ReplayFast.packedGroup 4 0xb4002808b0d1e1a44011801d002e02840098019003e019414a898d04b2043431b801100aa011200fc001005a00149d986910532000401693b30046003c02588891df2429421b80948033007400b80130002028401680052766008c4fd80c5002600b40119362802f0064000802d000a4ecc01180070222018c0828016803b000401680052766008c007804b0206001c926936280371e3c0688229039e05ec4bc4019805a008c0008005276601ec00380630216005e92689fa802702841d940058002001400987190e36487402f80c880270014000802d004600842d183230642004c064805d1c9e472c90e807707d60f4c00485d103b24d9400b84e5030e01fc00e4017a6ca006413481fa80270c6c0028001005a008c01085a30096207c009801700520f6a00bc71107de00245d08889041200aa009c81f07de1c0430283dd0db203e42758013084a2d6c5c6401381f2004c10a8e98802701ac13484e51c790016050802d00961c6c0028043251100160008f7b007200141d28013227a02a48894013814600c2002c02d00023dec1d98023001e012c0028103232603a4078810e800b008c4fd40038c460902000c05b00c2006c010808d11a2014c00b80010efe3fac1f785cd07b60f6430080090ba2000c92f8a070c1a1cb420b40018002)) (q (ReplayFast.packedGroup 2 0x1c1401340038d1e008c9268003001e10c414a400f912e0a541c98120800f49340038011000200b4002868f0d22008c007804b0036005a003c0070022000401680050d1e1a44011800f0096040c050801300f2464c09c401393fe27ec01a82a6800f000401680052766008c007804b000e004c081801e8023) (q (ReplayFast.packedGroup 1 0x8c00080050d22009401680050096001c232800b00463fac00480e50d220fbc7d68259001a12cc06d85fb00024ecc001800f02e20c6c0c7400f8316) (ReplayFast.packedGroup 0 0x15005a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32480 : (runProg 6 (evenMask 217) (s32480,get4 s32480 0) p32480).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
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
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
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
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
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
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 57] [12] 0 0 (by decide))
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
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 57] [12] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [12] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 43] [12] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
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
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 33] [12] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 51] [12] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [12] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [12] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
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
  have Z6589 := (m.poolC false [34, 57] [12] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6617 := (m.poolC false [39, 57] [12] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h39 h76 h79 h80 h88 h100 h103 h120 h124 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s32480 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3615,Z7515,(R u1 Z5 1)⟩,⟨(R u20 Z995 20),(R (R Z4777 u15 15) u79 79),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1825,Z5800,Z1825,Z1825⟩,⟨(R u113 Z2554 113),Z6690,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z163 u12 12),Z3771,Z7614,(R Z163 u12 12)⟩,⟨(R Z1198 u88 88),Z5108,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u39 Z2037 39),Z6082,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u120 Z2820 120),Z6830,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z365,Z4047,(R Z7717 u128 128),Z365⟩,⟨Z1410,(R (R Z5253 u15 15) u79 79),Z1410,Z1410⟩,⟨Z2235,Z6386,Z2235,Z2235⟩,⟨(R u124 Z3082 124),Z6986,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u76 Z607 76),Z4479,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u29 Z1554 29),Z5541,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2358 109),Z6536,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3355,Z7217,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3654,Z7537,(R u65 Z31 65)⟩,⟨(R u20 Z1013 20),Z4833,(R u20 Z1013 20),(R u20 Z1013 20)⟩,⟨Z1871,Z5962,Z1871,Z1871⟩,⟨(R u113 Z2604 113),Z6739,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z262,Z3854,(R Z7641 u88 88),Z262⟩,⟨(R u93 Z1281 93),(R Z5150 u100 100),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2121 109),Z6134,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u49 Z2895 49),(R Z6855 u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4204 u15 15) u79 79),Z7751,(R Z402 u88 88)⟩,⟨(R u124 (R u76 Z1455 76) 124),(R (R Z5278 u15 15) u79 79),(R u124 (R u76 Z1455 76) 124),(R u124 (R u76 Z1455 76) 124)⟩,⟨Z2269,Z6424,Z2269,Z2269⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7029,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z696,Z4546,Z696,Z696⟩,⟨(R u16 Z1623 16),(R Z5611 u100 100),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u109 Z2409 109),Z6562,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3430,Z7258,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3707,Z7559,(R u65 Z64 65)⟩,⟨Z1116,(R Z4867 u100 100),Z1116,Z1116⟩,⟨Z1949,Z6002,Z1949,Z1949⟩,⟨(R u113 Z2713 113),Z6773,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z288,Z3882,(R (R Z7659 u88 88) u128 128),Z288⟩,⟨Z1327,(R (R Z5211 u15 15) u79 79),Z1327,Z1327⟩,⟨Z2162,Z6200,Z2162,Z2162⟩,⟨(R u124 Z2975 124),Z6875,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4236 u15 15) u79 79),Z7785,(R Z483 u12 12)⟩,⟨(R u93 Z1490 93),Z5422,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2306 45),(R Z6464 u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3209,Z7100,Z3209,Z3209⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4619,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5693,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6592,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3510,(R Z7341 u88 88),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3733,Z7582,(R u1 Z102 1)⟩,⟨Z1148,(R (R (R Z5063 u15 15) u79 79) u100 100),Z1148,Z1148⟩,⟨Z1975,Z6034,Z1975,Z1975⟩,⟨(R u120 Z2772 120),Z6809,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z332,Z3999,(R (R Z7686 u88 88) u128 128),Z332⟩,⟨Z1360,(R (R Z5233 u15 15) u79 79),Z1360,Z1360⟩,⟨Z2197,Z6272,Z2197,Z2197⟩,⟨(R Z3023 u60 60),Z6949,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z4351,Z7835,(R (R Z534 u12 12) u15 15)⟩,⟨(R u29 Z1506 29),Z5474,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2325 109),Z6500,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3285 u56 56) u60 60),Z7138,(R (R Z3285 u56 56) u60 60),(R (R Z3285 u56 56) u60 60)⟩⟩,⟨⟨(R u20 Z945 20),Z4729,(R u20 Z945 20),(R u20 Z945 20)⟩,⟨Z1763,Z5737,Z1763,Z1763⟩,⟨(R u113 Z2514 113),Z6630,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3566,Z7498,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3620,Z7523,(R u65 Z19 65)⟩,⟨(R u20 Z999 20),(R (R Z4783 u15 15) u79 79),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1829,Z5810,Z1829,Z1829⟩,⟨(R u113 Z2558 113),Z6718,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3813,Z7620,(R u1 Z195 1)⟩,⟨Z1203,(R Z5117 u100 100),Z1203,Z1203⟩,⟨Z2045,Z6106,Z2045,Z2045⟩,⟨(R Z2839 u103 103),Z6839,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z369,Z4130,(R Z7731 u128 128),Z369⟩,⟨Z1414,(R (R Z5259 u15 15) u79 79),Z1414,Z1414⟩,⟨Z2239,(R Z6404 u88 88),Z2239,Z2239⟩,⟨(R u124 Z3092 124),Z6994,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),(R Z4516 u100 100),(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R u29 Z1566 29),Z5567,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2362 109),Z6541,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3375,(R Z7228 u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3674,Z7542,(R u1 Z36 1)⟩,⟨(R u93 Z1070 93),Z4842,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1920 u103 103),Z5978,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2614 113),Z6750,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z269,Z3861,(R Z7645 u88 88),Z269⟩,⟨(R u93 Z1293 93),Z5158,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2139,Z6146,Z2139,Z2139⟩,⟨(R u113 Z2928 113),(R Z6862 u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z406,(R (R Z4212 u15 15) u79 79),Z7759,Z406⟩,⟨(R u29 Z1473 29),(R (R Z5284 u15 15) u79 79),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u76 Z2275 76),Z6434,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7083 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z721 u80 80),Z4552,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1628,Z5646,Z1628,Z1628⟩,⟨Z2435,Z6570,Z2435,Z2435⟩,⟨Z3455,(R Z7308 u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3713,(R Z7569 u88 88),(R u65 Z68 65)⟩,⟨Z1120,Z4875,Z1120,Z1120⟩,⟨Z1957,Z6010,Z1957,Z1957⟩,⟨Z2734,Z6795,Z2734,Z2734⟩⟩,⟨⟨Z293,Z3886,(R Z7667 u88 88),Z293⟩,⟨Z1333,(R (R Z5216 u15 15) u79 79),Z1333,Z1333⟩,⟨Z2176,Z6210,Z2176,Z2176⟩,⟨(R u124 Z2984 124),(R Z6882 u128 128),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4251 u15 15) u79 79),(R Z7793 u128 128),(R u76 Z489 76)⟩,⟨(R u93 Z1494 93),Z5436,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2313 109),(R Z6472 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3234,(R Z7109 u88 88),Z3234,Z3234⟩⟩,⟨⟨Z883,Z4655,Z883,Z883⟩,⟨Z1712,(R Z5710 u100 100),Z1712,Z1712⟩,⟨(R u49 Z2494 49),Z6602,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3528,Z7377,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3739,Z7591,(R u65 Z116 65)⟩,⟨Z1158,(R (R Z5068 u15 15) u79 79),Z1158,Z1158⟩,⟨(R u39 Z1984 39),(R Z6054 u88 88),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u120 Z2776 120),Z6813,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4008,Z7690,(R (R Z351 u79 79) u103 103)⟩,⟨Z1370,(R (R (R Z5237 u15 15) u79 79) u100 100),Z1370,Z1370⟩,⟨Z2205,Z6350,Z2205,Z2205⟩,⟨(R u124 Z3030 124),Z6953,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u76 Z542 76),(R Z4382 u100 100),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1510 29),Z5480,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2330 45),Z6510,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3319,Z7152,Z3319,Z3319⟩⟩,⟨⟨Z981,Z4753,Z981,Z981⟩,⟨Z1811,Z5745,Z1811,Z1811⟩,⟨(R u49 Z2524 49),(R Z6652 u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3572,(R Z7503 u88 88),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3637,Z7529,(R u65 Z23 65)⟩,⟨(R u20 Z1003 20),Z4806,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1833,Z5846,Z1833,Z1833⟩,⟨(R u49 Z2579 49),Z6723,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3823,(R Z7631 u128 128),(R u65 Z226 65)⟩,⟨Z1209,Z5133,Z1209,Z1209⟩,⟨(R u120 Z2076 120),Z6115,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u120 Z2878 120),Z6843,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u16 Z373 16),Z4164,Z7736,(R u16 Z373 16)⟩,⟨Z1440,(R (R Z5266 u15 15) u79 79),Z1440,Z1440⟩,⟨Z2243,Z6410,Z2243,Z2243⟩,⟨(R (R u124 Z3099 124) u128 128),Z7004,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4526,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1583 93),Z5593,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2381,Z6546,Z2381,Z2381⟩,⟨Z3386,Z7239,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3680,Z7546,(R u1 Z40 1)⟩,⟨(R u93 Z1083 93),Z4852,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1936,Z5986,Z1936,Z1936⟩,⟨Z2626,Z6755,Z2626,Z2626⟩⟩,⟨⟨Z276,Z3874,(R Z7649 u88 88),Z276⟩,⟨Z1309,Z5172,Z1309,Z1309⟩,⟨Z2152,Z6156,Z2152,Z2152⟩,⟨Z2942,Z6866,Z2942,Z2942⟩⟩,⟨⟨Z455,(R (R Z4220 u15 15) u79 79),Z7769,Z455⟩,⟨(R u29 Z1480 29),(R (R Z5297 u15 15) u79 79),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u124 (R u76 Z2287 76) 124),Z6444,(R u124 (R u76 Z2287 76) 124),(R u124 (R u76 Z2287 76) 124)⟩,⟨Z3181,Z7087,Z3181,Z3181⟩⟩,⟨⟨(R u16 Z793 16),(R Z4568 u100 100),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z5657,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u16 Z2454 16),Z6578,(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3471,Z7313,Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z87,Z3719,(R Z7574 u88 88),Z87⟩,⟨Z1139,Z4896,Z1139,Z1139⟩,⟨Z1963,Z6017,Z1963,Z1963⟩,⟨(R Z2756 u56 56),Z6799,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z297,Z3980,(R Z7671 u88 88),Z297⟩,⟨Z1348,(R (R Z5222 u15 15) u79 79),Z1348,Z1348⟩,⟨Z2182,Z6222,Z2182,Z2182⟩,⟨(R u124 Z2988 124),Z6892,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u76 Z499 76),Z4318,(R Z7802 u128 128),(R u76 Z499 76)⟩,⟨(R u93 Z1498 93),(R Z5454 u100 100),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2317 109),(R Z6482 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3259 u128 128),Z7119,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z927,Z4675,Z927,Z927⟩,⟨Z1735,Z5718,Z1735,Z1735⟩,⟨(R u113 Z2506 113),Z6610,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3534,Z7490,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3759,Z7598,(R u65 Z126 65)⟩,⟨Z1170,(R Z5092 u100 100),Z1170,Z1170⟩,⟨(R u39 Z1998 39),Z6064,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2785,(R Z6819 u88 88),Z2785,Z2785⟩⟩,⟨⟨(R u16 Z355 16),Z4024,Z7698,(R u16 Z355 16)⟩,⟨Z1383,(R (R Z5242 u15 15) u79 79),Z1383,Z1383⟩,⟨Z2211,Z6358,Z2211,Z2211⟩,⟨(R u124 Z3034 124),Z6965,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R Z564 u79 79),Z4422,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1530 93),Z5501,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2334 45),Z6520,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3324,Z7178,Z3324,Z3324⟩⟩,⟨⟨(R Z985 u84 84),Z4763,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1815 u100 100),(R Z5756 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2529 49),Z6660,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3589,(R Z7507 u88 88),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3644,Z7533,(R u65 Z27 65)⟩,⟨(R u20 Z1007 20),Z4826,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1837,Z5868,Z1837,Z1837⟩,⟨(R u49 Z2590 49),Z6728,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z244,Z3847,(R Z7636 u88 88),Z244⟩,⟨(R u20 Z1218 20),Z5143,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2107,(R Z6124 u88 88),Z2107,Z2107⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),Z6849,(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨Z386,(R (R Z4196 u15 15) u79 79),Z7743,Z386⟩,⟨(R u124 Z1446 124),(R (R (R Z5271 u15 15) u79 79) u100 100),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R (R Z2265 u12 12) u60 60),Z6418,(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,⟨(R (R u124 Z3103 124) u128 128),Z7017,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4531,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1604 u79 79),Z5602,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u45 Z2385 45),Z6552,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3420,Z7248,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3688,(R Z7551 u128 128),(R u1 Z44 1)⟩,⟨Z1107,(R Z4859 u100 100),Z1107,Z1107⟩,⟨Z1945,Z5994,Z1945,Z1945⟩,⟨(R u124 (R u120 Z2665 120) 124),Z6761,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨Z284,Z3878,(R Z7654 u88 88),Z284⟩,⟨Z1317,Z5186,Z1317,Z1317⟩,⟨Z2158,(R Z6186 u88 88),Z2158,Z2158⟩,⟨Z2965,Z6871,Z2965,Z2965⟩⟩,⟨⟨Z478,(R (R Z4232 u15 15) u79 79),Z7776,Z478⟩,⟨(R u93 Z1486 93),(R (R Z5305 u15 15) u79 79),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2301 45),(R Z6456 u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3205 u128 128),Z7092,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u16 (R (R Z802 u12 12) u15 15) 16),Z4599,(R u16 (R (R Z802 u12 12) u15 15) 16),(R u16 (R (R Z802 u12 12) u15 15) 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5667 u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2472,Z6586,Z2472,Z2472⟩,⟨Z3496,Z7326,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3726,Z7578,(R u1 Z92 1)⟩,⟨(R Z1144 u88 88),(R (R Z5059 u15 15) u79 79),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1971,Z6024,Z1971,Z1971⟩,⟨(R u120 Z2764 120),(R Z6805 u128 128),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u39 Z310 39),Z3991,(R (R Z7677 u88 88) u128 128),(R u39 Z310 39)⟩,⟨Z1356,(R (R Z5226 u15 15) u79 79),Z1356,Z1356⟩,⟨Z2186,Z6258,Z2186,Z2186⟩,⟨Z3011,Z6896,Z3011,Z3011⟩⟩,⟨⟨Z504,Z4336,Z7820,Z504⟩,⟨(R u29 Z1502 29),Z5463,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2321 109),Z6493,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3267,Z7130,Z3267,Z3267⟩⟩,⟨⟨(R Z933 u84 84),Z4702,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1759 u100 100),Z5724,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2510 113),Z6622,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3543,Z7494,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3764,Z7606,(R u65 Z130 65)⟩,⟨Z1193,Z5101,Z1193,Z1193⟩,⟨(R u39 Z2031 39),Z6074,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u39 Z2807 39),(R Z6823 u88 88),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z360,Z4031,Z7706,Z360⟩,⟨Z1406,(R (R (R Z5248 u15 15) u79 79) u100 100),Z1406,Z1406⟩,⟨Z2224,Z6370,Z2224,Z2224⟩,⟨Z3044,(R Z6973 u88 88),Z3044,Z3044⟩⟩,⟨⟨(R u76 Z600 76),Z4451,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u93 Z1534 93),Z5526,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2338 45),(R Z6532 u128 128),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3337,Z7207,Z3337,Z3337⟩⟩,⟨⟨(R u20 Z991 20),(R (R Z4772 u15 15) u79 79),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1821,(R Z5777 u100 100),Z1821,Z1821⟩,⟨(R u113 Z2550 113),Z6674,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3595,(R (R Z7511 u88 88) u128 128),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3617,Z7516,(R u1 Z8 1)⟩,⟨(R u20 Z996 20),(R (R Z4778 u15 15) u79 79),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1826,Z5802,Z1826,Z1826⟩,⟨(R u113 Z2555 113),Z6694,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u76 Z172 76),Z3774,(R Z7617 u128 128),(R u76 Z172 76)⟩,⟨(R Z1199 u88 88),Z5110,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u39 Z2039 39),Z6086,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u120 Z2822 120),Z6832,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z366,(R (R Z4122 u15 15) u79 79),Z7725,Z366⟩,⟨Z1411,(R (R Z5256 u15 15) u79 79),Z1411,Z1411⟩,⟨Z2236,Z6394,Z2236,Z2236⟩,⟨(R u124 Z3086 124),(R Z6991 u128 128),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u76 Z611 76),Z4494,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u29 Z1555 29),(R Z5550 u100 100),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2359 109),Z6537,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3359,Z7220,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3656,(R Z7538 u128 128),(R u65 Z32 65)⟩,⟨Z1042,Z4836,Z1042,Z1042⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5966,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2605 113),Z6740,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z263,Z3855,(R (R Z7642 u88 88) u128 128),Z263⟩,⟨(R u93 Z1286 93),(R Z5151 u100 100),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2122 109),Z6136,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u49 Z2901 49),Z6856,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R Z4209 u15 15) u79 79),(R Z7753 u128 128),(R (R Z403 u80 80) u88 88)⟩,⟨(R u124 (R u76 Z1458 76) 124),(R (R Z5279 u15 15) u79 79),(R u124 (R u76 Z1458 76) 124),(R u124 (R u76 Z1458 76) 124)⟩,⟨(R u124 Z2271 124),Z6426,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7039,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z718 u80 80),Z4547,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1624,(R Z5612 u100 100),Z1624,Z1624⟩,⟨(R u109 Z2411 109),Z6564,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3451,Z7259,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3708,(R Z7565 u128 128),(R u65 Z65 65)⟩,⟨Z1117,Z4869,Z1117,Z1117⟩,⟨Z1950,Z6004,Z1950,Z1950⟩,⟨(R u113 Z2714 113),Z6774,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z289,Z3883,(R Z7660 u88 88),Z289⟩,⟨Z1328,(R (R (R Z5212 u15 15) u79 79) u100 100),Z1328,Z1328⟩,⟨Z2164,Z6202,Z2164,Z2164⟩,⟨(R u124 Z2976 124),Z6876,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z485 u12 12),(R (R Z4246 u15 15) u79 79),(R Z7786 u128 128),(R Z485 u12 12)⟩,⟨(R u93 Z1491 93),Z5426,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2307 45),(R Z6466 u88 88),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3211,(R Z7106 u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4651,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5697,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2486 u80 80) u128 128),Z6594,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,⟨Z3521,(R (R Z7342 u88 88) u128 128),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3735,(R Z7587 u128 128),(R u1 Z103 1)⟩,⟨Z1149,(R (R Z5064 u15 15) u79 79),Z1149,Z1149⟩,⟨Z1976,Z6036,Z1976,Z1976⟩,⟨(R u120 Z2773 120),Z6810,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z347 u79 79),Z4002,(R (R Z7687 u88 88) u128 128),(R Z347 u79 79)⟩,⟨Z1363,(R (R Z5234 u15 15) u79 79),Z1363,Z1363⟩,⟨Z2198,Z6274,Z2198,Z2198⟩,⟨(R u124 Z3026 124),Z6950,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R Z536 u12 12),Z4352,Z7844,(R Z536 u12 12)⟩,⟨(R u29 Z1507 29),Z5475,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2326 109),Z6502,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3286 u56 56) u60 60),Z7139,(R (R Z3286 u56 56) u60 60),(R (R Z3286 u56 56) u60 60)⟩⟩,⟨⟨Z962,Z4730,Z962,Z962⟩,⟨Z1765,Z5738,Z1765,Z1765⟩,⟨(R u113 Z2517 113),Z6632,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3568,(R Z7500 u128 128),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3632,Z7524,(R u65 Z20 65)⟩,⟨(R u20 Z1000 20),Z4802,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1830,Z5838,Z1830,Z1830⟩,⟨Z2574,(R Z6719 u88 88),Z2574,Z2574⟩⟩,⟨⟨(R u1 Z200 1),Z3814,(R Z7622 u128 128),(R u1 Z200 1)⟩,⟨Z1204,Z5122,Z1204,Z1204⟩,⟨(R Z2056 u56 56),Z6108,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u120 Z2867 120),Z6840,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u16 Z370 16),Z4138,Z7733,(R u16 Z370 16)⟩,⟨(R u20 Z1415 20),(R (R Z5261 u15 15) u79 79),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2240,Z6406,Z2240,Z2240⟩,⟨(R u124 Z3093 124),Z6995,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u76 Z615 76),Z4518,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u29 Z1568 29),Z5572,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2363 109),Z6542,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3376,(R Z7236 u88 88),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3675,Z7543,(R u1 Z37 1)⟩,⟨(R u93 Z1076 93),Z4844,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1924,Z5980,Z1924,Z1924⟩,⟨(R u113 Z2615 113),(R Z6752 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z270,Z3866,(R Z7646 u88 88),Z270⟩,⟨(R u93 Z1299 93),Z5160,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2146,Z6148,Z2146,Z2146⟩,⟨(R u113 Z2933 113),Z6863,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4215 u15 15) u79 79) u100 100),Z7761,(R u1 Z408 1)⟩,⟨(R u29 Z1474 29),(R (R Z5292 u15 15) u79 79),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u124 (R u76 Z2278 76) 124),Z6436,(R u124 (R u76 Z2278 76) 124),(R u124 (R u76 Z2278 76) 124)⟩,⟨Z3158,Z7084,Z3158,Z3158⟩⟩,⟨⟨Z722,(R Z4553 u100 100),Z722,Z722⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5653 u100 100),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u16 Z2451 16),Z6572,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3456,Z7310,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3715,(R Z7570 u88 88),(R u65 Z69 65)⟩,⟨Z1121,Z4884,Z1121,Z1121⟩,⟨Z1960,Z6012,Z1960,Z1960⟩,⟨Z2742,Z6796,Z2742,Z2742⟩⟩,⟨⟨Z294,Z3888,(R Z7668 u88 88),Z294⟩,⟨Z1343,(R (R Z5217 u15 15) u79 79),Z1343,Z1343⟩,⟨Z2177,Z6212,Z2177,Z2177⟩,⟨(R u124 Z2985 124),Z6887,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z4252 u15 15) u79 79),(R Z7795 u128 128),(R u76 Z496 76)⟩,⟨(R u93 Z1495 93),Z5437,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2314 109),(R Z6474 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3235,(R Z7110 u88 88),Z3235,Z3235⟩⟩,⟨⟨(R u20 Z894 20),Z4656,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1723,(R Z5711 u100 100),Z1723,Z1723⟩,⟨(R u49 Z2495 49),Z6604,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3530,Z7386,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3741,Z7592,(R u65 Z117 65)⟩,⟨Z1164,(R (R Z5071 u15 15) u79 79),Z1164,Z1164⟩,⟨(R u39 Z1987 39),(R Z6056 u88 88),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2777,Z6815,Z2777,Z2777⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4015,Z7691,(R (R Z352 u79 79) u103 103)⟩,⟨Z1380,(R (R Z5238 u15 15) u79 79),Z1380,Z1380⟩,⟨Z2207,(R Z6353 u88 88),Z2207,Z2207⟩,⟨(R u124 Z3031 124),(R Z6959 u88 88),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u76 Z546 76),Z4386,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1527 93),Z5488,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2331 45),Z6512,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3320,Z7155,Z3320,Z3320⟩⟩,⟨⟨Z982,Z4754,Z982,Z982⟩,⟨(R (R Z1812 u100 100) u103 103),Z5746,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u49 Z2525 49),Z6654,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3574,(R Z7504 u88 88),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3639,(R Z7530 u128 128),(R u65 Z24 65)⟩,⟨(R u20 Z1004 20),Z4811,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1834,Z5855,Z1834,Z1834⟩,⟨(R u49 Z2586 49),Z6724,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3830,(R Z7633 u88 88),(R u65 Z227 65)⟩,⟨(R u20 Z1212 20),(R Z5138 u100 100),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R (R Z2078 u100 100) u103 103),Z6118,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R (R u120 Z2887 120) u128 128),Z6846,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨Z376,Z4170,(R Z7740 u128 128),Z376⟩,⟨(R u76 Z1442 76),(R (R Z5267 u15 15) u79 79),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨Z2244,Z6412,Z2244,Z2244⟩,⟨(R (R u124 Z3100 124) u128 128),Z7006,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4527,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1590 93),(R Z5598 u100 100),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2382,Z6548,Z2382,Z2382⟩,⟨Z3392,Z7241,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3682,Z7547,(R u1 Z41 1)⟩,⟨Z1091,Z4854,Z1091,Z1091⟩,⟨Z1937,Z5988,Z1937,Z1937⟩,⟨Z2628,Z6757,Z2628,Z2628⟩⟩,⟨⟨Z277,Z3875,(R (R Z7651 u88 88) u128 128),Z277⟩,⟨Z1310,Z5173,Z1310,Z1310⟩,⟨Z2154,Z6162,Z2154,Z2154⟩,⟨Z2946,Z6867,Z2946,Z2946⟩⟩,⟨⟨Z459,(R (R Z4227 u15 15) u79 79),Z7770,Z459⟩,⟨(R u29 Z1483 29),(R (R Z5298 u15 15) u79 79),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2297 45),(R Z6446 u128 128),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3182,Z7088,Z3182,Z3182⟩⟩,⟨⟨(R u16 Z797 16),(R Z4582 u100 100),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z5658,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u16 Z2455 16),Z6580,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3472,Z7314,Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z88,Z3721,(R Z7575 u88 88),Z88⟩,⟨Z1140,Z4897,Z1140,Z1140⟩,⟨Z1966,Z6018,Z1966,Z1966⟩,⟨(R Z2757 u56 56),Z6800,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z298,(R (R Z3982 u15 15) u79 79),(R (R Z7672 u88 88) u128 128),Z298⟩,⟨Z1353,(R (R Z5223 u15 15) u79 79),Z1353,Z1353⟩,⟨Z2183,Z6238,Z2183,Z2183⟩,⟨Z2991,Z6893,Z2991,Z2991⟩⟩,⟨⟨(R u76 Z500 76),Z4326,Z7803,(R u76 Z500 76)⟩,⟨(R u93 Z1499 93),Z5457,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2318 109),(R Z6486 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3260 u128 128),(R Z7127 u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z930 u84 84),Z4676,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1736,Z5719,Z1736,Z1736⟩,⟨(R u113 Z2507 113),Z6614,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3536,Z7491,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3761,Z7599,(R u65 Z127 65)⟩,⟨Z1172,Z5093,Z1172,Z1172⟩,⟨(R u39 Z1999 39),Z6066,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2787,(R Z6820 u88 88),Z2787,Z2787⟩⟩,⟨⟨Z356,Z4025,Z7699,Z356⟩,⟨Z1388,(R (R Z5245 u15 15) u79 79),Z1388,Z1388⟩,⟨Z2217,Z6362,Z2217,Z2217⟩,⟨(R u124 Z3035 124),Z6966,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u76 Z593 76),Z4426,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1531 93),Z5502,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2335 45),Z6526,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3328,(R Z7203 u88 88),Z3328,Z3328⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z4769 u15 15) u79 79),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1817 u103 103),(R Z5760 u100 100),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2530 49),Z6662,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3591,(R Z7508 u88 88),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3645,Z7534,(R u65 Z28 65)⟩,⟨(R u20 Z1008 20),Z4827,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1838,Z5954,Z1838,Z1838⟩,⟨(R u49 Z2591 49),(R Z6730 u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z247,Z3849,(R Z7637 u88 88),Z247⟩,⟨(R Z1225 u56 56),Z5146,(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨(R u109 Z2110 109),Z6126,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),Z6850,(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨Z392,(R (R Z4198 u15 15) u79 79),(R Z7747 u128 128),Z392⟩,⟨(R u124 (R u76 Z1449 76) 124),(R (R (R Z5272 u15 15) u79 79) u100 100),(R u124 (R u76 Z1449 76) 124),(R u124 (R u76 Z1449 76) 124)⟩,⟨(R (R Z2266 u12 12) u60 60),Z6420,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R (R u124 Z3104 124) u128 128),Z7022,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4532,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1606,Z5603,Z1606,Z1606⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6554,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3422,Z7249,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3691,Z7552,(R u1 Z45 1)⟩,⟨Z1108,(R Z4862 u100 100),Z1108,Z1108⟩,⟨Z1946,Z5996,Z1946,Z1946⟩,⟨Z2681,Z6769,Z2681,Z2681⟩⟩,⟨⟨Z285,Z3879,(R Z7655 u88 88),Z285⟩,⟨Z1321,(R (R Z5208 u15 15) u79 79),Z1321,Z1321⟩,⟨Z2159,Z6194,Z2159,Z2159⟩,⟨(R Z2967 u60 60),Z6872,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z4233 u15 15) u79 79),Z7777,(R Z480 u12 12)⟩,⟨(R u93 Z1487 93),(R (R Z5306 u15 15) u79 79),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2302 45),(R Z6458 u88 88),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3206 u128 128),Z7093,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4603,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5671 u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2482 u128 128),Z6588,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3498,(R Z7332 u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3727,Z7579,(R u1 Z99 1)⟩,⟨(R Z1145 u88 88),(R (R Z5060 u15 15) u79 79),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1972,(R Z6026 u128 128),Z1972,Z1972⟩,⟨Z2769,(R Z6806 u88 88),Z2769,Z2769⟩⟩,⟨⟨(R u39 Z319 39),Z3992,(R Z7680 u88 88),(R u39 Z319 39)⟩,⟨Z1357,(R (R Z5228 u15 15) u79 79),Z1357,Z1357⟩,⟨Z2187,Z6260,Z2187,Z2187⟩,⟨Z3012,Z6907,Z3012,Z3012⟩⟩,⟨⟨Z510,Z4344,Z7821,Z510⟩,⟨(R u29 Z1503 29),(R Z5464 u100 100),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2322 109),Z6494,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3268,Z7131,Z3268,Z3268⟩⟩,⟨⟨Z934,Z4703,Z934,Z934⟩,⟨(R Z1760 u100 100),Z5732,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2511 113),(R Z6625 u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3551,Z7495,Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z141,Z3765,(R Z7611 u128 128),Z141⟩,⟨(R Z1195 u88 88),Z5104,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u39 Z2032 39),Z6076,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u120 Z2815 120),(R Z6826 u88 88),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u16 Z361 16),Z4043,(R Z7711 u128 128),(R u16 Z361 16)⟩,⟨Z1407,(R (R Z5249 u15 15) u79 79),Z1407,Z1407⟩,⟨Z2229,Z6374,Z2229,Z2229⟩,⟨Z3051,(R Z6974 u88 88),Z3051,Z3051⟩⟩,⟨⟨(R u76 Z601 76),Z4462,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u93 Z1535 93),Z5527,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2339 45),Z6533,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3339,Z7209,Z3339,Z3339⟩⟩,⟨⟨(R u20 Z992 20),(R (R Z4773 u15 15) u79 79),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1822,(R Z5781 u100 100),Z1822,Z1822⟩,⟨(R u113 Z2551 113),Z6678,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3596,Z7512,Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3618,(R Z7521 u128 128),(R u1 Z12 1)⟩,⟨(R u20 Z997 20),(R (R Z4779 u15 15) u79 79),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1827,Z5805,Z1827,Z1827⟩,⟨(R u113 Z2556 113),Z6713,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u76 Z178 76),Z3799,Z7618,(R u76 Z178 76)⟩,⟨Z1200,Z5114,Z1200,Z1200⟩,⟨Z2041,Z6089,Z2041,Z2041⟩,⟨Z2828,Z6833,Z2828,Z2828⟩⟩,⟨⟨(R u16 Z367 16),(R (R Z4123 u15 15) u79 79),(R Z7726 u128 128),(R u16 Z367 16)⟩,⟨Z1412,(R (R Z5257 u15 15) u79 79),Z1412,Z1412⟩,⟨Z2237,(R Z6398 u128 128),Z2237,Z2237⟩,⟨(R u124 Z3087 124),Z6992,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4506,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u29 Z1557 29),Z5552,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2360 109),Z6538,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3372,Z7224,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3671,Z7539,(R u65 Z34 65)⟩,⟨(R u29 Z1044 29),Z4837,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z1905 109),Z5968,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2612 113),Z6741,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z267,Z3856,(R Z7643 u88 88),Z267⟩,⟨(R u93 Z1287 93),(R Z5152 u100 100),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2133,Z6138,Z2133,Z2133⟩,⟨(R u113 Z2921 113),Z6857,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R Z4210 u15 15) u79 79),Z7754,(R (R Z404 u80 80) u88 88)⟩,⟨(R u29 Z1470 29),(R (R Z5280 u15 15) u79 79),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u76 Z2272 76),Z6428,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7054,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z719 u80 80),Z4548,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u16 Z1625 16),Z5638,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u109 Z2420 109),(R Z6566 u128 128),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3452,Z7272,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3710,(R Z7567 u88 88),(R u65 Z66 65)⟩,⟨Z1118,Z4871,Z1118,Z1118⟩,⟨Z1951,Z6006,Z1951,Z1951⟩,⟨(R u113 Z2719 113),Z6793,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z290,Z3884,(R Z7661 u88 88),Z290⟩,⟨Z1329,(R (R Z5213 u15 15) u79 79),Z1329,Z1329⟩,⟨Z2170,Z6203,Z2170,Z2170⟩,⟨Z2982,(R Z6877 u128 128),Z2982,Z2982⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4247 u15 15) u79 79),Z7789,(R u76 Z486 76)⟩,⟨(R u93 Z1492 93),Z5432,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2310 45),(R Z6468 u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3216,(R Z7107 u88 88),Z3216,Z3216⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4652,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5701,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2487 u80 80) u128 128),Z6596,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩,⟨Z3525,(R Z7352 u128 128),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3737,Z7588,(R u1 Z104 1)⟩,⟨Z1154,(R (R Z5066 u15 15) u79 79),Z1154,Z1154⟩,⟨(R u39 Z1978 39),Z6046,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u120 Z2774 120),Z6811,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4006,Z7688,(R (R Z348 u79 79) u103 103)⟩,⟨Z1368,(R (R Z5235 u15 15) u79 79),Z1368,Z1368⟩,⟨Z2199,Z6278,Z2199,Z2199⟩,⟨(R u124 Z3028 124),Z6951,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R (R Z537 u12 12) u15 15),Z4378,Z7846,(R (R Z537 u12 12) u15 15)⟩,⟨(R u29 Z1508 29),Z5476,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2328 109),Z6504,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3317,Z7145,Z3317,Z3317⟩⟩,⟨⟨Z979,Z4732,Z979,Z979⟩,⟨(R u39 Z1770 39),Z5741,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2519 113),Z6634,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3569,(R Z7501 u88 88),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,Z7525,(R u65 Z21 65)⟩,⟨(R u20 Z1001 20),(R Z4803 u100 100),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1831,Z5841,Z1831,Z1831⟩,⟨Z2575,Z6721,Z2575,Z2575⟩⟩,⟨⟨(R u1 Z206 1),Z3816,Z7625,(R u1 Z206 1)⟩,⟨(R u20 Z1206 20),Z5126,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u120 Z2070 120),Z6113,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 Z2869 120),Z6841,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u16 Z371 16),Z4146,Z7734,(R u16 Z371 16)⟩,⟨(R u20 Z1418 20),(R (R Z5262 u15 15) u79 79),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2241,Z6408,Z2241,Z2241⟩,⟨(R u124 Z3094 124),Z7002,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4519,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R u93 Z1580 93),Z5580,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2364 109),Z6544,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3382,(R (R Z7237 u88 88) u128 128),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3677,Z7544,(R u1 Z38 1)⟩,⟨(R u93 Z1077 93),(R Z4849 u100 100),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1925,(R Z5982 u88 88),Z1925,Z1925⟩,⟨(R u113 Z2616 113),Z6753,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z273,Z3868,(R Z7647 u88 88),Z273⟩,⟨Z1304,Z5163,Z1304,Z1304⟩,⟨Z2150,Z6150,Z2150,Z2150⟩,⟨(R u113 Z2934 113),Z6864,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4216 u15 15) u79 79) u100 100),(R Z7762 u128 128),(R u65 Z440 65)⟩,⟨(R u29 Z1477 29),(R (R Z5293 u15 15) u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u124 Z2280 124),Z6438,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3169,Z7085,Z3169,Z3169⟩⟩,⟨⟨(R u16 Z791 16),(R Z4556 u100 100),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5654,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨Z2452,Z6574,Z2452,Z2452⟩,⟨Z3458,Z7311,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3716,(R Z7571 u88 88),(R u65 Z70 65)⟩,⟨Z1127,Z4887,Z1127,Z1127⟩,⟨Z1961,Z6014,Z1961,Z1961⟩,⟨Z2751,Z6797,Z2751,Z2751⟩⟩,⟨⟨Z295,Z3892,(R Z7669 u88 88),Z295⟩,⟨Z1344,(R (R Z5220 u15 15) u79 79),Z1344,Z1344⟩,⟨Z2179,Z6214,Z2179,Z2179⟩,⟨(R u124 Z2986 124),(R Z6889 u88 88),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u76 Z497 76),Z4314,Z7797,(R u76 Z497 76)⟩,⟨(R u93 Z1496 93),Z5438,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2315 109),(R Z6478 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3237,(R Z7111 u88 88),Z3237,Z3237⟩⟩,⟨⟨Z908,Z4671,Z908,Z908⟩,⟨Z1733,(R Z5712 u100 100),Z1733,Z1733⟩,⟨(R u49 Z2499 49),Z6606,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3531,Z7390,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3756,(R Z7596 u128 128),(R u65 Z118 65)⟩,⟨Z1167,(R (R Z5072 u15 15) u79 79),Z1167,Z1167⟩,⟨(R u39 Z1990 39),Z6058,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2778,(R Z6817 u128 128),Z2778,Z2778⟩⟩,⟨⟨Z353,Z4016,(R Z7696 u128 128),Z353⟩,⟨Z1381,(R (R Z5240 u15 15) u79 79),Z1381,Z1381⟩,⟨Z2209,(R Z6354 u88 88),Z2209,Z2209⟩,⟨(R u124 Z3032 124),Z6961,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u76 Z547 76),Z4388,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1528 93),Z5489,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2332 45),Z6514,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3321,Z7165,Z3321,Z3321⟩⟩,⟨⟨(R Z983 u84 84),Z4757,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5752,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u49 Z2527 49),Z6656,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3575,(R Z7505 u88 88),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3641,Z7531,(R u65 Z25 65)⟩,⟨(R u20 Z1005 20),Z4812,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1835,Z5856,Z1835,Z1835⟩,⟨(R u49 Z2587 49),Z6725,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3842,(R Z7634 u88 88),(R u65 Z232 65)⟩,⟨(R u20 Z1213 20),Z5139,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2083,Z6120,Z2083,Z2083⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R Z6847 u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨Z380,(R (R Z4194 u15 15) u79 79),Z7741,Z380⟩,⟨(R u124 Z1443 124),(R (R (R Z5268 u15 15) u79 79) u100 100),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2247,Z6414,Z2247,Z2247⟩,⟨(R (R u124 Z3101 124) u128 128),(R Z7008 u128 128),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4528,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1592 93),Z5599,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2383 45),Z6549,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3413,Z7242,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3683,Z7548,(R u1 Z42 1)⟩,⟨Z1095,Z4857,Z1095,Z1095⟩,⟨Z1940,Z5990,Z1940,Z1940⟩,⟨(R (R Z2649 u56 56) u60 60),Z6758,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z281,Z3876,(R Z7652 u88 88),Z281⟩,⟨Z1315,Z5177,Z1315,Z1315⟩,⟨Z2156,Z6178,Z2156,Z2156⟩,⟨Z2953,(R Z6868 u128 128),Z2953,Z2953⟩⟩,⟨⟨Z465,(R (R Z4228 u15 15) u79 79),Z7771,Z465⟩,⟨(R u93 Z1484 93),(R (R Z5301 u15 15) u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2298 45),(R Z6450 u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3183,Z7089,Z3183,Z3183⟩⟩,⟨⟨(R u16 (R (R Z798 u12 12) u15 15) 16),Z4595,(R u16 (R (R Z798 u12 12) u15 15) 16),(R u16 (R (R Z798 u12 12) u15 15) 16)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z5662,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨Z2456,Z6582,Z2456,Z2456⟩,⟨Z3475,Z7318,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3724,(R Z7576 u88 88),(R u1 Z90 1)⟩,⟨(R Z1142 u88 88),Z4903,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1967,Z6020,Z1967,Z1967⟩,⟨(R u120 Z2762 120),Z6801,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z299,(R (R Z3983 u15 15) u79 79),(R Z7673 u88 88),Z299⟩,⟨Z1354,(R (R Z5224 u15 15) u79 79),Z1354,Z1354⟩,⟨Z2184,(R Z6246 u88 88),Z2184,Z2184⟩,⟨Z2997,Z6894,Z2997,Z2997⟩⟩,⟨⟨(R u76 Z501 76),Z4333,Z7810,(R u76 Z501 76)⟩,⟨Z1500,Z5458,Z1500,Z1500⟩,⟨(R u109 Z2319 109),(R (R Z6489 u88 88) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3261 u128 128),Z7128,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z931 u84 84),Z4688,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1737,Z5720,Z1737,Z1737⟩,⟨(R u113 Z2508 113),Z6617,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3538,Z7492,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3762,(R Z7604 u128 128),(R u65 Z128 65)⟩,⟨Z1187,Z5096,Z1187,Z1187⟩,⟨(R u39 Z2001 39),Z6068,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u39 Z2801 39),(R Z6821 u88 88),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u16 Z358 16),Z4028,(R Z7704 u128 128),(R u16 Z358 16)⟩,⟨Z1394,(R (R Z5246 u15 15) u79 79),Z1394,Z1394⟩,⟨Z2220,Z6366,Z2220,Z2220⟩,⟨Z3037,(R Z6971 u88 88),Z3037,Z3037⟩⟩,⟨⟨(R u76 Z594 76),Z4435,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1532 93),Z5516,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2336 45),(R Z6529 u128 128),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3333,Z7205,Z3333,Z3333⟩⟩,⟨⟨Z988,(R (R Z4770 u15 15) u79 79),Z988,Z988⟩,⟨Z1819,(R Z5772 u100 100),Z1819,Z1819⟩,⟨(R u49 Z2531 49),Z6668,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3593,(R Z7509 u88 88),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3647,Z7535,(R u65 Z29 65)⟩,⟨(R u20 Z1009 20),(R Z4828 u100 100),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1839,Z5958,Z1839,Z1839⟩,⟨(R u113 Z2602 113),(R Z6736 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z255,Z3850,(R Z7638 u88 88),Z255⟩,⟨Z1254,Z5147,Z1254,Z1254⟩,⟨(R u109 Z2115 109),Z6128,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),Z6851,(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4202 u15 15) u79 79),Z7748,(R (R Z400 u80 80) u88 88)⟩,⟨(R u76 Z1451 76),(R (R (R Z5275 u15 15) u79 79) u100 100),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R (R Z2267 u12 12) u60 60),Z6421,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7024,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z671,Z4534,Z671,Z671⟩,⟨(R u16 Z1612 16),(R Z5608 u100 100),(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u45 Z2394 45),Z6557,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3424,Z7250,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3703,Z7554,(R u65 Z62 65)⟩,⟨Z1111,(R Z4863 u100 100),Z1111,Z1111⟩,⟨Z1947,Z5998,Z1947,Z1947⟩,⟨(R u49 Z2682 49),Z6770,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z286,Z3880,(R Z7657 u88 88),Z286⟩,⟨Z1322,(R (R Z5209 u15 15) u79 79),Z1322,Z1322⟩,⟨Z2160,Z6196,Z2160,Z2160⟩,⟨(R Z2970 u60 60),(R Z6873 u128 128),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z4234 u15 15) u79 79),(R Z7781 u128 128),(R Z481 u12 12)⟩,⟨(R u93 Z1488 93),(R (R Z5312 u15 15) u79 79),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2303 45),(R Z6460 u88 88),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3207 u128 128),(R Z7095 u88 88),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4615,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5675,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2483 u80 80),Z6589,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3503,(R Z7334 u88 88),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3729,Z7580,(R u1 Z100 1)⟩,⟨Z1146,(R (R Z5061 u15 15) u79 79),Z1146,Z1146⟩,⟨Z1973,(R Z6028 u128 128),Z1973,Z1973⟩,⟨Z2770,Z6807,Z2770,Z2770⟩⟩,⟨⟨(R Z321 u15 15),Z3994,(R (R Z7681 u88 88) u128 128),(R Z321 u15 15)⟩,⟨Z1358,(R (R Z5229 u15 15) u79 79),Z1358,Z1358⟩,⟨Z2188,Z6262,Z2188,Z2188⟩,⟨Z3018,Z6946,Z3018,Z3018⟩⟩,⟨⟨Z512,Z4348,(R Z7822 u128 128),Z512⟩,⟨(R u29 Z1504 29),(R Z5467 u100 100),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2323 109),Z6496,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3274,Z7132,Z3274,Z3274⟩⟩,⟨⟨Z936,Z4706,Z936,Z936⟩,⟨(R Z1761 u100 100),Z5733,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2512 113),(R Z6626 u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3563,Z7496,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3767,Z7612,(R u20 Z157 20)⟩,⟨(R Z1196 u88 88),(R Z5105 u100 100),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u39 Z2034 39),Z6078,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u120 Z2817 120),(R (R Z6828 u88 88) u128 128),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u16 Z362 16),Z4044,Z7712,(R u16 Z362 16)⟩,⟨Z1408,(R (R Z5251 u15 15) u79 79),Z1408,Z1408⟩,⟨Z2232,Z6378,Z2232,Z2232⟩,⟨(R u124 Z3080 124),(R Z6975 u88 88),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u76 Z605 76),Z4466,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1536 93),Z5531,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2356 109),Z6534,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3351,Z7212,Z3351,Z3351⟩⟩,⟨⟨(R u20 Z993 20),(R (R (R Z4774 u15 15) u79 79) u100 100),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1823,(R Z5782 u100 100),Z1823,Z1823⟩,⟨(R u113 Z2552 113),Z6682,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3613,Z7513,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3619,Z7522,(R u1 Z18 1)⟩,⟨(R u20 Z998 20),(R (R Z4782 u15 15) u79 79),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1828,Z5809,Z1828,Z1828⟩,⟨(R u113 Z2557 113),Z6717,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3810,Z7619,(R (R Z190 u84 84) u100 100)⟩,⟨(R u20 Z1202 20),Z5116,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2043,Z6090,Z2043,Z2043⟩,⟨Z2831,(R Z6838 u128 128),Z2831,Z2831⟩⟩,⟨⟨(R u16 Z368 16),(R (R Z4124 u15 15) u79 79),(R Z7729 u128 128),(R u16 Z368 16)⟩,⟨Z1413,(R (R (R Z5258 u15 15) u79 79) u100 100),Z1413,Z1413⟩,⟨Z2238,(R Z6402 u88 88),Z2238,Z2238⟩,⟨(R u124 Z3088 124),Z6993,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R Z4514 u100 100),(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R u29 Z1564 29),Z5554,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2361 109),Z6540,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3373,(R Z7227 u88 88),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z35,Z3672,Z7540,Z35⟩,⟨Z1065,Z4838,Z1065,Z1065⟩,⟨(R u109 Z1906 109),Z5974,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2613 113),Z6743,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z268,Z3857,(R Z7644 u88 88),Z268⟩,⟨(R u93 Z1292 93),(R Z5156 u100 100),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2136,Z6142,Z2136,Z2136⟩,⟨(R u113 Z2927 113),Z6858,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R Z4211 u15 15) u79 79),(R Z7758 u128 128),(R (R Z405 u80 80) u88 88)⟩,⟨(R u29 Z1471 29),(R (R Z5283 u15 15) u79 79),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u124 Z2274 124),Z6430,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7082,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z720 u80 80),Z4550,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u16 Z1626 16),Z5641,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R (R Z2433 u79 79) u103 103),(R Z6568 u128 128),(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3454,Z7285,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3712,(R Z7568 u88 88),(R u65 Z67 65)⟩,⟨Z1119,Z4874,Z1119,Z1119⟩,⟨Z1956,Z6008,Z1956,Z1956⟩,⟨Z2731,(R Z6794 u88 88),Z2731,Z2731⟩⟩,⟨⟨Z291,Z3885,(R (R Z7666 u88 88) u128 128),Z291⟩,⟨Z1330,(R (R Z5215 u15 15) u79 79),Z1330,Z1330⟩,⟨Z2171,Z6206,Z2171,Z2171⟩,⟨(R u124 Z2983 124),(R Z6880 u128 128),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z4248 u15 15) u79 79),(R Z7790 u128 128),(R u76 Z488 76)⟩,⟨(R u93 Z1493 93),Z5434,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2312 45),(R Z6470 u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3232,(R Z7108 u88 88),Z3232,Z3232⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4654,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5708 u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2492 49),(R Z6600 u128 128),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3527,Z7364,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3738,Z7590,(R u65 Z115 65)⟩,⟨Z1155,(R (R Z5067 u15 15) u79 79),Z1155,Z1155⟩,⟨(R u39 Z1983 39),Z6050,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u120 Z2775 120),Z6812,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4007,Z7689,(R (R Z350 u79 79) u103 103)⟩,⟨Z1369,(R (R Z5236 u15 15) u79 79),Z1369,Z1369⟩,⟨Z2204,Z6280,Z2204,Z2204⟩,⟨(R u124 Z3029 124),Z6952,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u76 Z541 76),Z4380,(R Z7848 u128 128),(R u76 Z541 76)⟩,⟨(R u29 Z1509 29),Z5479,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2329,Z6508,Z2329,Z2329⟩,⟨Z3318,Z7146,Z3318,Z3318⟩⟩,⟨⟨Z980,(R (R Z4751 u15 15) u79 79),Z980,Z980⟩,⟨Z1789,Z5742,Z1789,Z1789⟩,⟨(R u113 Z2521 113),(R Z6650 u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3570,(R Z7502 u88 88),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3635,Z7528,(R u65 Z22 65)⟩,⟨(R u20 Z1002 20),Z4804,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1832,Z5845,Z1832,Z1832⟩,⟨(R u49 Z2578 49),Z6722,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3817,(R Z7629 u128 128),(R u65 Z221 65)⟩,⟨(R u20 Z1207 20),Z5127,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u120 Z2072 120),Z6114,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u120 Z2872 120),Z6842,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z372,Z4162,Z7735,Z372⟩,⟨(R u20 Z1424 20),(R (R Z5263 u15 15) u79 79),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2242,Z6409,Z2242,Z2242⟩,⟨(R u124 Z3098 124),Z7003,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z4520,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R u93 Z1581 93),Z5589,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2365 109),Z6545,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3385,Z7238,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3679,(R Z7545 u128 128),(R u1 Z39 1)⟩,⟨(R u93 Z1082 93),Z4850,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1934,(R Z5984 u88 88),Z1934,Z1934⟩,⟨(R u113 Z2617 113),Z6754,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z275,Z3873,(R Z7648 u88 88),Z275⟩,⟨Z1307,Z5164,Z1307,Z1307⟩,⟨Z2151,Z6154,Z2151,Z2151⟩,⟨(R u113 Z2939 113),Z6865,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4219 u15 15) u79 79),(R Z7765 u128 128),(R u65 Z447 65)⟩,⟨(R u29 Z1478 29),(R (R Z5296 u15 15) u79 79),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u124 (R u76 Z2284 76) 124),Z6442,(R u124 (R u76 Z2284 76) 124),(R u124 (R u76 Z2284 76) 124)⟩,⟨Z3180,Z7086,Z3180,Z3180⟩⟩,⟨⟨(R u16 Z792 16),(R Z4564 u100 100),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5656,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u16 Z2453 16),Z6576,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3470,Z7312,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3718,(R Z7572 u88 88),(R u65 Z71 65)⟩,⟨Z1131,Z4888,Z1131,Z1131⟩,⟨Z1962,Z6016,Z1962,Z1962⟩,⟨Z2754,Z6798,Z2754,Z2754⟩⟩,⟨⟨Z296,Z3978,(R Z7670 u88 88),Z296⟩,⟨Z1347,(R (R Z5221 u15 15) u79 79),Z1347,Z1347⟩,⟨Z2180,Z6218,Z2180,Z2180⟩,⟨(R u124 Z2987 124),Z6891,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u76 Z498 76),Z4316,Z7798,(R u76 Z498 76)⟩,⟨(R u93 Z1497 93),Z5449,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2316 109),(R Z6480 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3258 u128 128),(R (R Z7117 u88 88) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z926,Z4674,Z926,Z926⟩,⟨Z1734,(R Z5716 u100 100),Z1734,Z1734⟩,⟨(R u49 Z2505 49),Z6608,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3533,(R Z7489 u88 88),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3758,Z7597,(R u65 Z125 65)⟩,⟨Z1169,Z5091,Z1169,Z1169⟩,⟨(R u39 Z1996 39),Z6062,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2780,(R Z6818 u88 88),Z2780,Z2780⟩⟩,⟨⟨Z354,Z4023,Z7697,Z354⟩,⟨Z1382,(R (R Z5241 u15 15) u79 79),Z1382,Z1382⟩,⟨Z2210,(R Z6356 u88 88),Z2210,Z2210⟩,⟨(R u124 Z3033 124),Z6962,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u76 Z548 76),Z4396,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1529 93),Z5494,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2333 45),Z6518,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3323,(R Z7176 u88 88),Z3323,Z3323⟩⟩,⟨⟨(R Z984 u84 84),(R Z4758 u100 100),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5754 u100 100),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u49 Z2528 49),Z6658,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3579,(R Z7506 u88 88),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3642,Z7532,(R u65 Z26 65)⟩,⟨(R u20 Z1006 20),Z4815,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1836,Z5862,Z1836,Z1836⟩,⟨(R u49 Z2589 49),Z6726,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3843,(R Z7635 u88 88),(R u65 Z233 65)⟩,⟨Z1215,Z5141,Z1215,Z1215⟩,⟨(R u45 Z2084 45),(R Z6122 u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 (R Z2889 u88 88) 120),Z6848,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z383,(R (R Z4195 u15 15) u79 79),Z7742,Z383⟩,⟨(R u76 Z1445 76),(R (R (R Z5270 u15 15) u79 79) u100 100),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨Z2253,Z6416,Z2253,Z2253⟩,⟨(R u124 Z3102 124),Z7016,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4530,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1594 93),Z5601,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6550,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3417,(R Z7247 u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3684,Z7550,(R u1 Z43 1)⟩,⟨Z1102,Z4858,Z1102,Z1102⟩,⟨Z1943,Z5992,Z1943,Z1943⟩,⟨(R u124 (R u120 Z2659 120) 124),Z6759,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z282,Z3877,(R Z7653 u88 88),Z282⟩,⟨Z1316,Z5178,Z1316,Z1316⟩,⟨Z2157,Z6182,Z2157,Z2157⟩,⟨Z2964,Z6869,Z2964,Z2964⟩⟩,⟨⟨Z466,(R (R Z4231 u15 15) u79 79),(R Z7775 u128 128),Z466⟩,⟨(R u93 Z1485 93),(R (R Z5302 u15 15) u79 79),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2299 45),(R Z6454 u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3202,Z7091,Z3202,Z3202⟩⟩,⟨⟨(R u16 (R (R Z799 u12 12) u15 15) 16),Z4596,(R u16 (R (R Z799 u12 12) u15 15) 16),(R u16 (R (R Z799 u12 12) u15 15) 16)⟩,⟨Z1659,(R Z5666 u100 100),Z1659,Z1659⟩,⟨Z2466,Z6584,Z2466,Z2466⟩,⟨Z3491,(R Z7320 u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3725,(R (R Z7577 u88 88) u128 128),(R u1 Z91 1)⟩,⟨(R Z1143 u88 88),(R (R Z5058 u15 15) u79 79),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1969,Z6022,Z1969,Z1969⟩,⟨(R u120 Z2763 120),Z6803,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z300,(R (R Z3984 u15 15) u79 79),(R Z7674 u88 88),Z300⟩,⟨Z1355,(R (R (R Z5225 u15 15) u79 79) u100 100),Z1355,Z1355⟩,⟨Z2185,Z6256,Z2185,Z2185⟩,⟨Z2999,Z6895,Z2999,Z2999⟩⟩,⟨⟨Z502,Z4334,Z7818,Z502⟩,⟨(R u29 Z1501 29),Z5459,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2320 109),(R (R Z6490 u88 88) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3263,Z7129,Z3263,Z3263⟩⟩,⟨⟨(R Z932 u84 84),Z4692,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1755,Z5723,Z1755,Z1755⟩,⟨(R u113 Z2509 113),Z6618,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3540,Z7493,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3763,Z7605,(R u65 Z129 65)⟩,⟨Z1192,Z5097,Z1192,Z1192⟩,⟨Z2030,Z6070,Z2030,Z2030⟩,⟨(R u39 Z2804 39),(R Z6822 u88 88),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z359,Z4030,Z7705,Z359⟩,⟨Z1395,(R (R Z5247 u15 15) u79 79),Z1395,Z1395⟩,⟨Z2223,Z6368,Z2223,Z2223⟩,⟨Z3042,(R Z6972 u88 88),Z3042,Z3042⟩⟩,⟨⟨(R u76 Z599 76),Z4450,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1533 93),Z5521,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2337 45),(R Z6530 u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3335,Z7206,Z3335,Z3335⟩⟩,⟨⟨(R u20 Z990 20),(R (R Z4771 u15 15) u79 79),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1820,(R Z5774 u100 100),Z1820,Z1820⟩,⟨(R u113 Z2549 113),(R Z6672 u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3594,(R Z7510 u88 88),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3649,Z7536,(R u65 Z30 65)⟩,⟨(R u20 Z1011 20),Z4831,(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨Z1840,Z5960,Z1840,Z1840⟩,⟨(R u113 Z2603 113),Z6738,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z261,Z3852,(R Z7640 u88 88),Z261⟩,⟨(R u29 Z1255 29),(R Z5148 u100 100),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2116 109),Z6130,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2893,Z6854,Z2893,Z2893⟩⟩,⟨⟨(R Z401 u80 80),(R (R Z4203 u15 15) u79 79),Z7749,(R Z401 u80 80)⟩,⟨(R u124 Z1452 124),(R (R (R Z5276 u15 15) u79 79) u100 100),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R (R Z2268 u12 12) u60 60),Z6422,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7026 u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u16 Z682 16),Z4536,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u16 Z1616 16),(R Z5610 u100 100),(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6558,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3427,Z7251,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3706,(R Z7556 u128 128),(R u65 Z63 65)⟩,⟨Z1114,(R Z4866 u100 100),Z1114,Z1114⟩,⟨Z1948,Z6000,Z1948,Z1948⟩,⟨(R u113 Z2708 113),Z6772,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z287,Z3881,(R Z7658 u88 88),Z287⟩,⟨Z1323,(R (R Z5210 u15 15) u79 79),Z1323,Z1323⟩,⟨Z2161,Z6198,Z2161,Z2161⟩,⟨(R u124 Z2973 124),Z6874,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R Z482 u12 12),(R (R Z4235 u15 15) u79 79),Z7782,(R Z482 u12 12)⟩,⟨(R u93 Z1489 93),Z5420,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2305 45),(R Z6462 u88 88),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z3208 u128 128),Z7096,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4618,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5688,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2484 u80 80) u128 128),Z6590,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,⟨Z3506,(R Z7336 u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3732,Z7581,(R u1 Z101 1)⟩,⟨(R Z1147 u88 88),(R (R Z5062 u15 15) u79 79),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1974,Z6030,Z1974,Z1974⟩,⟨(R u120 Z2771 120),Z6808,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z329,Z3998,(R (R Z7684 u88 88) u128 128),Z329⟩,⟨Z1359,(R (R Z5230 u15 15) u79 79),Z1359,Z1359⟩,⟨Z2189,Z6270,Z2189,Z2189⟩,⟨(R Z3020 u60 60),(R Z6947 u88 88),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R (R Z533 u12 12) u15 15),Z4350,Z7825,(R (R Z533 u12 12) u15 15)⟩,⟨(R u29 Z1505 29),(R Z5468 u100 100),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2324 109),Z6498,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3280,Z7137,Z3280,Z3280⟩⟩,⟨⟨(R u20 Z941 20),Z4707,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R Z1762 u100 100),Z5736,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2513 113),(R Z6628 u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3564,Z7497,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3769,Z7613,(R u20 Z160 20)⟩,⟨(R Z1197 u88 88),Z5106,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u39 Z2035 39),Z6080,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u120 Z2818 120),Z6829,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u16 Z364 16),Z4046,Z7714,(R u16 Z364 16)⟩,⟨Z1409,(R (R Z5252 u15 15) u79 79),Z1409,Z1409⟩,⟨Z2234,Z6382,Z2234,Z2234⟩,⟨(R u124 Z3081 124),(R Z6976 u88 88),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R u76 Z606 76),Z4470,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1552,Z5537,Z1552,Z1552⟩,⟨(R u109 Z2357 109),Z6535,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3352,(R Z7215 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u20 Z994 20),(R (R Z4775 u15 15) u79 79),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1824,Z5797,Z1824,Z1824⟩,⟨(R u113 Z2553 113),Z6684,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3614,Z7514,Z3614,Z3614⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32480 ok32480)
