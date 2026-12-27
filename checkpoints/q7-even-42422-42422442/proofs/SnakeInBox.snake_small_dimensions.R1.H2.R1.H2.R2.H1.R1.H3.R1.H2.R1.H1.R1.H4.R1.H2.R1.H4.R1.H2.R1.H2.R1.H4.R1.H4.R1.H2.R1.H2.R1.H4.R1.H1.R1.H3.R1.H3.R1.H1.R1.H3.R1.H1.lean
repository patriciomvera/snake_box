import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s39518 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359023) (lf 101165002522644) (lf 57349)) (node (lf 59926672416805) (lf 94568603549726) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729796874309) (lf 7379562420672666271798) (lf 57729796874309) (lf 57729796874309)) (node (lf 16175145161) (lf 138004280049768) (lf 16175145161) (lf 16175145161))) (node (node (lf 1122313) (lf 3539287) (lf 8707908120375079010326) (lf 1122313)) (node (lf 132504104607917) (lf 123158187999296) (lf 132504104607917) (lf 132504104607917)) (node (lf 12396716473473078755400) (lf 9150666042126304673878) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16040911023) (lf 1130533264412213352) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161207443) (lf 13087637548) (lf 107763951239216) (lf 14161207443)) (node (lf 106115288719541) (lf 7379517371482252951582) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827019) (lf 698139315632504846) (lf 1827019) (lf 1827019)) (node (lf 66528440377399) (lf 1062950676256882696) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 1466531) (lf 1080971124496269356) (lf 14497120324) (lf 1466531)) (node (lf 12953575599) (lf 9372080991117006307372) (lf 12953575599) (lf 12953575599)) (node (lf 7315726437) (lf 16845553686) (lf 7315726437) (lf 7315726437)) (node (lf 114852565098911132447113276) (lf 1062926485121794060) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1597579) (lf 3408183) (lf 1107966880113098772) (lf 1597579)) (node (lf 8707709974640019669132) (lf 100067101294636) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1044953874296258756) (lf 9371864823832450269238) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 62129722662957) (lf 1044942876092203076) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 1207006482449645572) (lf 3260771) (lf 7305703376888051138596) (lf 1207006482449645572)) (node (lf 1482805) (lf 131955086458956) (lf 1482805) (lf 1482805)) (node (lf 12544308438262509764628) (lf 738675560167014408) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 13577312605488242360368) (lf 1130537662861443182) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 5838921751) (lf 13690830915) (lf 8781695110963702595632) (lf 5838921751)) (node (lf 516147) (lf 9371846796239801221150) (lf 516147) (lf 516147)) (node (lf 15101305037) (lf 1130534357884059662) (lf 15101305037) (lf 15101305037)) (node (lf 136905775440055) (lf 1107960283043332104) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1368103) (lf 1135014320159031342) (lf 127556637229126) (lf 1368103)) (node (lf 12953575609) (lf 9371810776238875213870) (lf 12953575609) (lf 12953575609)) (node (lf 15906676901) (lf 1130500274633703462) (lf 15906676901) (lf 15906676901)) (node (lf 1148555360443547838) (lf 828752500919402510) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 10000343173) (lf 3547567) (lf 7305649325995941199894) (lf 10000343173)) (node (lf 97318524477583) (lf 11677630510) (lf 97318524477583) (lf 97318524477583)) (node (lf 59928820162573) (lf 1116998268757901376) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104396091597) (lf 1062958374113345606) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1215997190170861578) (lf 3285391) (lf 1044953871812460580) (lf 1215997190170861578)) (node (lf 134702859460773) (lf 136354475212896) (lf 134702859460773) (lf 134702859460773)) (node (lf 122609976533143) (lf 1071941932593037320) (lf 122609976533143) (lf 122609976533143)) (node (lf 16443662547) (lf 828743704423596040) (lf 16443662547) (lf 16443662547))) (node (node (lf 1543675913) (lf 16643981379) (lf 118760544862278) (lf 1543675913)) (node (lf 1466523) (lf 9372062969021915398174) (lf 1466523) (lf 1466523)) (node (lf 2089183) (lf 891794094777655316) (lf 2089183) (lf 2089183)) (node (lf 66528440393833) (lf 972858892767887372) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12416508041) (lf 900825489529700416) (lf 15838576720) (lf 12416508041)) (node (lf 97926681079912863791333380) (lf 9298122879135705120814) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040927463) (lf 1130537658029604902) (lf 16040927463) (lf 16040927463)) (node (lf 3293449) (lf 101164599869454) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2617368583) (lf 3457357) (lf 8707745990788493377558) (lf 2617368583)) (node (lf 1369155862660497452) (lf 138550545711156) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 16040681671) (lf 9150593976835685220424) (lf 16040681671) (lf 16040681671)) (node (lf 69826438324271) (lf 134150821412944) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 9597722761) (lf 3416479) (lf 1062940778772955174) (lf 9597722761)) (node (lf 11437512784544503480342) (lf 9150359766565317345310) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 136354476007624) (lf 1130511268005314572) (lf 136354476007624) (lf 136354476007624)) (node (lf 139104933028083) (lf 90169080578056) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10671546511) (lf 963877533244899358) (lf 15973417070) (lf 10671546511)) (node (lf 12685058221) (lf 7527136367765052981292) (lf 12685058221) (lf 12685058221)) (node (lf 1892581) (lf 738675561106538518) (lf 1892581) (lf 1892581)) (node (lf 1121531563521802424) (lf 91268860657676) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1044936279761125512) (lf 963882483530252364) (lf 135255500439656) (lf 1044936279761125512)) (node (lf 98531217821732469624815622) (lf 9298023803242437673012) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282196226605860044872) (lf 1062946279485440048) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3490079) (lf 972859992816402452) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211569) (lf 7305793440084505690132) (lf 77978150488493595035746308)) (node (lf 90673421238059478307651620) (lf 105563719991326) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12101532530700077023300) (lf 8855301946572114755638) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 109412288176133265261412394) (lf 138005085356148) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1122439) (lf 3473755) (lf 130851950936086) (lf 1122439)) (node (lf 1974449) (lf 139650862661696) (lf 1974449) (lf 1974449)) (node (lf 1513271053890756680) (lf 9298240000213807661152) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 62129856946281) (lf 15570526312) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5704687637) (lf 12080930868) (lf 118759067615280) (lf 5704687637)) (node (lf 136902151184567) (lf 8855256897381701435422) (lf 136902151184567) (lf 136902151184567)) (node (lf 2056403) (lf 792718756098211854) (lf 2056403) (lf 2056403)) (node (lf 66528440148023) (lf 8707745983091911983112) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 10773348927598900822020) (lf 819750800632234030) (lf 9076861041537218084932) (lf 10773348927598900822020)) (node (lf 12819292319) (lf 7379517380278345973806) (lf 12819292319) (lf 12819292319)) (node (lf 7852630117) (lf 882795697320525860) (lf 7852630117) (lf 7852630117)) (node (lf 1139548161054572732) (lf 1062968268711362572) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1089541) (lf 3359035) (lf 1098997066267262996) (lf 1089541)) (node (lf 26941189349391) (lf 11543412780) (lf 26941189349391) (lf 26941189349391)) (node (lf 1044953874296242312) (lf 9298122883533751631926) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 68726792429613) (lf 1130534361507938372) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 11610988683) (lf 3211625) (lf 96768029491236) (lf 11610988683)) (node (lf 11363464594523139899412) (lf 14362001492) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 12617996332616565440534) (lf 792718755695558664) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 132507057856689) (lf 16375832692) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 118208171532435) (lf 1597524) (lf 129754184122416) (lf 118208171532435)) (node (lf 417835) (lf 9371864810638310735902) (lf 417835) (lf 417835)) (node (lf 6510338135) (lf 16845488142) (lf 6510338135) (lf 6510338135)) (node (lf 135805995245751) (lf 1071975467697684488) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 12282355879) (lf 98966985932852) (lf 127557845188688) (lf 12282355879)) (node (lf 565315) (lf 9371846805035894243374) (lf 565315) (lf 565315)) (node (lf 9003074085041038983332) (lf 1130511269750145062) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3195139) (lf 8560027918612425900046) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11074117765) (lf 3293509) (lf 9076536757075279380502) (lf 11074117765)) (node (lf 131403384938639) (lf 136351119769646) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827939109294114947084) (lf 9371909865326282195008) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127590573) (lf 1107994370387132486) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1171595) (lf 3482023) (lf 9076861023945032040484) (lf 1171595)) (node (lf 9002857885867424759956) (lf 138554572243056) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798002144061571222) (lf 9127026696) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9224480056519836713138) (lf 8559955857719852957704) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 18790645768) (lf 16913031292) (lf 129754720993360) (lf 18790645768)) (node (lf 2056347) (lf 8264925065921484406828) (lf 2056347) (lf 2056347)) (node (lf 1585320401457348688) (lf 137998642053140) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 136905775554793) (lf 675616915288408076) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 11879620745) (lf 1116998271643877440) (lf 1062977069904658536) (lf 11879620745)) (node (lf 112713432342661) (lf 9298239972726016966702) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577847527) (lf 16845684774) (lf 16577847527) (lf 16577847527)) (node (lf 3162383) (lf 1062927584633421838) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4765048839) (lf 3244369) (lf 972886381230080022) (lf 4765048839)) (node (lf 11879702701) (lf 112162400469046) (lf 11879702701) (lf 11879702701)) (node (lf 14966907023) (lf 9372081006510169096264) (lf 14966907023) (lf 14966907023)) (node (lf 132507192090799) (lf 655387) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 11879440521) (lf 3359103) (lf 14496874534) (lf 11879440521)) (node (lf 135802102669479) (lf 783713202218582046) (lf 135802102669479) (lf 135802102669479)) (node (lf 761883) (lf 137998105182220) (lf 761883) (lf 761883)) (node (lf 139104933028021) (lf 972868788104249352) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 8191210140077751713934) (lf 1144003926154002462) (lf 9002902928456405270596) (lf 8191210140077751713934)) (node (lf 1564735) (lf 8855301941074556616748) (lf 1564735) (lf 1564735)) (node (lf 1876131) (lf 882790749182656534) (lf 1876131) (lf 1876131)) (node (lf 1024123) (lf 96766418878476) (lf 1024123) (lf 1024123))) (node (node (lf 3154485291) (lf 117653516222531) (lf 3154485291) (lf 3154485291)) (node (lf 13490512007) (lf 9298059832039456702516) (lf 13490512007) (lf 13490512007)) (node (lf 16175145191) (lf 1130538758212337712) (lf 16175145191) (lf 16175145191)) (node (lf 3227941) (lf 6125057704176870785044) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1335429) (lf 3227955) (lf 9076680871163843870740) (lf 1335429)) (node (lf 130303739125901) (lf 117658348077086) (lf 130303739125901) (lf 130303739125901)) (node (lf 110514274869385) (lf 7896107283534492270646) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943819) (lf 891820483057057819) (lf 16040943819) (lf 16040943819))) (node (node (lf 1646729) (lf 3375457) (lf 828753601907441700) (lf 1646729)) (node (lf 92487031301390908245950482) (lf 123158724870216) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14430134419) (lf 9372063014101892137072) (lf 14430134419) (lf 14430134419)) (node (lf 62129856913457) (lf 1130537662727225452) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 98966046916740) (lf 12214362166) (lf 1098975073886928944) (lf 98966046916740)) (node (lf 16711622837) (lf 7896071241543333707806) (lf 16711622837) (lf 16711622837)) (node (lf 9224371956932425629850) (lf 891797947900542990) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 113038991888536552793096246) (lf 891787498379329544) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 15369347237) (lf 900815593925050414) (lf 1044943972181082182) (lf 15369347237)) (node (lf 17114325151) (lf 8264961095818015064110) (lf 17114325151) (lf 17114325151)) (node (lf 7852564517) (lf 1044925283906158628) (lf 7852564517) (lf 7852564517)) (node (lf 14093884496544902529118) (lf 129751768203276) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 4630585349) (lf 3522875) (lf 9076861015148939018260) (lf 4630585349)) (node (lf 25841409253391) (lf 136350985551916) (lf 25841409253391) (lf 25841409253391)) (node (lf 15772262603) (lf 9372026953419035902006) (lf 15772262603) (lf 15772262603)) (node (lf 132507057873101) (lf 1130538759554515012) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13758734477) (lf 3359083) (lf 1062950678135930916) (lf 13758734477)) (node (lf 134702591025331) (lf 16912449620) (lf 134702591025331) (lf 134702591025331)) (node (lf 119311441748167) (lf 891797947497889800) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507124990128) (lf 828739306377019400) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 118209782210711) (lf 14362894422) (lf 891820490707484740) (lf 118209782210711)) (node (lf 1548459) (lf 8855401012569777553438) (lf 1548459) (lf 1548459)) (node (lf 6376054815) (lf 1130494775867523092) (lf 6376054815) (lf 6376054815)) (node (lf 135805189939383) (lf 9076842994153359736840) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 100617059360903) (lf 864791194952532022) (lf 1769552) (lf 100617059360903)) (node (lf 1614019) (lf 9371864819434403758126) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 137999850012710) (lf 7047274567) (lf 7047274567)) (node (lf 3416479) (lf 9076536752677232869390) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221798021) (lf 3227975) (lf 972874286601994262) (lf 13221798021)) (node (lf 8781505959783715651726) (lf 105565196386356) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 121509793800333) (lf 9372026958916594040896) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298240007368016167084) (lf 16845946950) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1302671) (lf 3408249) (lf 972874287675736102) (lf 1302671)) (node (lf 1499191) (lf 139654889193596) (lf 1499191) (lf 1499191)) (node (lf 123709622509769) (lf 698136016963354636) (lf 123709622509769) (lf 123709622509769)) (node (lf 68727329415253) (lf 7231799291609604079624) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1269907) (lf 783715955963707422) (lf 130856380727406) (lf 1269907)) (node (lf 4362575917) (lf 810742496564248620) (lf 4362575917) (lf 4362575917)) (node (lf 193520556802128) (lf 1062934734143586324) (lf 193520556802128) (lf 193520556802128)) (node (lf 136905775456441) (lf 6125057699778824273932) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 15637717129) (lf 109964249694280) (lf 1108015265201700972) (lf 15637717129)) (node (lf 918844288368394372) (lf 7379517383576880857140) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16577781927) (lf 1130511270421233712) (lf 16577781927) (lf 16577781927)) (node (lf 3375385) (lf 9076861011850404134926) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13355786375) (lf 3391829) (lf 1044917583902015510) (lf 13355786375)) (node (lf 16174686383) (lf 131953610063926) (lf 16174686383) (lf 16174686383)) (node (lf 130855441318030) (lf 9372062994310682837068) (lf 130855441318030) (lf 130855441318030)) (node (lf 17114734831) (lf 138004280311912) (lf 17114734831) (lf 17114734831))) (node (node (lf 1450125) (lf 3473791) (lf 118759605272624) (lf 1450125)) (node (lf 105015642742935) (lf 9371729702649489375262) (lf 105015642742935) (lf 105015642742935)) (node (lf 614427) (lf 1071941932861472780) (lf 614427) (lf 614427)) (node (lf 9298276040563618513076) (lf 792708306576998408) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 15033958558) (lf 878297596391964716) (lf 1044942872669454404) (lf 15033958558)) (node (lf 8523358271) (lf 9371846803936382615596) (lf 8523358271) (lf 8523358271)) (node (lf 1892515) (lf 137998776270870) (lf 1892515) (lf 1892515)) (node (lf 2089211) (lf 1062950676525318156) (lf 2089211) (lf 2089211))) (node (node (lf 11611234443) (lf 138549404860500) (lf 11611234443) (lf 11611234443)) (node (lf 8486466154191170060422) (lf 1135006070466052148) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136905372803301) (lf 138001864130628) (lf 136905372803301) (lf 136905372803301)) (node (lf 3162407) (lf 747678907372978196) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335431) (lf 3424565) (lf 108861583835156) (lf 1335431)) (node (lf 6936768500368374268044) (lf 138549069316126) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128107668906181) (lf 9371846809433940754486) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129722712141) (lf 107762542051396) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 11476770955) (lf 3490145) (lf 8560036937906308562980) (lf 11476770955)) (node (lf 12282388627) (lf 139651399532616) (lf 12282388627) (lf 12282388627)) (node (lf 12544308438262509879364) (lf 698136016694919176) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 62129722499121) (lf 1130538762238869612) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 2080563207) (lf 13423108168) (lf 1071975470382039088) (lf 2080563207)) (node (lf 499763) (lf 8265042151815214858270) (lf 499763) (lf 499763)) (node (lf 8389402717) (lf 118757658837006) (lf 8389402717) (lf 8389402717)) (node (lf 140204444672231) (lf 118756383260680) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 99517413499013) (lf 95663149309998) (lf 13288210502) (lf 99517413499013)) (node (lf 175926223028284) (lf 864786791604420654) (lf 175926223028284) (lf 175926223028284)) (node (lf 15638241477) (lf 1107975678689460260) (lf 15638241477) (lf 15638241477)) (node (lf 115457101795695841518534718) (lf 972859992413749262) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 2483200005) (lf 3440961) (lf 6125057705276382412822) (lf 2483200005)) (node (lf 91277957943850287122169894) (lf 100067235512366) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1679437) (lf 9371846814931498893376) (lf 1679437) (lf 1679437)) (node (lf 130307900154029) (lf 138001997496390) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 25840603750411) (lf 3162479) (lf 107763145932836) (lf 25840603750411)) (node (lf 101716973625493) (lf 136353804124246) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804250415303) (lf 118757658787848) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986913395) (lf 76974940848136) (lf 7986913395) (lf 7986913395))) (node (node (lf 963870386419851410) (lf 16107462768) (lf 1062957276547874884) (lf 963870386419851410)) (node (lf 1564843) (lf 8855446048566051340318) (lf 1564843) (lf 1564843)) (node (lf 17114603743) (lf 101165002088468) (lf 17114603743) (lf 17114603743)) (node (lf 9150697582724241866934) (lf 130851011411976) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 11208532105) (lf 100061195821110) (lf 1108013059601662032) (lf 11208532105)) (node (lf 1613893) (lf 1116988373153251374) (lf 1613893) (lf 1613893)) (node (lf 7449927719) (lf 1062940781927301158) (lf 7449927719) (lf 7449927719)) (node (lf 3383707) (lf 828759097989267470) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1543577607) (lf 3457353) (lf 118759605059606) (lf 1543577607)) (node (lf 35737416622125) (lf 117659824472116) (lf 35737416622125) (lf 35737416622125)) (node (lf 1062962225558880396) (lf 9298077857433082495048) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9298240007367613317292) (lf 129752774836304) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 96217938911367) (lf 3187075) (lf 882796791798988838) (lf 96217938911367)) (node (lf 11437260579116744491030) (lf 7379472335485979164702) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 123159866687688) (lf 747682759690207244) (lf 123159866687688) (lf 123159866687688)) (node (lf 66528305913909) (lf 8559964864919107715080) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10551816850382935736334) (lf 878307491057238046) (lf 15570763880) (lf 10551816850382935736334)) (node (lf 8389107757) (lf 7084369473998944649260) (lf 8389107757) (lf 8389107757)) (node (lf 843877) (lf 1107970730417373204) (lf 843877) (lf 843877)) (node (lf 136905641107641) (lf 7305649320498383061004) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 15637880969) (lf 1117002671837872200) (lf 16510550134) (lf 15637880969)) (node (lf 1630279) (lf 7379562419573154644020) (lf 1630279) (lf 1630279)) (node (lf 66528037642313) (lf 138000521101360) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522841) (lf 6493929535256949604372) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11208417415) (lf 3359063) (lf 10066984982) (lf 11208417415)) (node (lf 12953460909) (lf 109964048269376) (lf 12953460909) (lf 12953460909)) (node (lf 53331750395977) (lf 1135030259721961556) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203773485231) (lf 1769627) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3422740499) (lf 10603749406) (lf 12349472816) (lf 3422740499)) (node (lf 9076653869361651925142) (lf 8264952079822667284510) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810635) (lf 1107970729880502284) (lf 1810635) (lf 1810635)) (node (lf 1135043461982748852) (lf 891813890416492552) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 417827) (lf 900827139401121836) (lf 1107993268392165444) (lf 417827)) (node (lf 4228243487) (lf 9371909854331165917228) (lf 4228243487) (lf 4228243487)) (node (lf 1990851) (lf 1071941933532561430) (lf 1990851) (lf 1990851)) (node (lf 14020088513050675347548) (lf 891789697402585100) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 8633859947400709554314) (lf 1144031966183538774) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 40136939708425) (lf 9298167918430513791028) (lf 40136939708425) (lf 40136939708425)) (node (lf 16712016101) (lf 16845832272) (lf 16712016101) (lf 16712016101)) (node (lf 3326247) (lf 972874286467776532) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 90117) (lf 3408175) (lf 118759605043220) (lf 90117)) (node (lf 59926672416781) (lf 95668115193886) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535120437257) (lf 7527136373262611120182) (lf 44535120437257) (lf 44535120437257)) (node (lf 16712016073) (lf 129754721378412) (lf 16712016073) (lf 16712016073))) (node (node (lf 4899020807) (lf 3359067) (lf 127553416003606) (lf 4899020807)) (node (lf 16174686381) (lf 131954281152576) (lf 16174686381) (lf 16174686381)) (node (lf 1513262256791060552) (lf 9298239994716249522262) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 17114718383) (lf 1071984265065775208) (lf 17114718383) (lf 17114718383))) (node (node (lf 7748434236364146507923) (lf 11678277678) (lf 891809488611885104) (lf 7748434236364146507923)) (node (lf 12416639157) (lf 7527091324072197799966) (lf 12416639157) (lf 12416639157)) (node (lf 2056415) (lf 698140415144149006) (lf 2056415) (lf 2056415)) (node (lf 69827109511271) (lf 12349145096) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 1351717) (lf 1116987276527599660) (lf 8707908145663846449220) (lf 1351717)) (node (lf 12953575583) (lf 7379508373079091216430) (lf 12953575583) (lf 12953575583)) (node (lf 7852597349) (lf 747687708499165220) (lf 7852597349) (lf 7852597349)) (node (lf 139104664527069) (lf 1071933684510752780) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1335443) (lf 3424567) (lf 9932767252) (lf 1335443)) (node (lf 8707709976289488437388) (lf 105564659515436) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 972888033719779464) (lf 8265105215404137693238) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 68727060930637) (lf 1062957274601717828) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9887797121270128132100) (lf 3309923) (lf 972874287541518372) (lf 9887797121270128132100)) (node (lf 29140480991253) (lf 136353133035596) (lf 29140480991253) (lf 29140480991253)) (node (lf 1761367) (lf 1130493675550572552) (lf 1761367) (lf 1761367)) (node (lf 13577312604388730732592) (lf 1108016360619688046) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 30238650327059) (lf 13691805772) (lf 127555160834096) (lf 30238650327059)) (node (lf 516139) (lf 7896125284738862252062) (lf 516139) (lf 516139)) (node (lf 16980386013) (lf 1107970730014720014) (lf 16980386013) (lf 16980386013)) (node (lf 136905775308983) (lf 9127460872) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10846928735012479320070) (lf 1144009973803499566) (lf 9076861042636729712710) (lf 10846928735012479320070)) (node (lf 12953559225) (lf 900815588623450158) (lf 12953559225) (lf 12953559225)) (node (lf 16443547845) (lf 101166211096614) (lf 16443547845) (lf 16443547845)) (node (lf 1148555359906676926) (lf 7231862345302922264590) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 11074084997) (lf 3178821) (lf 8560027923010472411158) (lf 11074084997)) (node (lf 131403519221927) (lf 117659421818926) (lf 131403519221927) (lf 131403519221927)) (node (lf 59928551661581) (lf 8265105220901695832128) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091565) (lf 1071965573368102982) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1215997190170861574) (lf 3342703) (lf 14496858148) (lf 1215997190170861574)) (node (lf 134702322458773) (lf 138553498501216) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116066455) (lf 1130537656016338952) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443662515) (lf 7231790284410349322248) (lf 16443662515) (lf 16443662515))) (node (node (lf 153933104447496) (lf 16644595832) (lf 13289062470) (lf 153933104447496)) (node (lf 2056371) (lf 9372080983420424912926) (lf 2056371) (lf 2056371)) (node (lf 1826975) (lf 891797948303196180) (lf 1826975) (lf 1826975)) (node (lf 206716307161204) (lf 8559955859918876213260) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 15637880999) (lf 900827140743299136) (lf 15972810832) (lf 15637880999)) (node (lf 97926681115941660810297348) (lf 9150593962542034059310) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577798375) (lf 1107976778201088038) (lf 16577798375) (lf 16577798375)) (node (lf 3326217) (lf 882783597659455502) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4764852231) (lf 3490125) (lf 8781532967083465801750) (lf 4764852231)) (node (lf 1369155863667154990) (lf 139650057355316) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 13624729743) (lf 9371954905720602493000) (lf 13624729743) (lf 13624729743)) (node (lf 13503521126143666995246) (lf 138005084799056) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1171597) (lf 3441021) (lf 1071947978161913894) (lf 1171597)) (node (lf 101717107957911) (lf 7084333437505344225310) (lf 101717107957911) (lf 101717107957911)) (node (lf 778333) (lf 891797947766325260) (lf 778333) (lf 778333)) (node (lf 136905641320629) (lf 7231871349203642138632) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12819095703) (lf 1080950779504255006) (lf 16376070260) (lf 12819095703)) (node (lf 16980091061) (lf 864785692092792876) (lf 16980091061) (lf 16980091061)) (node (lf 1925349) (lf 747682760361295894) (lf 1925349) (lf 1925349)) (node (lf 9187586568371679461560) (lf 828759097855049740) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1044936280432230536) (lf 1080976071694614604) (lf 9076870070726705397868) (lf 1044936280432230536)) (node (lf 12027736550504384708614) (lf 8265042163909842763828) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13282196226605860028488) (lf 1071953478740197424) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3522847) (lf 8559964871516177481748) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1106053) (lf 3244337) (lf 882786896194338836) (lf 1106053)) (node (lf 90673421238059478307651596) (lf 109961766567966) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12101532530700077023240) (lf 9150449851752004452406) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16040960235) (lf 138005219573878) (lf 16040960235) (lf 16040960235))) (node (node (lf 13490004103) (lf 3490139) (lf 134150485868566) (lf 13490004103)) (node (lf 16174817457) (lf 112163608428616) (lf 16174817457) (lf 16174817457)) (node (lf 12396716473473078755400) (lf 9298276029010826690656) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129856946257) (lf 16846225512) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 98966046916740) (lf 12080144436) (lf 1044931877553176624) (lf 98966046916740)) (node (lf 16711622839) (lf 9297978755151535980574) (lf 16711622839) (lf 16711622839)) (node (lf 1728667) (lf 138001058480142) (lf 1728667) (lf 1728667)) (node (lf 69826975260727) (lf 9002893888271801679880) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 88255274414894044026257412) (lf 878301994572759086) (lf 129755526299716) (lf 88255274414894044026257412)) (node (lf 17114325175) (lf 7527091332868290822190) (lf 17114325175) (lf 17114325175)) (node (lf 7315693637) (lf 891802896575283236) (lf 7315693637) (lf 7315693637)) (node (lf 1139548160517701820) (lf 14496661516) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 872488965) (lf 3391803) (lf 14496727060) (lf 872488965)) (node (lf 26941189316623) (lf 117659287601196) (lf 26941189316623) (lf 26941189316623)) (node (lf 1663051) (lf 9298167919530025418806) (lf 1663051) (lf 1663051)) (node (lf 68726792233005) (lf 1098986071620747332) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13758472331) (lf 3228009) (lf 891813892295540772) (lf 13758472331)) (node (lf 11363716799950764785700) (lf 15033172052) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 12618104422856248672278) (lf 882780298318929928) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 132507124990184) (lf 16846323828) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 118209782145171) (lf 14362001443) (lf 130853695766576) (lf 118209782145171)) (node (lf 94905178124558540946620442) (lf 1080950779504394270) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8523620447) (lf 698140415546802196) (lf 8523620447) (lf 8523620447)) (node (lf 140204310323415) (lf 14496628744) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 11745419399) (lf 963877534721294388) (lf 129756868477008) (lf 11745419399)) (node (lf 581699) (lf 918829987132964910) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 891803996086911014) (lf 1892455) (lf 1892455)) (node (lf 3219847) (lf 8707601871202370748430) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221601413) (lf 3342661) (lf 90170020102166) (lf 13221601413)) (node (lf 7010555477762724118670) (lf 138550143057966) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130305886871749) (lf 9371954901322555981888) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307497500845) (lf 1130538759688732742) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11745222791) (lf 3277173) (lf 129753378816036) (lf 11745222791)) (node (lf 9002839869819446395028) (lf 139654083887216) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076770979996205891734) (lf 10402988040) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2007157) (lf 8707529810309797806088) (lf 2007157) (lf 2007157))) (node (node (lf 1269787) (lf 17046986878) (lf 130854232637520) (lf 1269787)) (node (lf 9224227824150015983770) (lf 9371729710346070769708) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 193520556818524) (lf 1044916484389953556) (lf 193520556818524) (lf 193520556818524)) (node (lf 136905775554777) (lf 972859992279531532) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 15637815461) (lf 1144019869408149568) (lf 1071984269159415912) (lf 15637815461)) (node (lf 125907571875973) (lf 9372026949020989390894) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040911047) (lf 101166882185264) (lf 16040911047) (lf 16040911047)) (node (lf 3211535) (lf 1071934784022380558) (lf 3211535) (lf 3211535)))) (node (node (node (lf 9597689991) (lf 3293521) (lf 8560181045397803286550) (lf 9597689991)) (node (lf 132503030849709) (lf 12214501430) (lf 132503030849709) (lf 132503030849709)) (node (lf 16040648847) (lf 963882476215369804) (lf 16040648847) (lf 16040648847)) (node (lf 140203907735783) (lf 1269840) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1450127) (lf 3383707) (lf 9076861025044543668262) (lf 1450127)) (node (lf 135802102669463) (lf 8264925058224903012382) (lf 135802102669463) (lf 135802102669463)) (node (lf 778323) (lf 118757658820620) (lf 778323) (lf 778323)) (node (lf 136905641205941) (lf 91268592222216) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1581215) (lf 1144001175226966046) (lf 9076689904751377694788) (lf 1581215)) (node (lf 4362592311) (lf 7527172396562072010796) (lf 4362592311) (lf 4362592311)) (node (lf 1925351) (lf 891797948437413910) (lf 1925351) (lf 1925351)) (node (lf 1040507) (lf 882806691430170636) (lf 1040507) (lf 1040507))) (node (node (lf 3154468875) (lf 131954482479188) (lf 3154468875) (lf 3154468875)) (node (lf 15503909063) (lf 9371846808334429126708) (lf 15503909063) (lf 15503909063)) (node (lf 136904835915977) (lf 11812429872) (lf 136904835915977) (lf 136904835915977)) (node (lf 3260709) (lf 6493992585651732906004) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1597573) (lf 3277107) (lf 107762072190996) (lf 1597573)) (node (lf 130304007577741) (lf 123155906297886) (lf 130304007577741) (lf 130304007577741)) (node (lf 128107668906183) (lf 8265042165009354391606) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040943787) (lf 891820488761327684) (lf 16040943787) (lf 16040943787))) (node (node (lf 1006739467) (lf 3408225) (lf 7231871364596804927524) (lf 1006739467)) (node (lf 12282405043) (lf 131954818023496) (lf 12282405043) (lf 12282405043)) (node (lf 16309182611) (lf 9372081028500401651824) (lf 16309182611) (lf 16309182611)) (node (lf 62129856716849) (lf 1108015258624950299) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 98966046916740) (lf 12886237248) (lf 11811815472) (lf 98966046916740)) (node (lf 16711688377) (lf 8265006123018195828766) (lf 16711688377) (lf 16711688377)) (node (lf 1810525) (lf 1130512367651176462) (lf 1810525) (lf 1810525)) (node (lf 140204444672243) (lf 972886380290555912) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 12148056197) (lf 900827139535339566) (lf 1062958370958999622) (lf 12148056197)) (node (lf 1581121) (lf 9297978763947629002798) (lf 1581121) (lf 1581121)) (node (lf 6778560549) (lf 1062939682415673380) (lf 6778560549) (lf 6778560549)) (node (lf 14093884496544902529086) (lf 6051198666989325418510) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1409392645) (lf 3350935) (lf 129752305074196) (lf 1409392645)) (node (lf 61026049810447) (lf 138550008840236) (lf 61026049810447) (lf 61026049810447)) (node (lf 13758980235) (lf 9372080996614564446262) (lf 13758980235) (lf 13758980235)) (node (lf 132507057873069) (lf 13154607172) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 112711552835717) (lf 3391851) (lf 12349374500) (lf 112711552835717)) (node (lf 99517816152213) (lf 17046683732) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441748119) (lf 85221278613512) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507124957360) (lf 630578719991365640) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 118209782145159) (lf 15033720928) (lf 107764488208452) (lf 118209782145159)) (node (lf 1548443) (lf 9150548917749667250206) (lf 1548443) (lf 1548443)) (node (lf 8523603999) (lf 792714901499109396) (lf 8523603999) (lf 8523603999)) (node (lf 9372063017957968363734) (lf 127552476479496) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 8486322024707295297670) (lf 900819991971561526) (lf 1062977062656868432) (lf 8486322024707295297670)) (node (lf 1630403) (lf 963865983540953134) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 118758397141030) (lf 7047274535) (lf 7047274535)) (node (lf 3449251) (lf 90169483231246) (lf 3449251) (lf 3449251)))) (node (node (node (lf 7231862348606289805445) (lf 3293511) (lf 96767089967126) (lf 7231862348606289805445)) (node (lf 8781505959783715618958) (lf 109963242962996) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130305886822541) (lf 9372062987713613070400) (lf 130305886822541) (lf 130305886822541)) (node (lf 8855504637150434525356) (lf 14496784464) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1433743) (lf 3424633) (lf 96768163708966) (lf 1433743)) (node (lf 65424633258023) (lf 6420241643651337650206) (lf 65424633258023) (lf 65424633258023)) (node (lf 136904298930391) (lf 698139315498287116) (lf 136904298930391) (lf 136904298930391)) (node (lf 68727597867093) (lf 7305586267904576503816) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1269899) (lf 878297595452440606) (lf 1769656) (lf 1269899)) (node (lf 8389140541) (lf 9150395803058917769260) (lf 8389140541) (lf 8389140541)) (node (lf 15101321433) (lf 1071941933398343700) (lf 15101321433) (lf 15101321433)) (node (lf 136905775325369) (lf 6493992581253686394892) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12416589961) (lf 1080973872671359048) (lf 15839461484) (lf 12416589961)) (node (lf 8412634141899923931268) (lf 7527091336166825705524) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15503777959) (lf 891809493645049904) (lf 15503777959) (lf 15503777959)) (node (lf 3408153) (lf 129751902421006) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10134610055) (lf 3424597) (lf 1062931982679932950) (lf 10134610055)) (node (lf 12953460911) (lf 136351656640566) (lf 12953460911) (lf 12953460911)) (node (lf 130856783528078) (lf 9372081008709192351820) (lf 130856783528078) (lf 130856783528078)) (node (lf 140203907735727) (lf 129756868862060) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1450121) (lf 3506559) (lf 1062950678941237296) (lf 1450121)) (node (lf 135801968320663) (lf 7084360459103108497438) (lf 135801968320663) (lf 135801968320663)) (node (lf 104576584825608356753915930) (lf 1130534357749841932) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1135043461982863540) (lf 972874285662470152) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 303139) (lf 810742501865848876) (lf 1062957271447371844) (lf 303139)) (node (lf 4228309039) (lf 9371864818334892130348) (lf 4228309039) (lf 4228309039)) (node (lf 1990891) (lf 1044920335768289302) (lf 1990891) (lf 1990891)) (node (lf 2056435) (lf 12349177868) (lf 2056435) (lf 2056435))) (node (node (lf 15772000427) (lf 138551552344148) (lf 15772000427) (lf 15772000427)) (node (lf 1646665) (lf 8265105214304626065460) (lf 1646665) (lf 1646665)) (node (lf 132506789388489) (lf 108864000450630) (lf 132506789388489) (lf 132506789388489)) (node (lf 3211559) (lf 91269397528596) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597575) (lf 3506485) (lf 118757188567060) (lf 1597575)) (node (lf 8707709976289488486564) (lf 139648580960286) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 119310502109321) (lf 7896125297933001785398) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129722712109) (lf 138001863278660) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 11476787339) (lf 3514795) (lf 9076545771971115532324) (lf 11476787339)) (node (lf 16308953267) (lf 13690896460) (lf 16308953267) (lf 16308953267)) (node (lf 12544200348022960848916) (lf 1130484879457419272) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 62129454063665) (lf 15838961772) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3691241495) (lf 13422362691) (lf 1098997068146311216) (lf 3691241495)) (node (lf 499755) (lf 8855337962174994251806) (lf 499755) (lf 499755)) (node (lf 6241820749) (lf 1044920335231418382) (lf 6241820749) (lf 6241820749)) (node (lf 140204444672215) (lf 1044909887320621064) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 125906229502117) (lf 1080959579020197934) (lf 1044953874094161990) (lf 125906229502117)) (node (lf 1441187619047702576) (lf 7896071250339426730030) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15638241445) (lf 11007123492) (lf 15638241445) (lf 15638241445)) (node (lf 140204310388927) (lf 82472901722126) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 4630683653) (lf 3473729) (lf 6493992586751244533782) (lf 4630683653)) (node (lf 91277957880799342247591950) (lf 105564793733166) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 59928551710789) (lf 918839882737614912) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104396091621) (lf 118760543928347) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9961448981879698046982) (lf 3211631) (lf 972886382169604132) (lf 9961448981879698046982)) (node (lf 134702591025317) (lf 138552827412566) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441649815) (lf 138003205914632) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852679219) (lf 78074452492296) (lf 7852679219) (lf 7852679219))) (node (node (lf 963870385950048390) (lf 16107044931) (lf 1107993272821661764) (lf 963870385950048390)) (node (lf 1564827) (lf 9371954882630858309662) (lf 1564827) (lf 1564827)) (node (lf 1827031) (lf 101165472841748) (lf 1827031) (lf 1827031)) (node (lf 9372063017957162926262) (lf 134149546344456) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 15637733541) (lf 963870386754863158) (lf 15570108496) (lf 15637733541)) (node (lf 46734412161093) (lf 1135002771931168814) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986798663) (lf 1071947981182058534) (lf 7986798663) (lf 7986798663)) (node (lf 3178761) (lf 792711605111881742) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617319431) (lf 3539273) (lf 12349259798) (lf 2617319431)) (node (lf 62125695688749) (lf 123157382692916) (lf 62125695688749) (lf 62125695688749)) (node (lf 1062970472097464460) (lf 9371864833728054919240) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1957999) (lf 138004547862608) (lf 1957999) (lf 1957999))) (node (node (lf 10671480967) (lf 3219847) (lf 107763280150566) (lf 10671480967)) (node (lf 11437512784544503578662) (lf 7527046288075924013086) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136354476007638) (lf 792718755963994124) (lf 136354476007638) (lf 136354476007638)) (node (lf 68727329169461) (lf 8707538817509052563464) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10551960965571011592206) (lf 900809546275553310) (lf 1071986466035187820) (lf 10551960965571011592206)) (node (lf 12953559221) (lf 7527091331768779194412) (lf 12953559221) (lf 12953559221)) (node (lf 876645) (lf 1130538756333289492) (lf 876645) (lf 876645)) (node (lf 136904835801273) (lf 972867688861040652) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 828759099600830600) (lf 1144024267454660680) (lf 8781713156148537688168) (lf 828759099600830600)) (node (lf 56630687899719) (lf 864790090139303988) (lf 56630687899719) (lf 56630687899719)) (node (lf 13282196226605860044900) (lf 118759068229680) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3359007) (lf 828744804740546580) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355901063) (lf 3408215) (lf 1044953870872936470) (lf 13355901063)) (node (lf 1450157) (lf 112163071557696) (lf 1450157) (lf 1450157)) (node (lf 62127843418185) (lf 1144037459110920276) (lf 62127843418185) (lf 62127843418185)) (node (lf 16040943791) (lf 1769595) (lf 16040943791) (lf 16040943791))) (node (node (lf 10134659219) (lf 13087522846) (lf 7305793455477668479024) (lf 10134659219)) (node (lf 9076626847213796245654) (lf 9150395795362336374814) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056413) (lf 1130538755796418572) (lf 2056413) (lf 2056413)) (node (lf 2023543) (lf 101164197216264) (lf 2023543) (lf 2023543))) (node (node (lf 1351843) (lf 918828892922937388) (lf 13153992772) (lf 1351843)) (node (lf 8523341871) (lf 9298167914032467279916) (lf 8523341871) (lf 8523341871)) (node (lf 1990819) (lf 1130534358420930582) (lf 1990819) (lf 1990819)) (node (lf 14020088513050675347516) (lf 108861046964236) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1417261) (lf 1135039060579942512) (lf 1417261) (lf 1417261)) (node (lf 57729796874311) (lf 9371954894725486215220) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638241481) (lf 14497022107) (lf 15638241481) (lf 15638241481)) (node (lf 3375405) (lf 96766955749396) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 90119) (lf 3457327) (lf 1062950677062189076) (lf 90119)) (node (lf 59926403915789) (lf 98966650126366) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259970569) (lf 7896071254737473241142) (lf 57729259970569) (lf 57729259970569)) (node (lf 9150666052579048063176) (lf 130854233006190) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 4899020805) (lf 3391835) (lf 9076861016248450646038) (lf 4899020805)) (node (lf 1581233) (lf 136352327729216) (lf 1581233) (lf 1581233)) (node (lf 1513271052884082760) (lf 9372026971011221946454) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 9372026984762366017710) (lf 1099005862830047336) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1220629) (lf 11677491246) (lf 8560181059691454447664) (lf 1220629)) (node (lf 136901614297269) (lf 819741999237611550) (lf 136901614297269) (lf 136901614297269)) (node (lf 1826971) (lf 738675560569667598) (lf 1826971) (lf 1826971)) (node (lf 69827109511255) (lf 882780299124572168) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 55528894341157) (lf 1135001675037114412) (lf 9076843027138708570180) (lf 55528894341157)) (node (lf 17114341567) (lf 9150395804158429397038) (lf 17114341567) (lf 17114341567)) (node (lf 7047258181) (lf 792723704772952100) (lf 7047258181) (lf 7047258181)) (node (lf 1139548161054703836) (lf 9395896332) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1597587) (lf 3506487) (lf 1044953870738718740) (lf 1597587)) (node (lf 1433647) (lf 109962706092076) (lf 1433647) (lf 1433647)) (node (lf 1044945627757707400) (lf 8855401025763917086774) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 68727060930605) (lf 1130533261996294212) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1207006484530044938) (lf 3342691) (lf 8560081973902582349860) (lf 1207006484530044938)) (node (lf 64324987412517) (lf 138552156323916) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426780905495) (lf 747682759421771784) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507192107241) (lf 1130538762373087342) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 47832447049751) (lf 1335380) (lf 8781713125362212110384) (lf 47832447049751)) (node (lf 516123) (lf 8855355976573503766558) (lf 516123) (lf 516123)) (node (lf 16980353229) (lf 1130538755930636302) (lf 16980353229) (lf 16980353229)) (node (lf 140204310421719) (lf 1044953869933412360) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10847144907794593103878) (lf 1144021519413788718) (lf 129755660517446) (lf 10847144907794593103878)) (node (lf 12953526449) (lf 8855337970971087274030) (lf 12953526449) (lf 12953526449)) (node (lf 16443547813) (lf 138001058676774) (lf 16443547813) (lf 16443547813)) (node (lf 9408965512754617893054) (lf 7305649321597894688782) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13221568645) (lf 3195205) (lf 8781388851895389683734) (lf 13221568645)) (node (lf 131403384971431) (lf 123156980039726) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344827939109294114947140) (lf 8855401031261475225664) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057627309) (lf 1130534361642156102) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10671480971) (lf 3375473) (lf 8781695104366632828964) (lf 10671480971)) (node (lf 6936804533563976614036) (lf 139653010145376) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798002144061571270) (lf 1107970729612066824) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577880275) (lf 7305577260705321746440) (lf 16577880275) (lf 16577880275))) (node (node (lf 18790662164) (lf 16912769148) (lf 14497022032) (lf 18790662164)) (node (lf 1400987) (lf 6715398563727063498796) (lf 1400987) (lf 1400987)) (node (lf 17114587295) (lf 1130512368053829652) (lf 17114587295) (lf 17114587295)) (node (lf 206716307161192) (lf 81373255860236) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 15637733513) (lf 918839888039215168) (lf 16375513168) (lf 15637733513)) (node (lf 97926681115943859833552900) (lf 9298167915131978907694) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638257863) (lf 1130538757541249062) (lf 15638257863) (lf 15638257863)) (node (lf 3195149) (lf 107761669537806) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2617434119) (lf 3178833) (lf 107762206408726) (lf 2617434119)) (node (lf 11879702701) (lf 105565330604086) (lf 11879702701) (lf 11879702701)) (node (lf 16040681615) (lf 9298239987019668127816) (lf 16040681615) (lf 16040681615)) (node (lf 140203907735787) (lf 135250333057104) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 11879440525) (lf 3506557) (lf 11140726822) (lf 11879440525)) (node (lf 105015777091735) (lf 7379481342685233922078) (lf 105015777091735) (lf 105015777091735)) (node (lf 761939) (lf 1130512367516958732) (lf 761939) (lf 761939)) (node (lf 139104664576181) (lf 7305658325498614562824) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14966579351) (lf 1080971123556745246) (lf 891820483728162884) (lf 14966579351)) (node (lf 16980091053) (lf 7896071249239915102252) (lf 16980091053) (lf 16980091053)) (node (lf 1990885) (lf 1130494776001740822) (lf 1990885) (lf 1990885)) (node (lf 1121531562716496056) (lf 792710505600253964) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1044936280432214152) (lf 1080976073842098252) (lf 9076897092324469669996) (lf 1044936280432214152)) (node (lf 14430052551) (lf 8855337974269622157364) (lf 14430052551) (lf 14430052551)) (node (lf 136905372803303) (lf 1130534360165761072) (lf 136905372803303) (lf 136905372803303)) (node (lf 3178789) (lf 8707538824106122330132) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138821) (lf 3326257) (lf 972885281584218132) (lf 1138821)) (node (lf 90673421238057828838834188) (lf 112160789856286) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 119310502125765) (lf 9371810780636921724982) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906726091) (lf 1507451) (lf 15906726091) (lf 15906726091))) (node (node (lf 1122437) (lf 3539291) (lf 135249997512726) (lf 1122437)) (node (lf 1466419) (lf 13422461000) (lf 1466419) (lf 1466419)) (node (lf 5839167571) (lf 9372063005305799114848) (lf 5839167571) (lf 5839167571)) (node (lf 62129856946225) (lf 1071986464089030764) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10000416900) (lf 13087703092) (lf 1062946276331094064) (lf 10000416900)) (node (lf 12953526453) (lf 9371765731446508404766) (lf 12953526453) (lf 12953526453)) (node (lf 2056395) (lf 882790748645785614) (lf 2056395) (lf 2056395)) (node (lf 69826975162423) (lf 9076680864566774104072) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 12148121765) (lf 864786796906020910) (lf 130855037943876) (lf 12148121765)) (node (lf 12819226783) (lf 819750795330633774) (lf 12819226783) (lf 12819226783)) (node (lf 7315693605) (lf 1130512369127571492) (lf 7315693605) (lf 7315693605)) (node (lf 9335178535360133824700) (lf 8707908114877520871436) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1409359877) (lf 3473723) (lf 8707908119275567382548) (lf 1409359877)) (node (lf 61026184060967) (lf 123156845821996) (lf 61026184060967) (lf 61026184060967)) (node (lf 7181279307) (lf 9371954895824997842998) (lf 7181279307) (lf 7181279307)) (node (lf 110016382146554406048989228) (lf 1130537660042870852) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 11610988677) (lf 3309929) (lf 118759605174308) (lf 11610988677)) (node (lf 11363716799950764785684) (lf 16107044948) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 12618104419007622332438) (lf 882790748243132424) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1085498367919587504) (lf 16846340214) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 100615985488007) (lf 14362632278) (lf 134152230699056) (lf 100615985488007)) (node (lf 1564861) (lf 1134993975838146590) (lf 1564861) (lf 1564861)) (node (lf 6510338079) (lf 738675560972320788) (lf 6510338079) (lf 6510338079)) (node (lf 140204310323383) (lf 8707908112678497615880) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 15503581351) (lf 1116991674574110772) (lf 130856380121168) (lf 15503581351)) (node (lf 614467) (lf 9150503890549486485550) (lf 614467) (lf 614467)) (node (lf 7449944167) (lf 1130512369261789222) (lf 7449944167) (lf 7449944167)) (node (lf 3326211) (lf 8781388847497343172622) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11074183301) (lf 3162439) (lf 7305658333195195957270) (lf 11074183301)) (node (lf 8781505959783715651750) (lf 139649654702126) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 112713566560397) (lf 9150666030031676768320) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127393965) (lf 13288824902) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1171591) (lf 3252619) (lf 828759099599880230) (lf 1171591)) (node (lf 9002857884217955877012) (lf 138555109113976) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061472918) (lf 9127813128) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528306159701) (lf 9076464691784659927048) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 253979) (lf 17046683715) (lf 1507408) (lf 253979)) (node (lf 1548349) (lf 7084360466799689891884) (lf 1548349) (lf 1548349)) (node (lf 1585320401457348688) (lf 1044920335634071572) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 136905775554745) (lf 8559964867118130970636) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12416491657) (lf 918844288233209928) (lf 1099005866923688040) (lf 12416491657)) (node (lf 125907840311429) (lf 9372080992216517935150) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040911015) (lf 138001058758704) (lf 16040911015) (lf 16040911015)) (node (lf 3244303) (lf 9530114062) (lf 3244303) (lf 3244303)))) (node (node (node (lf 10134560903) (lf 3342673) (lf 108861718052886) (lf 10134560903)) (node (lf 12953460911) (lf 117659958689846) (lf 12953460911) (lf 12953460911)) (node (lf 130856783528134) (lf 1135019264605585484) (lf 130856783528134) (lf 130856783528134)) (node (lf 16175194343) (lf 2056272) (lf 16175194343) (lf 16175194343))) (node (node (lf 1155209) (lf 3408255) (lf 129753513033766) (lf 1155209)) (node (lf 100617327796375) (lf 8855220868584682405918) (lf 100617327796375) (lf 100617327796375)) (node (lf 1007711) (lf 1044920335097200652) (lf 1007711) (lf 1007711)) (node (lf 139104664461493) (lf 7231916385199915925512) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1843359) (lf 1144021518340046878) (lf 108864805060676) (lf 1843359)) (node (lf 4362592303) (lf 8855337969871575646252) (lf 4362592303) (lf 4362592303)) (node (lf 1990887) (lf 1130512368188047382) (lf 1990887) (lf 1990887)) (node (lf 1007723) (lf 101164465651724) (lf 1007723) (lf 1007723))) (node (node (lf 7181033515) (lf 136350381572180) (lf 7181033515) (lf 7181033515)) (node (lf 14430036103) (lf 7896125296833490157620) (lf 14430036103) (lf 14430036103)) (node (lf 16712016103) (lf 16845766704) (lf 16712016103) (lf 16712016103)) (node (lf 3309861) (lf 7305649324896429572116) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138823) (lf 3375413) (lf 891794095449096212) (lf 1138823)) (node (lf 130304812884133) (lf 131951999451166) (lf 130304812884133) (lf 130304812884133)) (node (lf 119310502125705) (lf 8855337975369133785142) (lf 119310502125705) (lf 119310502125705)) (node (lf 9224444023324234301610) (lf 1130512371275055172) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2885804043) (lf 3440993) (lf 7305658340891777351716) (lf 2885804043)) (node (lf 12148170899) (lf 136352864600136) (lf 12148170899) (lf 12148170899)) (node (lf 1089988771729391762) (lf 96767426125872) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 62129722695761) (lf 1108015261108060268) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12080816260) (lf 12885450816) (lf 1044953872617766960) (lf 12080816260)) (node (lf 1116998273120780468) (lf 8855301933377975222302) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 6510321749) (lf 85221681266702) (lf 6510321749) (lf 6510321749)) (node (lf 136905775538391) (lf 9002902895471056437256) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 15369412773) (lf 918829992434565166) (lf 1098987168514834502) (lf 15369412773)) (node (lf 1441187619047702576) (lf 9371765740242601426990) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15906709733) (lf 1071946881670430756) (lf 15906709733) (lf 15906709733)) (node (lf 14093884496544902398014) (lf 81373390077966) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 2483134469) (lf 3375425) (lf 134150351650836) (lf 2483134469)) (node (lf 34637770711055) (lf 139649520484396) (lf 34637770711055) (lf 34637770711055)) (node (lf 1925323) (lf 8855337980866691924032) (lf 1925323) (lf 1925323)) (node (lf 139104127639757) (lf 16845930564) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 918828891447050372) (lf 3195245) (lf 7305793448880598712356) (lf 918828891447050372)) (node (lf 134702322573477) (lf 123159664394326) (lf 134702322573477) (lf 134702322573477)) (node (lf 122610110881991) (lf 137997836746760) (lf 122610110881991) (lf 122610110881991)) (node (lf 132506990739632) (lf 972854494452875272) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 819742003734659206) (lf 15033172035) (lf 118760410644548) (lf 819742003734659206)) (node (lf 2056381) (lf 9298122870339612098590) (lf 2056381) (lf 2056381)) (node (lf 15101321431) (lf 792718756500865044) (lf 15101321431) (lf 15101321431)) (node (lf 9372063017957968363702) (lf 9076861008551869251592) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 11879637157) (lf 900827140072210486) (lf 1071984262045827152) (lf 11879637157)) (node (lf 1663171) (lf 1008901980485746734) (lf 1663171) (lf 1663171)) (node (lf 7986864231) (lf 138003206160422) (lf 7986864231) (lf 7986864231)) (node (lf 3482023) (lf 747675608838094862) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1105927) (lf 3342663) (lf 882806692101259286) (lf 1105927)) (node (lf 8781505959233624260750) (lf 112162266251316) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1062970472097464516) (lf 9372081002112122585152) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9298240007368015970476) (lf 16846094416) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 96217938911371) (lf 3449251) (lf 101166210482214) (lf 96217938911371)) (node (lf 65424633258007) (lf 6715389548831227346974) (lf 65424633258007) (lf 65424633258007)) (node (lf 136903762043081) (lf 698140415009931276) (lf 136903762043081) (lf 136903762043081)) (node (lf 68727597867061) (lf 675614716265152520) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1302559) (lf 819744752982736926) (lf 1062977067757174888) (lf 1302559)) (node (lf 4094074925) (lf 9297969755648862617644) (lf 4094074925) (lf 4094074925)) (node (lf 15101305049) (lf 1130534358286712852) (lf 15101305049) (lf 15101305049)) (node (lf 136905641238745) (lf 828752500785184780) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 15637881009) (lf 1080973874818842696) (lf 1099009165458571374) (lf 15637881009)) (node (lf 1026930679425286276) (lf 9150404814656219037748) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076870068535266164902) (lf 1130512369932877872) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424537) (lf 130851414065166) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11208351879) (lf 3490133) (lf 1071939182068891670) (lf 11208351879)) (node (lf 132504104607919) (lf 138550679928886) (lf 132504104607919) (lf 132504104607919)) (node (lf 130856783495310) (lf 1117010363385823316) (lf 130856783495310) (lf 130856783495310)) (node (lf 16175194287) (lf 130856380489838) (lf 16175194287) (lf 16175194287))) (node (node (lf 96766553849992) (lf 3539327) (lf 1071957878195994672) (lf 96766553849992)) (node (lf 7010591510958326464662) (lf 7379508364282998194206) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827037) (lf 1098963530625744908) (lf 1827037) (lf 1827037)) (node (lf 1117027414004498612) (lf 96766150443016) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 319523) (lf 864785697394393132) (lf 1071964470836330564) (lf 319523)) (node (lf 4228309023) (lf 8265105209906579554348) (lf 4228309023) (lf 4228309023)) (node (lf 1925315) (lf 1130531059885998102) (lf 1925315) (lf 1925315)) (node (lf 2056427) (lf 972885281047347212) (lf 2056427) (lf 2056427))) (node (node (lf 11745452171) (lf 1080981565829988419) (lf 11745452171) (lf 11745452171)) (node (lf 44535120453701) (lf 9150548929844295155764) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175145189) (lf 138001998348358) (lf 16175145189) (lf 16175145189)) (node (lf 3227943) (lf 828759098391920660) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204363) (lf 3522869) (lf 1044916484390387732) (lf 1204363)) (node (lf 8707655931444491223180) (lf 95669054717996) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128106595131529) (lf 8855355989767643299894) (lf 128106595131529) (lf 128106595131529)) (node (lf 68726792478797) (lf 118760409694235) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 7453250302387237781643) (lf 3539297) (lf 828759099465662500) (lf 7453250302387237781643)) (node (lf 16308920467) (lf 117661435084876) (lf 16308920467) (lf 16308920467)) (node (lf 12544308438262509879316) (lf 698140414741495816) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 13577312605488510992464) (lf 16846258284) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5838725143) (lf 13423370312) (lf 14496956464) (lf 5838725143)) (node (lf 499739) (lf 9150485867354883948574) (lf 499739) (lf 499739)) (node (lf 8389369941) (lf 1062934733740933134) (lf 8389369941) (lf 8389369941)) (node (lf 140204444672183) (lf 1062924286098538504) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 125906229436549) (lf 1080971124630487086) (lf 14497136710) (lf 125906229436549)) (node (lf 175926223028272) (lf 8265006131814288850990) (lf 175926223028272) (lf 175926223028272)) (node (lf 16443613413) (lf 16845668388) (lf 16443613413) (lf 16443613413)) (node (lf 1148555360443678942) (lf 6125057700878335901710) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 4630814725) (lf 3506497) (lf 828752501456273430) (lf 4630814725)) (node (lf 91277957943850287122169870) (lf 109962840309806) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 59928820162629) (lf 9150503900445091135552) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057823949) (lf 118760544624710) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1215988393071165446) (lf 3244399) (lf 8560181053094384680996) (lf 1215988393071165446)) (node (lf 134702591025301) (lf 139652339056726) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804250415255) (lf 1044920334828765192) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986896947) (lf 5534689829625983565832) (lf 7986896947) (lf 7986896947))) (node (node (lf 963870386419851398) (lf 16107724912) (lf 13154844740) (lf 963870386419851398)) (node (lf 2056383) (lf 9150666011339979096094) (lf 2056383) (lf 2056383)) (node (lf 17114587351) (lf 101165002874900) (lf 17114587351) (lf 17114587351)) (node (lf 9372058511608756486326) (lf 135249057988616) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 12416589991) (lf 963877534855512118) (lf 1071986461069115472) (lf 12416589991)) (node (lf 55531042086981) (lf 8855401021365870575662) (lf 55531042086981) (lf 55531042086981)) (node (lf 7986798631) (lf 1130534359494672422) (lf 7986798631) (lf 7986798631)) (node (lf 3211529) (lf 972874286065123342) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764803079) (lf 3375437) (lf 882787995705966614) (lf 4764803079)) (node (lf 62126769446959) (lf 131953475846196) (lf 62126769446959) (lf 62126769446959)) (node (lf 8707854107422429315212) (lf 1080973869248577608) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856929839) (lf 130852286480464) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 11745222791) (lf 3375485) (lf 891803991053746214) (lf 11745222791)) (node (lf 11437512784544503578646) (lf 8264916051025648255006) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136354006221000) (lf 101165472776204) (lf 136354006221000) (lf 136354006221000)) (node (lf 112434676557187077582389332) (lf 82472499068936) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10551960982613777399830) (lf 900827138461597726) (lf 1108015263054217324) (lf 10551960982613777399830)) (node (lf 12953559213) (lf 7896026213243641315372) (lf 12953559213) (lf 12953559213)) (node (lf 843843) (lf 10403086356) (lf 843843) (lf 843843)) (node (lf 1121531563521933528) (lf 8560027917512914272268) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1044936280432230564) (lf 1144024269602144328) (lf 9076861061328427384936) (lf 1044936280432230564)) (node (lf 12027664485213765386246) (lf 7896071253637961613364) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 13282160193960349040712) (lf 138003206242352) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3408159) (lf 7231799298206673846292) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13356032135) (lf 3424599) (lf 1062968269382451222) (lf 13356032135)) (node (lf 16174686381) (lf 12885590080) (lf 16174686381) (lf 16174686381)) (node (lf 62128917192781) (lf 1117024657037197396) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114718439) (lf 2056408) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161191059) (lf 11544059948) (lf 882802289357127728) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 9297969747952281223198) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810587) (lf 16845471756) (lf 1810587) (lf 1810587)) (node (lf 69827109511283) (lf 118759604944904) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 1368227) (lf 918841537910636588) (lf 1044953873959944260) (lf 1368227)) (node (lf 8523341855) (lf 9150666019036560490540) (lf 8523341855) (lf 8523341855)) (node (lf 8929278100447367282850) (lf 1130538756467507222) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 14020088513050675216444) (lf 118756651696140) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 26941055131685) (lf 1135043456478969976) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535120453641) (lf 9150666023434607001652) (lf 44535120453641) (lf 44535120453641)) (node (lf 136905372803273) (lf 16846094520) (lf 136905372803273) (lf 136905372803273)) (node (lf 3391789) (lf 882806691967041556) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 155659) (lf 3178801) (lf 12349243412) (lf 155659)) (node (lf 90671650296583557193433100) (lf 100066161770526) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 57729796874249) (lf 8265006136212335362102) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449976939) (lf 138004682702958) (lf 7449976939) (lf 7449976939))) (node (node (lf 1188989884648439812) (lf 3440987) (lf 129752439291926) (lf 1188989884648439812)) (node (lf 16174817457) (lf 138551351017536) (lf 16174817457) (lf 16174817457)) (node (lf 1513271053890756684) (lf 9298276023513268551766) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 1974385) (lf 1108013062084804712) (lf 1974385) (lf 1974385))) (node (node (lf 3556941829) (lf 13087653934) (lf 108863462883376) (lf 3556941829)) (node (lf 12953526455) (lf 8264961087021922041886) (lf 12953526455) (lf 12953526455)) (node (lf 1728715) (lf 747682759824424974) (lf 1728715) (lf 1728715)) (node (lf 69827109511223) (lf 972885280778911752) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10773348923200854310916) (lf 1135014320024813612) (lf 127556503011396) (lf 10773348923200854310916)) (node (lf 12819292335) (lf 7084369475098456277038) (lf 12819292335) (lf 12819292335)) (node (lf 7047258149) (lf 101166076878884) (lf 7047258149) (lf 7047258149)) (node (lf 1139548161054703804) (lf 1044953870201847820) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 7158066364012550996100) (lf 3522871) (lf 1062968269248233492) (lf 7158066364012550996100)) (node (lf 26941189349415) (lf 112161729380396) (lf 26941189349415) (lf 26941189349415)) (node (lf 1044953874296258696) (lf 9150548930943806783542) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 62129722466349) (lf 1071964473856475204) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1207006484530044932) (lf 3178857) (lf 8781442902787499622436) (lf 1207006484530044932)) (node (lf 64324987297813) (lf 139651667968076) (lf 64324987297813) (lf 64324987297813)) (node (lf 12618104422856248672326) (lf 1130494775062216712) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 132507192107185) (lf 16846274670) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 100615985488019) (lf 688195) (lf 9076861030542101807152) (lf 100615985488019)) (node (lf 1007679) (lf 9150503881753393463326) (lf 1007679) (lf 1007679)) (node (lf 1826911) (lf 10403037198) (lf 1826911) (lf 1826911)) (node (lf 140204310421687) (lf 1062968268442927112) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10847144912192639614982) (lf 864790095440904244) (lf 135253218738246) (lf 10847144912192639614982)) (node (lf 869299194305118384) (lf 9298059828740921819182) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15369543845) (lf 882796796832153638) (lf 15369543845) (lf 15369543845)) (node (lf 3162371) (lf 972867688995258382) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000375941) (lf 3227973) (lf 9002749780780306956310) (lf 10000375941)) (node (lf 131403384971407) (lf 131953073193006) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344237589254090412032012) (lf 9150548936441364922432) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127590605) (lf 1130537660177088582) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11745222795) (lf 3457393) (lf 127554355527716) (lf 11745222795)) (node (lf 9002857885867424759972) (lf 136355548954736) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8191327264458147414166) (lf 1130538755527983112) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577880243) (lf 666607517010395144) (lf 16577880243) (lf 16577880243))) (node (node (lf 18790662152) (lf 16912449603) (lf 127555697705040) (lf 18790662152)) (node (lf 2056363) (lf 7527055302971760164908) (lf 2056363) (lf 2056363)) (node (lf 1843297) (lf 85222083919892) (lf 1843297) (lf 1843297)) (node (lf 206716307144808) (lf 828744804203675660) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 12416589989) (lf 1080969474624847936) (lf 16509747280) (lf 12416589989)) (node (lf 125907840344261) (lf 9150666020136072118318) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638257831) (lf 11141341222) (lf 15638257831) (lf 15638257831)) (node (lf 3244301) (lf 891790796914212878) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4764917767) (lf 3211601) (lf 891795194960723990) (lf 4764917767)) (node (lf 106114751783085) (lf 109963377180726) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040845511) (lf 9372026963314640552008) (lf 16040845511) (lf 16040845511)) (node (lf 16175194347) (lf 138005219033168) (lf 16175194347) (lf 16175194347))) (node (node (lf 1171593) (lf 3539325) (lf 1071975469710950438) (lf 1171593)) (node (lf 101717107859607) (lf 7527055295275178770462) (lf 101717107859607) (lf 101717107859607)) (node (lf 1007709) (lf 85221547048972) (lf 1007709) (lf 1007709)) (node (lf 139104933028069) (lf 747672310303211528) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12819095695) (lf 1116982328389730334) (lf 972886384317087812) (lf 12819095695)) (node (lf 1135012671898681516) (lf 8265006130714777223212) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1876163) (lf 792718756635082774) (lf 1876163) (lf 1876163)) (node (lf 1121530463204868280) (lf 972874285930905612) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1400875) (lf 1135019269370642508) (lf 1400875) (lf 1400875)) (node (lf 15503794375) (lf 9150485879449511854132) (lf 15503794375) (lf 15503794375)) (node (lf 132506789404873) (lf 1130537658700693552) (lf 132506789404873) (lf 132506789404873)) (node (lf 3195173) (lf 82473304375316) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204357) (lf 3195187) (lf 8560172037099036901396) (lf 1204357)) (node (lf 130303739125925) (lf 10603888670) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595147973) (lf 7527172402059630149686) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726059) (lf 2056376) (lf 15906726059) (lf 15906726059))) (node (node (lf 13490004101) (lf 3318163) (lf 6494001601647080685604) (lf 13490004101)) (node (lf 3691421747) (lf 117661166649416) (lf 3691421747) (lf 3691421747)) (node (lf 16309215443) (lf 9298276037806919712880) (lf 16309215443) (lf 16309215443)) (node (lf 62129856913489) (lf 1130534364192292972) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12080816274) (lf 12215148598) (lf 1071953475720052784) (lf 12080816274)) (node (lf 136902151184565) (lf 7379562407478526738462) (lf 136902151184565) (lf 136902151184565)) (node (lf 1663131) (lf 1130511268139532302) (lf 1663131) (lf 1663131)) (node (lf 69826975031351) (lf 107761266884616) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 11611185285) (lf 878307492130979886) (lf 118760544010310) (lf 11611185285)) (node (lf 17114325167) (lf 7896026214343152943150) (lf 17114325167) (lf 17114325167)) (node (lf 7852564549) (lf 118758262923300) (lf 7852564549) (lf 7852564549)) (node (lf 2089087) (lf 9076861010750892507148) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2483101701) (lf 3506491) (lf 127553281785876) (lf 2483101701)) (node (lf 61026184060943) (lf 131952938975276) (lf 61026184060943) (lf 61026184060943)) (node (lf 1679563) (lf 9150666024534118629430) (lf 1679563) (lf 1679563)) (node (lf 139104396091627) (lf 1107993270875504708) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13758472325) (lf 3342697) (lf 1044936279626416164) (lf 13758472325)) (node (lf 11363716799950764670996) (lf 16643981396) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 12618104422856248573974) (lf 891787497707888648) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1085498367919587504) (lf 5460866824533992112136) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 118208171532423) (lf 14362001475) (lf 135251742343216) (lf 118208171532423)) (node (lf 1548467) (lf 8265105202209998159902) (lf 1548467) (lf 1548467)) (node (lf 8523604055) (lf 747682760227078164) (lf 8523604055) (lf 8523604055)) (node (lf 140204310192311) (lf 9003056017858387312648) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 15503646887) (lf 1135006073083625524) (lf 134154915053648) (lf 15503646887)) (node (lf 680003) (lf 9298077843139431333934) (lf 680003) (lf 680003)) (node (lf 7986815079) (lf 91269867634726) (lf 7986815079) (lf 7986815079)) (node (lf 3350935) (lf 9002749776382260445198) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221666949) (lf 3211591) (lf 828759098526138390) (lf 13221666949)) (node (lf 8781442908838841073806) (lf 100067638165556) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130306960629957) (lf 9298239982621621616704) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298240007368016167116) (lf 13288562758) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 11745353871) (lf 3277175) (lf 792724799251415078) (lf 11745353871)) (node (lf 9002857885867424645268) (lf 139654620758136) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798001593970114710) (lf 16845438984) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528306159669) (lf 6124994647185017716744) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1302683) (lf 17047249022) (lf 129756869099628) (lf 1302683)) (node (lf 4362575925) (lf 7379508371979579588652) (lf 4362575925) (lf 4362575925)) (node (lf 193520556818512) (lf 1130531059751780372) (lf 193520556818512) (lf 193520556818512)) (node (lf 136905775456473) (lf 82472767504396) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 15637880997) (lf 109956800512067) (lf 15571026024) (lf 15637880997)) (node (lf 1026932878649893058) (lf 7084369478396991160372) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16577781959) (lf 882802294390292528) (lf 16577781959) (lf 16577781959)) (node (lf 3326223) (lf 14496677902) (lf 3326223) (lf 3326223)))) (node (node (node (lf 11208302727) (lf 3375445) (lf 118757322784790) (lf 11208302727)) (node (lf 1450159) (lf 123157516910646) (lf 1450159) (lf 1450159)) (node (lf 122059348295822) (lf 9372026965513663807564) (lf 122059348295822) (lf 122059348295822)) (node (lf 132507192058031) (lf 127557845606504) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11879424137) (lf 3441023) (lf 130853024677926) (lf 11879424137)) (node (lf 135801968418967) (lf 9150368773764572102686) (lf 135801968418967) (lf 135801968418967)) (node (lf 778267) (lf 1062934733606715404) (lf 778267) (lf 778267)) (node (lf 1135043461982863588) (lf 7305703361494888349704) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1843393) (lf 783720904101576748) (lf 118760409792580) (lf 1843393)) (node (lf 4362592287) (lf 9298059827641410191404) (lf 4362592287) (lf 4362592287)) (node (lf 1892547) (lf 85222218137622) (lf 1892547) (lf 1892547)) (node (lf 2072827) (lf 1044936278015803404) (lf 2072827) (lf 2072827))) (node (node (lf 11745468587) (lf 136347495596099) (lf 11745468587) (lf 11745468587)) (node (lf 15503777927) (lf 1008905279020630068) (lf 15503777927) (lf 15503777927)) (node (lf 15638257865) (lf 107764488822852) (lf 15638257865) (lf 15638257865)) (node (lf 3326245) (lf 7231871355800711905300) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204359) (lf 3391797) (lf 8560181044298291658772) (lf 1204359)) (node (lf 130303739076749) (lf 136350046027806) (lf 130303739076749) (lf 130303739076749)) (node (lf 128106595147913) (lf 9298059833138968330294) (lf 128106595147913) (lf 128106595147913)) (node (lf 1941613) (lf 107757508788251) (lf 1941613) (lf 1941613))) (node (node (lf 9597722763) (lf 3473761) (lf 972868789983297572) (lf 9597722763)) (node (lf 16308936883) (lf 138551887888456) (lf 16308936883) (lf 16308936883)) (node (lf 64327135043605) (lf 698134917183275016) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129722695729) (lf 1108015258960576620) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1237015) (lf 13087801408) (lf 1062968271127281712) (lf 1237015)) (node (lf 516157) (lf 7896107270340352737310) (lf 516157) (lf 516157)) (node (lf 6510321741) (lf 137998239399950) (lf 6510321741) (lf 6510321741)) (node (lf 136905775538359) (lf 108860778528776) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 15369281669) (lf 918841538044854318) (lf 1107994367903793222) (lf 15369281669)) (node (lf 1441187619047702576) (lf 7527136368864564609070) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16443580645) (lf 1098968479434702884) (lf 16443580645) (lf 16443580645)) (node (lf 14093884496544365527102) (lf 6051207674188580175886) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 4630618117) (lf 3408193) (lf 135249863294996) (lf 4630618117)) (node (lf 61026049777679) (lf 98967723868206) (lf 61026049777679) (lf 61026049777679)) (node (lf 1663115) (lf 9150485886046581620800) (lf 1663115) (lf 1663115)) (node (lf 139104127639725) (lf 108862053679174) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1171471) (lf 3244397) (lf 8560172045895129923620) (lf 1171471)) (node (lf 134702859493557) (lf 131955757547606) (lf 134702859493557) (lf 134702859493557)) (node (lf 122610110881943) (lf 118756382826504) (lf 122610110881943) (lf 122610110881943)) (node (lf 1990771) (lf 8559919828922833928200) (lf 1990771) (lf 1990771))) (node (node (lf 963857191810515078) (lf 15033983072) (lf 1044942878038360132) (lf 963857191810515078)) (node (lf 1564851) (lf 9371909846634584522782) (lf 1564851) (lf 1564851)) (node (lf 1843423) (lf 792714906532446228) (lf 1843423) (lf 1843423)) (node (lf 9372063017957968232630) (lf 129751499767816) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 12416508069) (lf 918834384642424867) (lf 1099005860212703312) (lf 12416508069)) (node (lf 1728707) (lf 1080959575597416494) (lf 1728707) (lf 1728707)) (node (lf 7449927751) (lf 1044926383417786406) (lf 7449927751) (lf 7449927751)) (node (lf 3547567) (lf 91268994875406) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1006706695) (lf 3375433) (lf 101165136740374) (lf 1006706695)) (node (lf 1450033) (lf 12080283700) (lf 1450033) (lf 1450033)) (node (lf 990904631520952460) (lf 8855355999663247949896) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9298226494919463764140) (lf 127553751547984) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 11745222795) (lf 3539321) (lf 118759605190694) (lf 11745222795)) (node (lf 65424633159703) (lf 7084324430306089467934) (lf 65424633159703) (lf 65424633159703)) (node (lf 136904298930377) (lf 738675560435449868) (lf 136904298930377) (lf 136904298930377)) (node (lf 66528306044981) (lf 972859992011096072) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 34636696838159) (lf 864780749256523806) (lf 1071984267011932264) (lf 34636696838159)) (node (lf 8389107765) (lf 9371756731943835041836) (lf 8389107765) (lf 8389107765)) (node (lf 123709958095064) (lf 1098963531162615828) (lf 123709958095064) (lf 123709958095064)) (node (lf 136905641238713) (lf 7231862344203410636812) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 15637815433) (lf 1117002669690388552) (lf 15973679214) (lf 15637815433)) (node (lf 1026932878448541828) (lf 9371765743541136310324) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1908841) (lf 96767425773616) (lf 1908841) (lf 1908841)) (node (lf 3490073) (lf 6124994653782087483412) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13355835527) (lf 3539285) (lf 1098960780235767830) (lf 13355835527)) (node (lf 16174686383) (lf 139650191573046) (lf 16174686383) (lf 16174686383)) (node (lf 1071978770662473870) (lf 1117015860944044116) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 17114718443) (lf 138005085618292) (lf 17114718443) (lf 17114718443))) (node (node (lf 1204243) (lf 10940039198) (lf 1107986675215024176) (lf 1204243)) (node (lf 9076653869361651925158) (lf 810734799982854174) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810643) (lf 1130537656284774412) (lf 1810643) (lf 1810643)) (node (lf 1135041812513980596) (lf 882806691161735176) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 352291) (lf 900814494413422636) (lf 1098986069003206724) (lf 352291)) (node (lf 8523341879) (lf 9150548925446248644652) (lf 8523341879) (lf 8523341879)) (node (lf 1925283) (lf 1062934734277804054) (lf 1925283) (lf 1925283)) (node (lf 2072701) (lf 107761535320076) (lf 2072701) (lf 2072701))) (node (node (lf 15772016811) (lf 1144031961552699459) (lf 15772016811) (lf 15772016811)) (node (lf 57729259987013) (lf 9150593965840568942644) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835899593) (lf 12349300816) (lf 136904835899593) (lf 136904835899593)) (node (lf 3309863) (lf 7231916391796985692180) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335435) (lf 3359031) (lf 1062930883168305172) (lf 1335435)) (node (lf 8707709976289488486540) (lf 98967589650476) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128107668906121) (lf 9298077847537477845046) (lf 128107668906121) (lf 128107668906121)) (node (lf 68726792478765) (lf 118760410406980) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1155085) (lf 3195235) (lf 7231916400593078714404) (lf 1155085)) (node (lf 8929043885775664726162) (lf 123158993305676) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12544308434414017740820) (lf 1130485978969063432) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 13577312605488510795824) (lf 1099009161364930670) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3691175943) (lf 13691543628) (lf 8707908134668730171440) (lf 3691175943)) (node (lf 1007677) (lf 9298059819944828796958) (lf 1007677) (lf 1007677)) (node (lf 8389369933) (lf 1071941932995690510) (lf 8389369933) (lf 8389369933)) (node (lf 136905775440087) (lf 1098953083654373384) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 8412526040113556504708) (lf 1116988376039227438) (lf 9076843028238220197958) (lf 8412526040113556504708)) (node (lf 175926223011888) (lf 9298023799943902789678) (lf 175926223011888) (lf 175926223011888)) (node (lf 15906676933) (lf 792724804284579878) (lf 15906676933) (lf 15906676933)) (node (lf 1148555360443678910) (lf 6493992582353198022670) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 9463472261) (lf 3522881) (lf 7231862349700968775702) (lf 9463472261)) (node (lf 91277957943850287122137102) (lf 112161863598126) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 44535388872717) (lf 9298077853035035983936) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057823917) (lf 1044943975603830854) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1215997189164187654) (lf 3260783) (lf 11006509092) (lf 1215997189164187654)) (node (lf 103915996881045) (lf 131956428636256) (lf 103915996881045) (lf 103915996881045)) (node (lf 118211661586583) (lf 1062934733338279944) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577896691) (lf 6124985639985762959368) (lf 16577896691) (lf 16577896691))) (node (node (lf 7896026205551422750854) (lf 16644333688) (lf 108863999836230) (lf 7896026205551422750854)) (node (lf 1466539) (lf 9372026940224896368670) (lf 1466539) (lf 1466539)) (node (lf 14967038111) (lf 882790749048438804) (lf 14967038111) (lf 14967038111)) (node (lf 2039929) (lf 6051171644292049518604) (lf 2039929) (lf 2039929))) (node (node (lf 11879637129) (lf 1116992774085738550) (lf 1108015258624950352) (lf 11879637129)) (node (lf 46734412128261) (lf 9150548926545760272430) (lf 46734412128261) (lf 46734412128261)) (node (lf 6912794663) (lf 1098969578946330662) (lf 6912794663) (lf 6912794663)) (node (lf 3227913) (lf 96766553096206) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1543626759) (lf 3391821) (lf 8560172038198548529174) (lf 1543626759)) (node (lf 62126769446957) (lf 136351522422836) (lf 62126769446957) (lf 62126769446957)) (node (lf 1062970472097415308) (lf 8855401035659521736776) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 69826572574767) (lf 138004682096720) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 11745353871) (lf 3391869) (lf 118758396526630) (lf 11745353871)) (node (lf 11437512780695877238806) (lf 8855211861385427648542) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1117015867454570696) (lf 882790748511567884) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 112434528969722038816768052) (lf 972867688592605192) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10551960982613777399822) (lf 918841536971112478) (lf 15839199340) (lf 10551960982613777399822)) (node (lf 16980123837) (lf 8264961094718503436332) (lf 16980123837) (lf 16980123837)) (node (lf 106994141370981130044981282) (lf 16845537300) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1121531563521933496) (lf 90169349013516) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1044931881714614408) (lf 112163272949836) (lf 129757942218856) (lf 1044931881714614408)) (node (lf 12027736542807803314182) (lf 8265006135112823734324) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 13282196222757368004680) (lf 1044931880975925296) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3440927) (lf 675621313334919188) (lf 3440927) (lf 3440927)))) (node (node (node (lf 7305658333200028598407) (lf 3490135) (lf 14496743446) (lf 7305658333200028598407)) (node (lf 12953460909) (lf 117660629778496) (lf 12953460909) (lf 12953460909)) (node (lf 62128917192777) (lf 1135039055815114836) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203773452463) (lf 1062977065811017832) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12013723795) (lf 11543273516) (lf 8560172052492199690288) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 7084369466302363254814) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827027) (lf 666610811988508686) (lf 1827027) (lf 1827027)) (node (lf 66528440377431) (lf 1044936277747367944) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 1400995) (lf 1080958479508570156) (lf 1062968272469459012) (lf 1400995)) (node (lf 12953575607) (lf 9372026947921477763116) (lf 12953575607) (lf 12953575607)) (node (lf 1876069) (lf 10403102742) (lf 1876069) (lf 1876069)) (node (lf 14020088513050138345532) (lf 1044912086343876620) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 26941055082509) (lf 1144050655733727352) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729259986953) (lf 9372080995515052818484) (lf 57729259986953) (lf 57729259986953)) (node (lf 16712081641) (lf 127555698122856) (lf 16712081641) (lf 16712081641)) (node (lf 3457325) (lf 891813891221798932) (lf 3457325) (lf 3457325)))))))
set_option maxRecDepth 524288 in
private def p39518 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4dce1d582d726564d449a0d34110a54dc61d985950096103c9b7c45307a54db6228844d0a214d6e2cc935aa6d7154c26f52798766170c2099278a6d316dc1ef52c3a5861fe29b3c7130af94d962ac92cea6c7128c26e536185ca0d2a9afc8db113e157a9a6c59926994d7600e80b4a6b7103c3025359875200c41e1535789460b4409d534d87624d329aac5bf259d4b660fb834a908b4b64422535382ea16f416b81a6a69b013c9a6535182ea16fc0d3534f8b764b3a9a6c41907a94d2e01692cea69308ac0d2534790a64d040d248af915e1fe2901c00b0036480a9a2d23d109d4d0e005801702194d0644787f6a67f15cc34244b7896e12cc288533d87be4cee95a88a6a67308b40d253378f864b0e419885507bd0f761d583dc899b0ecc20892c28997132c27f84cca66b1afc2d1857ca66713841f284daa663168c962532f8762480a996c2d7263922be41988af0bb54cae2dd84a507c11f0644787c085fb173c03883f085f70bec19b82fca63b05d498e532981a204e2993c7f50f9b23343e653258af215b4991c4bb07e14c86007800b02694c7e0058136a63b16cc03281a6859f1afc3a6873885970b3c19782caa63714ec1f284c4a6331504338879ca4930e3c924531796aa2f841ac8b4c96ab0d4c1a7835116a904f627d84f507161e8209cc13d002e04e298ac71d24f51be61b7852d252d1bce217846e8cb31be42b286f28cab19642b18654a6270cd419687a28fff23243ff53118b62177a987c1e904794c362d3819ea6170bcc17581dca613182c34253078b461bc2982c38705e94c0e2bd8026a60315842b18684a297451c8a58689229147e611e876b23f14bfe41988aea5fb167c91652fb91b221341ef52f98b6216cc86e418782e600d41028186a5ef182c32b473b8d7e1bd239bc7370ada1cea97ad10d221e1a2488552f382fa06ce2e881b2a5230e0494852f1876214841eb483191ea0cac420883091ab0b74477882391aa208a977c3b10b4e0f5a976c17f03e2009a967c05d259d4bae2df83df87560f7a974c3ab00d20f823f5c7eb1197230446552e785260d2a972c04f02194b8e0be85cd0af94b868ff87baa5bf04042598494a5bb14dc23752db810e1f9e3f392d991b61ef2405c8cd10154b5e2ee81a525ab47fc453486b911e21aa969c8d9100d4b4695a8864a59f0eac1ef92cd810e213446c87baa59707bc12552c989324b1e471887391aa21ca962c3b108364b0e02283d4a58315f43b986c50a214afe20c8604831705cc91b818a91bf0db41cb47b191be1ec495ec8930a95234e47187430f671ecc46952bb86a61dea95cc5190ef10f061d483c0a56f1f9495ac8d910994ace27e850f08ad4ac60b981868ef71da43bd47798ed21de2957c76906ae1dea954c77325514ab61d4858508020f02955c7c70fd14aa63608510a54f03ec08652a58a8a0e443d15297a52e152a951c7710a7a1cbc3d052a1829a0dd408d815ca53f17f435a527386da49ca94ec76b0e0a1e4294dc3590c561dfa94cc54d252f0e6c94ac899113620f23c5c771070a14e43d085c906be148c3c5860b02294a4e29c928ea52307bc1338250a51f1dc41c287a2a51b12ac945c87d0fbd4a26292878aa50f10d43ba85410cee1e8c19c8614822b1dbc3c4878b0d7e16742be410f821e003c08a47ab809e0f423d4c0090f561ea2942c54d0f2e4a0e47488908fab23543ea5281871e1e9293fc599079d49f62c38186a4f70e2c3cf527989720fc293bc29b069549d614982f6a4e70d4c1cd527191b2229a937c0fb02751e963b887a4a4db0ec40bd8051004d49ae2cf844f079d22e646c88b89a3f348468f8510a4d3499445452678b4e01441e94849911e2122932c8db0fcd1fbe15083148f5f1ebc3f7409d82a60272931c52124c310bc22b524f831e009a3edd24f0fb5497e32d82508f731f6c3dc88910a9949762d08652a4b71dc40d985cd0ba21e9292cc17d0365495e07f8134a4ab03ec09a525383de0994128525181be0942927c8eb112149362b986f0a49748ec2a652498ee2150434187a2a48f05f42e981b28f8f23343e348b7919a22da922c5231549207629084568f6f1edc40e52438a4649061b1923f8ede1e2a91ec8db108921e647588788ffb23843fe523ba3ee224a43fc89b10fd21f63d9887ca47309b41d352379092223c3f6523586ba4882919c60308511e7e3b8879ea463211446d88a8a45f1b541ab877ca45b182c328481990322354471522b83de0932914c5c30c09489e2e48734918f0df458047b58f6a231a912c8e911b9095617f833f04a9488e0bf8181069548860f7821ea43f1dbc1b2864d0f1948761b59204a43748241cc5219a4120e5a90bc18d06c208625b7c35306a22dba40bc8e1102d48561da83b70a21484e24684aaa4230a4c906520f86a62a5a906c1ef06c20d2a905c105028948268fb8836a40f1ee443c84aa97130db41b58b88a40b0a3c16e52038b460f52900c7e523ff23643f851fd9f060e7241fc7b7107d47e68fc8796a3f708f48fcc8f1100b2324402480191d620028fbc8e111bd47d641a91f391d61f6a8f8c8f30fc3226c3f048e991d623a28f7c361043547b61cd8f8391d223ac41a439f9f023d943468f82873b0e7c18b839c8aa310c422a454f8aa2138c2a751eb86d60e728f4c615068a14428f3c43508d9) (ReplayFast.packedGroup 6 0xce9de83ab1f3e423c7a9817525d64ea4049803310aa0b443d680f702753d6e08b90bf07e248bc9e685ab214e43147ad84d902de05b43598b1b18be30d40a3853106de1f447d3d1f302b93d6e84b8fa71eb6429e7cf908f214e3d4c03092be85cb01b407680f3217e0b949e593c9214a1ea41fd93bd21324d1c7ae42e5a17e01b407980ed245e0fc42d593d503ba15849e693d7218a13642a9816d0d6611cc09c842f05ca0f4c12993c5148e08ac9e353d7a17e01b407983f10ac24e0c84f53d5a1463e9c84b8f5b80c208ac0d287f50f9a02fc0498f5aa7a74f4c7d48fa51f3a1a6c9e092eaa7a749f4244886523fe4ad49e990bd25d642629e9d39d212a4ef49d0539d80c24e7294dc5b3034949f694d869b213216fc993927d27514f464348488a79f16142ee53cd8b960fc29e5c1c1215e0fec85553c99f520fec7d250a5a1420fec85253c79f5210047d153c5a1321004849509fa14a100484f53c38b621a6c1ef93c1a5a21222993c0610456069499380c2a18b1a6c34990c4a7534bac9a0d34126a14dce2ca8604a68f08ac04985bf21811ea67d28f5901264254850822b00c21ea405f80fb0f9a04ec3fa82d103454cd621f92aca16f0fec1fa90b6a6574ef47d390a325ae425a94ec06325ad3eae94e92ea9e7f16c42f088a711564ad443483df090a018c21c8f3f087e11047d18fab0b3e0f4a977c5f90e9e1d54364857c9fdb13fc283846e9fd70e1c17b47a9a1423e9484a8fed1eb205d411580610066024c05f87cb0f9a1fd40d181a505a2157409d80f70f513fa62cc93829f274ef47f58f931fd24b5e97585bf04564a7295fc093046e430605f9327034942ee85d83fb21814a7642a87f1034923ae27a88eaa537428434d90bca52714dc379527d82aa0b4409c525b917a198a917c5d307e147a62e283f091d713e423748e1a42a4ea246dc5b325ad23662db9346919b014497748c982fa496a460c77523d122ce02b939c9163016c9a448a587624cd2451c06926e522861d5932a913705cc93e48998ed24a6a3c5c78b2525223e297929c911b166495f4159829a05620afc14d02bd1e063b48780831305cc0c443c587520f120aec14d02b9056e0a6815a834705d40d143e187560f820d2c17503491e4e3b587928f331dac3cc47958ed61e523c8c76b0f2121063b4922e8efb1da43be43e387560f8a3bfc7690efd1e5e3b58796904f210441347e390821f8a3ecc8410fb120b644d882c90eb226c44c4863913621d2419c89b10c51f5e44d87d68f5b20cc3d6480d906620323e7c8330f9d1f0e41987c290a7223c42948619192218242cc8c910b1222e470888a90572384415481191c2204242fc8e110bd18264758608905f23ac417481f91d6207a3d3c8c10f4d21a64668868901f236c40747c591b61f12004c8d9001118264588608911722cc304455f914a157a444c8a30abd221e450855e89e722342794885910e13ca441c88909e520be44184f2905b222c279482b910a13ca195c82f0655204e416832a902320ac195429190220a42407c80f05211e9e409829080131e9c00447ad8f5a00229dfc5730ca14c9603d9324a6a301a49a842fd87660bf2986c17b2619061e2c68186a5bf0edc96f53198ee24c62975c06925d54c4e29c9312a5131dbc94447ab87621eaa935c3b124d549fe1d8927ea48b1484922410382a2040a364c7730d9107e60bf81f88f3b1dc43ce47a18ee21e823d1c7710f45067e0bd819e87a30ec41e843d787620f5a30ac7750c291e263b787888f0f1dbc3c347858ede1e121f8c3b307e10a7e0c0829e892b0edc24a4169829e05a23c6c76f0f190f4e1d883d2879f0ec41e753238a824c8a45dc5cf11754a8e1c592a2a54b1dc4952524780fa491a933c3b124cd487e292921ea77b018c0348f9ca7770cfc19c82f6818b031401342238ab6198a10ec21d0662088a9dcc4f908e54ede33a86aea76703cc0ee536f8b5e4ecc9965357882a0ecc25c82fca4e3182c32741a78b62069c9389310a423167c9b7484d870e48423fcc0ff02751fc641987f8834f05d41d587f1109a069c9ab83e0a76b10bc22d52d782ea08b434892d6a3cf182c8f352c38b624b0a940c53d25014ece96a85dea6774cec2ee53b18a0e133a9d7c42f08d94eb6449887191c221c21eac3b107a94eae2e882e9059d4ea69548511020212529d3c175046e06921e1c3a907854e963ac84dca6d305d40d3534782ea4da411b9346a74716c499b41b380f205f417981b2a74316c41ef539f8ab6177299cc17526714e762d99348a73716142d686910bb94cf62d8933ca73300b404352ff8f864bfc2ee5397a5fe1f0a991c6832501233e03d932288d311a428848bb876601ec26183f0913f198c2af88bb11b6227a1eac04f07a922fe46788c1117d4a162959284916b236c45a4475885e1442238c4710a0211d23e4c8d90f9122f646688bca72b4b4c130537f82ea4dfa9c9c66311871fe441988c2a723058409b538f8a824852414c8eb10520caa9adc5c526b54d260ba9348a71b14dc2ab538b8d7e1cca9c4c5950c161a9432953878e460bea9c2c35d04314e0e1d883d4a703141c28084c4a6ff069413192d3a5a61fc29bec33104954dbe1d8804b26dd4dee25e82eb02714de62178472a6ef0af408753238b8a0ecc99153758aaa1382991c4132645)) (q (ReplayFast.packedGroup 6 0xa4017803110d243248c485a7237e1a3c7d6848485cb16b4172538b8f523cd49c591a326de478c9c591a327c2449c9e890ad21d54f468f1938b234616dc3d48f3503764324441c02f259d21864308882a7171ea479a938b00b643129c5d38b27a14ea60ff8260a71746fc3d48f3527524e2c014802f006243248c4859b081e4e0a9d4c7a91e6a100c9f4538ba7c2449c8f191bf0d261ea479a80870f7a1efc91e886927524e2c7c753a9a752013402790c91eae46229d4c485087210fc8c48599275111a62318468a67316e499c538b81c64f8489391e30f523cd47e8915d271647fc9f181c321d54e2e8ae93e50f523cd402b87bb010e4e2c8d193bd20624ecc9f4d18927cf4d348e853b38f524ecc79a53e58f523cd401781cf21914f8e2dc88b0a7c307548ae53df88724f762c983c0a7b70fe41ef4f578b263d5a9ecc5b700564b3a9ebc4310c294f5614982f8a7a7012c7f453d1a77a40c29e5c5b900b608dc9e4c08725c206929e3c5b7259d4f1642983dea77b1ea479a8141210a233c8e853b3880646fa9d4c40f07a54e7e0789126a7171ea479a936f87fa46fa3d4c0ed0f514cee34d83fb0bb91ea63d48f8ea66b21a424247a9a2ba03cc89381cd03b2070486491dd21d6161c0ff85b326561f943f4926523fe202c454939d1fa246fc34d85dd04c20fec3d45231878248c42ee504780c2411a995c03503fe4ac298ec0b108b149f693288a90bb9496e42587af0311431687590bd838645723d4c22d0f52468a85dc189219142ce29d9378a15f49940c447a988d6478a22fc5b30f510a8e3de87bb24ca47fc0c492b1034a4da41aa82a303d20dcc408882105b9116622c84f908bd42b62df8069045a3eaa855d261085e13d4236503f8b620fec1ef8851256a21a4453903ea14f0924852c5cd24b13cfe79f8f50a1430e2417c509f8542043a84dc6e10af942660aa8170a12b0dfc1d3420d841a1ffc40950938a9620ac44950398ab640e2848c59f211f114c1eb504585260b12821c1f70af9030e27f850708e5030606180050181410696883dea0771414287846ea07308bc3314fb18ad6193a7d7c54302d10266309809903f13e7e7a8843f1f3d3eb621c83d69f5305547d2c54702e13e8e2a384da9f4310f49564f9f8bc612127cec42f08a93e5e1c5834a9eb3148c3c24f5391d64e3258bc59f07ad0b8e171813a8f5b16149b74033812200ca3d4d39d0d361ea2172c3df0d1e4cea0dfd2b525d503de290845480670b9401981c11f4100ce17281c5217e00cc07b82e5162e017c037922f038206fc855909d011a03b485690af0b621a6c3d683df0e7e40e27a8c03726692c5e0e0903c85cb2c5c7d782e4962f0b9407b80f3162d317e34384849823163c1e14b1783b22c5c848806325ae427258bd0b703b242aa1eec3dd162e046c60843dd8242047458042e585ca00cc7ce80f71f5203cc7cf90bf0d3616cc7cb808d01120f747d292eb10a24ad443488a7090a4f3c2ee843920823e8a1eec5b300ca0bf49e68fb11f5a4cb411688db0fea156c92d42e585ca03dc01990bf01e640ec02f81dd011a03b462f8f5907ba214495a8869114e3d4c84c8f51211e16c493e869b212640fe24285dd087241027a9d3a902363d4a7acc05f094a4cac7ac90992136423c2d887530d360f7c81cc4df10a2151c9e84f59a75204947a94c5fa17a42548508f590b66411a172c07107e216ac9e680f7006642fc17293b303a603b485390c50d66317c090811d182a2c6c45ec543071205a2172d0432072411403082370d1e06943fa91ff117a229c9cf866281ef42fc07b82e51f3a01bc91781c527910b9601980f71f2e42fc85d82e51f5f07647d042e5a7923ea49e3807105fa4f342d993311f623eb47d782d70e821a3c2c188af263903de07b81c501ee01bc91790bb217e0b9402284d9207e0f42824c32d05fd02fe9de80be9f2701142cc83d29ebb19d423840f781ee076485940f781ee42fc824909f217e00cc7c9805f01da03cc7ae90a5208f024c823509f8b6616fc85e5049a12a0fec84c503f8aa61bca7aecf5d07f63d6207bd0bf006642ec03882fd23d24f341f885ab207e017c9c5856103a603b4962909f01ee024c9e290478456430281fd03f208640e48249045266201843478237208e160c3a088af03494e2e03891e9276542ee85f938b00de48bc0e290baa71742fc856938b03b242ea9dec4870f9e21b29c5c07107e216ac0e980ed27a941062bf83d2a07740e4030904125ae40ea3a4c5c30e924e2a9a3c17d004d4afe2ac83c0a07f410c200903ea4fb00dc2d89335268a0f822f1c869108d17862f185590bc149be2cf93b4a16f01c48f450b58a8a05a284bc433013936366c58d8d0a213e4e82183fb208109561c382549eb70cfc17f4f57887e0f027a9c06325d621443e680bd0186024c1158f52806702340194f3fa4624f3a3d4d2d5279d0b9685b90bd080242d207bcf5d08023d5a019c06d006647a40eb81c503b242447d0909d215616fc1158061034a1fd43e680bf012603b47aa403380da020485f80f301da0b947ad803303823e84857909d21561a6c2d880631e7e0f7c39f885110d212242a384df215900ce3d4803327a603dc2a3873f09be4caa019d08f00664ea47c982d124dd03de07b8fa90f5b1a6c79f40f7a77a49f496b8f3f2131) (q (ReplayFast.packedGroup 6 0x63416254338b8e1812a18c65f0f2d50be0548026a85b09ec0c681daa8570a4c16454298a02116aa13c59f2705509690c877ca18b14cc8624f358a3a1d0c79a877ca8470e5ca10d2090efd507e1b2941d8a461e22419c83308890b6e0d082daa8370d5c40c877ca833208c3ef54178a464f8aa0ac5c90229504e4748796a823032c125540f907e235a9f9c7050f294fb60c682c6a7cf1b643a153e587d615f29f1c643247d4f8632280b1043d4ef61bd837d15c94ece1be8795273f47c40af536fa5521bd2640c7070e1e320240cc81905594d2e8fb8840a66f0b3419f821aa53b0ce410d51e58a3a1b4c3be51e3976e0eec5d251bf8c562b228d1c74323131ecc477515d90e61262893c70f0f29432609082dca18b0ddc85bc7070f29413614788289e6b1ecc4714ee590fe23ca419c83311c93b3e08b86fb05f130460d4824a9107220c608806900ce3b3a608c8831dca0194769488380b2016c02e904c8f53164c99542c3882e42da050d12711061ea479a80a1005200bc01890c92312166c9c140a1a18a0b0c050846b23461ea479a91bf07fa304404350c58586028423591a30f523cd48df83fd218a220a893c88307e6449c20791a322ba43163dd92b525d643128aec3f318221ea479a808711064f948ae51dd81f649b2893c7a91e6a4624018888307e60284161846b23464b3c2df90c4a0734b6c99550318ab20692608c2c301421ea46088f349107028416187a91e6a220c608c05d1821220e05082c318221ea479a9039005a40c444190c922ba43ae15c810ea0731ea479a91dd07fe16c499b9038a1771cfc2f04fd180ea429a441c7a91e6a47747e891a307fe16c4441509f805e4b6c9fe4fd1814211ac16148138b66016c94d9369051e0dcc11e880510253a562d985870d361772749c5390f41304623591a2827f058409f42a3892e3042050d15d1d261ea479a8fd100ae02848c48031010e1f0445687bb23fe3a54875909f26924da489382d123c647742c285df0e7e0a8c1d283148547457474987a91e6a3f4402b80a1231200c404387bd24ca0a8c15082b92175478e74a90eb0f523cd47e880571d2602848c48031010e1eec8ff909f26924f8489351d18542062284fd15d1d261ea479a8fd100ae02848c48031010e1ef493282a31d2a43ac2ac85b323ba073c74b90c89f1f15cc37a4e97a13e0622749c0a127664622050c2a31d2a43ac3d48f351fa2015c7498e97014247449a691dd1f1e4324017936f046b161c01785b300ae1ef43dd926523fe226c0c488b325364da41478355046208d441487fb04153e3e74a90eb0546013c8e880a11f1e3f442d3940b2706468c1f9929d273d02868f291dd0546013c8f187a91e6a3f44049802b00ae0f4421c80a10f7a4dba050c7a91e6a00ac3e280a0a3c73a5487587a91e6a3f441f994030f764ad48e8840d23c547969f382a385464572842c83507350a8e81891d10f523cd40a08fd123ca47749de91270f523cd401680571d2a43ac9f680870b664d2c8d182c31d263a5c842807b09764f3420691890b0a0a8c0e390c8a77b3a5487587a91e6a00b47e88057273a1fdc3e0936fa7c6021a8f2c7a91e6a00b474a90eb1fa2015c9de91a30b7e075489393490fee1f049b78086a3c74bac8d150bd8fee0fcc9f94e998fce062274ace95217a4772089c04702253a568f291a327da1ea479a8fd100ae478c8938e95231200c404387c1115a46fc34d85e10e7e1efc43484890a8e4ccc8e84e95858647948d1807d0f52478c74c8e9523a21034917846127d603d4228940d80960f42a05c40d270547963d48f3507fe16c47e88057266e4792a04c40d07a1501e2d183d6a3cb1ea479a8087005e47929fec587265547968f290c8a7f7202c13053f18b620ffc01793ef8b0e4bfa9f4c1f906954e2e30981f8a3c706f48ae42c3a3c64e2c8ee93ef27f6432416185870b5a4fa2161d3f1210a4fbc1618f8f23c64e2c8ee85ad0f523cd445687c127f950162c385ad0d2249f499554038056500602b8086a7f750043dd91ff23c61ea479a91e521d6016c99c93fb224d50069f8908527de0b0c7c791e3271647742d687a91e6a4ff69fe805500b6017487591a3237e1a3c79f918923a24ffe25d840d245d4ff69f787a91e6a0b0c9fb8f8ea7e34fbc3d48f3505863e3c0158059010e45749f890c90f523cd48f180590f7647fc0e381b7224e4ce487553f98b4e4fe29fdc1c722b94fe60289382a7e31ea479a805927de0b0c7c791e3271647742c393f1237d4fde0158086a7eb22b49f9c7c1010d4fc601585ad0d1e4bfe97f8086a7df4e2c8ee93ed8f524f8c79a53eb896a12c428842c3a71647743d48f3505864f8e20391be90a310e41e042c3a716477442890c90b0e478c2d693e305861f0445693e98bba1a3c8df53e38f523cd402b80e31fa10b0e16190398f52021c79a485185861ea479a80e31fa2015c04380e31fa2478c9c591dd0b5a1eec3e08851117222b48938691207217728f2c1b722b921463d48f3500ae4e2c8ee91e30f7647fc0da90eb046e4a6a161d1bf2716477401487a91e6a00bc8648031231200b481882c323ca160c42891a323c616b434785dd115621a4242843924ce10348e853d181f63eb615c810a8587169c16183d70162067a428d1e3271647742d687a91e6a01741ef92cf10a2) (ReplayFast.packedGroup 6 0x530c66c52d7845a16e402d93930349065e1998345043e143c0a8833b09fa054c0cb92fb02f6060c93692d7004e11741d99347272e080ca648cf119be338c66c94c7049a1a341168ced133a07443008c9707f2264a9cbc3b3068a0cec6778e8d1c4639049cb824d1b7208b448353978b6e00dc0dc81bb197e39fc1fc805d010e1a449cb93cea68f0ccc1a2821f25f6054c0a884fd0a1e49b422e94e1299e0ccc1a2821f09fa143c0a9815125f649b422e94e102f6009c96b8183032e0ceca64824d268e532a97dc19706660d1410f81510676054c97d94df298a5384a66824d02fa009c1d894d50762533e67794d31c455336a6294e102a2054c4b894cb268e3a346c9822d006a36e40be802729a2533473f534792e2538428781510a0a054c2208e5d08da08b41d993471b5d532e4b8815102a633bc678822d19b205f401383b129a95316a6594c519dd532e0ff82031b254f169e2822f045636ea9e2c50f0a0a13f42858d07045a347a97dc333068a087c28784fd1bc24bec66d419786660d1410f850f09fa065c6f08cdb25ae4bee22d8d85040a53842208dd6a5af336c6f0850f02a213f40a9817b24da009c22e8dcf0766110c2c580371ba64b5c4e683c10122212c65487c3299d4b5e1fb83f91bbe0744654419786660d1410f850f02a20cec27e815329964f140cb824b25f605ec936802708ba0ecca6e8cd919a2337c671806125ae0fdc1fc8ced03a2325aa6ec20329d625c297dc33b06660d1410f94cb032e092c9e2850f02a213f40a994dd04064bec4b8802707621174a75d4e10886539e6d3822b1a19537666c8cd119ae08ac1008970a5f74f141018333068a087c9e28197299615a4287850509fa116c23794e129ba53520cbd3c506660d1410f94cb0a1e13f422d846b02a2054c0cb820329c2535422083b124da36bc71b8027217e16fc0348569030e0f4c3f283f325f5065e0a8815319ce1a64a738cd704025384a6a83b1004e15ec2b485710aee25fc1e98091032d539e2358ce319ce05440a9817b24da009c66f94d507ea2794a7389cca9d3024421254e78122180421254e5a5c2021aa71c36f073153860a8815312f625f401354d5a9aa110421e8cdea9ab339c2218e18a78b0ccc1a2821f299605440a98db9278a009c0bd856929aa388ca6e8e410b7e33bc0bd8d93006a15a4a6f83d307e64b3c0488cbea9bf143c27e845aa9bb143c27e94d708b60f4aa6bc411081e077aa6ac333068a087c0bd8d9319de07fc28784fd07721174a69897aa78b0ccc1a2821f299633bc28784fd0762117471193c529aa364a9e2cdb9076639042df83b11c4600dc9e28e7f03a232fc1fc92cea78b36e41d98e4100d216fc1d88e2307ee16149e285bf115a4cec72c54cb8a1e054427e815302fa009c1d883b308ba532c6778e231c8200dca6b8d93037206ec65f8e7f29b71014a6cc5b1259d535e1d88e2329ab07fc4be94d3887e3962a66c3b11c46164c01b83b31c82071465f83f9299953461d98e410762388c1fb889b12f21fb404887c1197e533e02e8086a99713f428783b108ba532427e850f07621174100897d2996337c21e8ce6a9970ec4a6554cd80ba40e2a64c3b12992080c4be94cb8886110470c54c9a986335aa63ccf119de16041998345043e336c0a8833b02a63364126822d12e2080466b817b24da009c66f83b319c601a41fb88da92e305440a9897112de009aa62c20119ad530e0db8cdca98304740ad41978c02077c0bd8027032e15f2318c6310c7a15f2a5fc51924361dfa7aec3e501be3d72a5ec36b05b20e64a5dc823107152e63ba86110a2152de0bf817d049552d6094812f004d52ce0fa8250a9630ec41da8454a95f18ec317857ca95b1b94376857ca95714ac85b92830a9552a6294852b1891529e2b685610de942de1bb90b6a94b141c28084c8a947057ca50c7db0a95525e1389496a93f23a48f9837d28c6057c32d80b708ed4ec629d93b108ed52768b88f1b07f2464277cc3f508063be2a4dc40308023ccaa4cd17b1e1e101c8c354978352093aa4ac0cd07da11c2963c51d0db61e049639490a9274fac2375491891a1272a08c331065a06aca08548f8b4a067aa46c683049d094e38d853d0f41093e1298339049d522e069867504ee0942a44c71b2631521e38d9322a90b01dc1f854838c821152a40c1a905f551fe3399474a8fb1bec17b547ba7760932a3cc59b033d51de3ca918927cd51d61c787a2a8e71c1c60054719f061e52a37c523247d51b628c8840a8d71244081546987da1bcaa33c35f247d238e45d922f05ed21ce43988e2a8cb197ca31c37d0a661e5aa30c28f05b1517e21b809c9f1f16747c78652a67f15b499f545d8a3e1dfa418c76b0e0e0a3c418879483fb07f4154545ba7d61372a2cc74323121e5292fc0b724bd515e2a0928ea8ab0c6416c54538e3a1e82410c81110420b62a28c65f0f25513e14782aaa89b14542a450b78a5642da105c1e904b6082a44cc51f1131512e19082aca89319d40698472a88f1ba43c454458cb61e5a439c8730939510e21b80c9013951060d893048c6718fc319857ca7e714bc9f9543f86e21e52a1ec60b0b3a193aa1dc3570db61df2a1ccee50955505629183650a720e2c91f87a10f4618dca0a541786ca505aa17c0ad285d50de0f7826901a61a0c1c78250a86b)))) (q (q (ReplayFast.packedGroup 6 0x1a1c67a802b19f24eaca6c909f8bae143c28284fd0a16363484f940500b6015c02c8e431b5634446b590a705ce0792a62ce131c8236229d5c02b0bae143c0a884fd02a649b422b842527564fc6a6c8e12a75700ac9d58e370b62017473f4cf9999600146f58cf50bae143c0a884fd02a633e472993931b1e49b470f845708524eae21f8a8aa727427ca0280571cea11ac68c4cf9800a37ac6658cf50bae33e43594f9f876605440a9817b24da009c0268e611a7e35a66b381411ad139962b986569cc30ecc73088a9247a4e4c7a881411ace35ba730d39b1f3e397267cc68726060ecc015815102a6182c2e58cf90f7a1f0491e88ad1b3605ec2d0926d272615f47198f51279e0a8c2d78e610d7e39929c9c15102a605ec9368027009a351c7a88d3e99f300aca01808700b2359c67c5303a13e501402b80591ace35e467cc46b1a0533d63438ceb19ce39641d98e8d19ae161c0178cd50f7a1f0491e9265115a062474a8cd902fa33d42ee8cdf0b5a16bc2068cf119f212e49e64cf58d0e178439f82a119ae00bc2c3833309fa0f0c9cd93cf0db233c42d585af19ea182c67c81150cb13356043805919a93a3672c83b302a2054c0bd8027009a334c0a08cd59ace335272cc15102a6338c72c85b100ba49b466f80311cff4fd49e74e738056536272cccd719c6390602e93f09c47143c282846c9c0701a446d4de189724eaa67cccf91b32427ca02805d00ae3a8c724846b1a4536e602d80869b2701741f04d778c164b8a6b3c151029e12ec09b4d518b0a161c6e780511b0934760cc821899df05440a985792605336e7a8884710d210fc2008484997f4cac3c44ca98ad6195a421c059010d065e00880130b2a0d0428586a50c164bbc30240b98fee214c1f14005832e02e46f08cdb1086373c6ed80511b0a08140228ca90052061c3f487ed0f8e1f0465f8ddf1bae110420380a3000a021a65fc4190a1e13f422d927e908702e466d8de1032e162c2218cbf040a36146ed8043195200a467783c1108647fc0268d35008632a40a8814f0282359c6e59321026e06dc16884bb1b3e4d446e94cef880a377c0e78dca997f13f428783b908ba02e466d8de108860ccc1a2821f144d02e605c8333068a087c0cb8d511c46347465f8043298a13f4287845d19de396421f8a269a3b02e40cb8d511c4633bc0148d771cfe101468e94db1c8211ac74686910b5a3cfc72c4d1d8172065c6a88e23005233bc6bb8e7f080a3474a0187bd247a3d4472c4d779c4635dc6c981cf1c0535de3d487ed109235dc7ab8e589aef100c72c4d5199de00a40288045009e53146c98cbf1aa24e4ca648e73028235dca658e7f11361f948ff8151029e4c8409b8e0305a212ec1738e4126a236e2a65c029028235dc4678e4100ba021c1fe8e58a9931ef493292b10afe143c27e845b079d4e4e0228cbf00a2364c01493930f7a49949fe8e7f083239ca9c9c3f3010e0174739840d1c813e8604980a281730ccc1a2821f032e02e46658fa10a1e13f4022845d008a080ca6a8a269f4300a464b80450086337ca628cd71f4233b40ec8cdca657165c3aa86049f43226c3f688491f42339a05cd32b2726338c040939701714e4e995819727260ff467353938052017404387bd247a4994a648cd70b1a4e4aa64c02902a2054c9368cdf0b1653541e05393a98a4ac466b532b810202e499593930882531e71b939788d603d29c9c50f09fa116c1998345043e4e4a995c50f09fa116c9958203032e0ccc1a2821f144e017422094d51cae014434b93f1217d4cae05c8197272e163499587e90f8e080c01494c70146001481c808101ea11ac73583fd1c9938f671e83fd1ca5531e2c6802908825354a6383f3081e40e402e8e36a98f10e493f539784060ccc1a2821f0a1e054427e81531b3649b40e7845d144e110c6f7534787824b5e42280869b0f020407a40b9868a0cec05c80d304a135866b48def1a3f0b9c9904adb809e34b445ac151029e05046c38d6105ce04d205cc19706660d1410f92d7298a02e43468adb268e328445a92d31b0522d696b8adb268e347c6508333068a087c0cb80b90d1a5314014939724b222d40e18d86a98714b4a5148b5805232840f28d9105ce358402c88b5010e10140a08d89009e34b245ac5810d1a181c3de88b50c5a110485f53978b56174c2e38d8b1b2201742c083ff25fd4d1e68f8333068a087c0cb92d70172181ca62868d0b1a061c3f488b70c5a11044058261045a36bca628333068a087c51786af038637da68fcadb06660d1410f819725ae02e4a62802919ae325c2c692b10fca47fc68f8cd925f7016c99c4d1f8d1a335c2c68029256249944548d1f19da070c66e4d1f8b5a177420283ff19be338c675804f27fe2d1e669814119a92b6e0468196817353146ca8cf10052143c27e81870fd21f1c97d8045009e33046a9845b1cba110428781510a0a13f4285814f168e2b6c05180b91a3e050473a8d7908da12ec9c852fb99e2143c27e845d25f6389a96bc333068a087c287815109fa054c936845d25ae389c9a38cf0a727080c51352d789fa143c0a9815124da11740cb8333068a087c346804302a6054493692d704064d1c65693931b4e4b4e11685b900b6098496981a4a727054c0a8926d036e37ba9a3c20325f7110c51352d78d1a181c0218c9725ae) (q (ReplayFast.packedGroup 6 0x8ac4cb4971844605440a989d31c6e0ecc4b8817b0086009a4b8cdaf19ce088c6f5834506660cec10c90bf03fe039c1258d15045602344b849d387b2088c287850501ce11ba404c3d91c45088e64b8cb3044638dc02e8cad1bd6339c4e98ca50a1e14142368cc526aa36bc0dd8809217d33161118c971c6e32cc6f589d3194a00141a281510666054c1f98e3d07f232fc70c926d0431325e0028deb13a6088c652850f068a0544199850502a6335c21c8c97195a11b49c4821924da32c40dd8cc5087e384c9aa8da6998b338c9aa8cd8995b05440a98cd524da398264bccd7087237ac4e98223194a0014287834502a20ccc2828153192e10fc656926d0432331266bccd7199533e606980f499d70ccc27e860519f2076a65fc595197d335e0028deb13a6088c6528595068a0544199815319ae0fcc1fe84031c7a384c936821919d6390c65fc60b0d4a170465f865099d7143c282865b08d9335e6f589d3044632946b98ce300ba05440a98ceb19ae49b47308cdf1b47021c3de923d26ca0f02675c05d000a16546f583450666060c0178219010e1ef43dd87bf247a4ad443493dd19be35e4678860b0d4a4e243288ceb25d633626b9cd731bd6088c726802b00ba20226b9cdeb13a6088c65280050a1e0d14199850509fa142c6d182191b1a0174015859527b2021c6ca87bb0c161a949c492b51ae5368e6f589d3044632946d181cf1be5368e015805d259a37ac4e98223194a06ec0e792eb1b4535e634984849ae719449598ceb25d6360a675c3b10b82054419984fd02a605f4971802707923e7c3024cc5a71211b265ecd95039e3812652cced197a395c71f8ca507fa143c0a884fd02a633146c8926d08ae10945454cc580ba0ff40158808994b01741fe802b02a2054c21f8e2124da3644404d3652071088e4e98223101232f4652815302a20ecc0be8027009e35340a08d7327fe39ba652cdeb13a6202465e8223194a3882660c1411ae532960a98151076605f4013802919da395c6508d91036e37fa650c403213d20260a981510766088c0be8027000a0d1419983410a161654404860b0d4a4b8c0dd82190ca6194495983c926b648bc38a86e10d91327670f84031ca5317e3de92651d2d315e29993b2900f174c40380d324b1202611185050a1e20242394b47828235ba404c0d3248e070c6fd880786760d0493c88cf05f1088e6f5834502a20cec0a98e83168e325c6598ca5272e0934660822d0b721a4c62b926d194200d40ff82611012201c93288b904464ac262bcca51966325c287833b09fa0d0422b8cad087e32e493c88cf198a0bfc64e82d717152d1e6f58e830766143c27e8c5719b2016c5a38c5f08ae398404387bb23fe4ce47468cf098bf2d1c62b8cd900b637ac0a8815324da4e5c66a8cf1010e4b8499c4b4798ae339c741840319be33ac9a688cf168d315e74183b318be493462b8db3269a233c69781411ac5315e62f83b31d0649349cb80050b2a35e473a934d119e315a6bcc05b06660d140a9815124da08641f98deb0676053c32d822d0b724ce412687f510d2493c349937f072605c42a38d79090d493e0a9815124da42fc0ff8a1ca49b37ac28784fd08ae3a34926924f00b608b499c87f30fea499440592ab2606100c3d490bea60738646c4869327514aae0e78df7080638ca927cdaf0806369a926ce5d0806389a746c0050b2a0d140a8833302a6493262fcdeb1d0600142ca83b30a1e0d140a8833309fa054c746845718be493630586a50ca608640bd924e9f3f1b843c44c5f805617141d9815102a63e7c0bd8027009a493402d80870f7a1eec3df923d23fe21a499c8e5d1c4e354c21f82a31d3e39d42098c5f265549367cf815302a20ecc0bd8027009a429e69781411ac6233c6d94f9f80563e7c6d78da71b06427e3d492371ead3e7e015805b010e1ef43dd926523fe4ce46ca87a91c4d3a366f58e83068a0544199815324da103c10c93971d1a016c6e34e8d9b8e00ac04387bb23fe054c0a8926d267236540ff8a249d07274c6f58ced197a395c6db8e8d272e3a0a746c05b005605440a98693045a4ce43fa87f710161f04130808703fe100c6c8926d1c4139ce68f8d729cc300ac0188cde9cb3493432840a3a556028a67cc7570f1132fe19984fd197d3356017802b19ad32c671983f91c99274e0028cd513a60fcc6f5815102a633d42cf926d19f2325c6508cb303fe00d49fe83fb0fd232c43e3846b19323e846bcc439079d33e64e98cd5080e0ffca634cd593a605440a98cd524da33d667a8405080e386267accb3080232b266ac9d31bd6332c0a88153080a101c1ff8e191ca6339c72e90bf1c6e0ec434881ff27fa1fa44058261045a36bc0be93ff004e35bc02781411a8d315e6a981411af12b6e73a939b1c3d274e6f58ccb13a633ac673869b1cb23a3466b8587005e33543e088ad0bba16b49cb8cf093a737ac66589d315b64eac34d8e6a95b74e5c28784fd02a605444e9926d08ae37ac6658cf50bae2b6c34d8cf91c3e10a421f8c5699f337ac66589d315b61a6c7cf4adb82a605449368e531cba38643488e6093a737ac6658e73213e274c981939293a737ac6658e73213e0ecc67a85d702a2054c6c790bf0d3633e46ca85ad1e7e362420689d3004e2b6c0ef4cf99bd6332c7399397213d33d66f58ccb000a) (ReplayFast.packedGroup 6 0x161464a8087046a11ac72e939b1bad08d602b8d148297142c6528b171a86002c02580470092052c11a869b0e7611ac4098585192a4e6c9e785e11b2a354c2d7873f1d46381417492f3044a2b6c423884b10161ebc131818907261fba56dd39b05463a7c6f08ada992b002c0a788a9115a48f493287c10786021c02c88b51a56347c69d48b5a72a22d2409c14f1a7e05046b0473b8d36012c024804707663a6c39d8d891a7e34342c38057010e1ef43e09265115a06242ee82a70b5e16b47158e2f1026389a39dc69b00160124023873b029e212c91e87c31152021c9e7805700b216bc6818d2305e64c8239dc69b0e761ef4043805700b2340c6b38d188e7716141e192650e7622b43e0808700ae34149ca8d008e7749942c283c31d364f3c2f085af0e7e32546968d5903120a8436c8d570b3a1cea64ad3cf0b5e4e6c932858507860ecc74d82a3272a36546cc8d971027182c35f859d25c508d66528b171a86012c02480471b0a373c6a88d3501c6342402b80870f7a48f493293950785052e6a1800b162e142c0a5808700b601646b18d671b65052e6528d430092011c0258011162e142c04f87c1115a35ac11a805b029508d63e088ad0f7a48f41d98e9b1b3e369c9558d2f0d36182c2e582a3279e36fc2d7859d1b861afc2be414b8b0e1ef4932818911360d543e088ad0f7647fc0a58e951cfe4a6c64a868f03d208d44094d6b9b1236146c185850d3616cc2ee4d43962e142c1d98ca51d3605440a98e831a8610e42298d6b1b16021c3de87bb247a47fc9d992ad1b12369c0bd88b3004e01dc9c94d8b82a2054c02a805b004e05ec6c14d6b994a2c5c6a1850b07663a0c6b58e9b08a610e43de87c1247a22b49d992ad1d2a369a6a1c50b07663a0c58b8ca502a602d40fd8d4311361fb43e08d6b810e016c02b80e31a0d350e74d8153016a085c0fd83b31d0636146c1869b00b616cc66280871b2a1eec3e091ff115a22cc9e78d42962f142c1d98ca501023a6c0148031005e00b47419091162d350e2359392962f362469f85a1042e067c15c81e28a17329474d8e230c16427c2858029006200bc0168d430d362c5c22994c51a7e168410b819f057237ba58bc153162d350e74d81531a234e5c58bc0b5042e2c5c6c4450b8a16536471b450b9a86142c3de808700ba015c0718d108a173a6c287850509fa142c0a9923d24ca35ac9f892ad087202d40fd8217113653646c64d6ba1223a6a6a1ce9b0c1602b40578049008e012c0a78d430f7a021c02e805b00b236ac6b58d1f1be5350e74d92651a8634fca628d890d0e161c0c48653054e16747154d43a4ca48f42c283c329b2350c6c593958212062284fce9b02a6374c02e85b1272a021c3de87c1247a499445693ab276602d46a885dd0d0e427a9d9c43908a6375c9568dcea7573a6c0fd8217113636129cac15327294ea60fd80b4a72f114c70c539382a634349c98d04a72b00a4018802f1b9e36149c9c45325c3085c05a52cd80524b3a963c02b26a93296002800b258e00ac6528cdca58f00146b792c700ea393497092cd26aa36da9b2c1152607141419d87a0a5c316c41ff92cea5b716141e052cd87fa395a963cd6f20754aae6db8dbb2736369a6b7c081000a339e03b80f4801334546b78ce71b5e4aac015809304560022955c0872806329293ed24b0efd493e1828138a49b03c422b50c18e5e0bfa01bc15102a600da84fc33309fa1954329859d0f113eb60a881530aea15dc0134fa180d640ea79fc0ed0009002600487ba9d2f4b840d14e8da4024ac2741c15102a605f403e80268abb164c01e8123a5b64ac205dc2370b724302004c1750f9247fc0d281a30176157409180089cff101c2d993ee9cc314cc0af4e138bc60f026b9c5cf07e1349e2c085dc99db33d473f8e1899bf375c72e93391b5d33668fa83988fff1ffc41d4cd387f64f0a668c50f0a0a11ca656c533218a47c49504c99800a32b40668c98998b08b49ca9338995b02dc07a4ca582a200b466a8fad19a51ea634889d4844700f42c98cd10f5100de2b38569004d00161118005006e07046fb4037844600140be8c971bd605440a98cad038a06e46528cc51c42364471f843f006e07fc2c992b107ea334691b83c0998b143c28284fd0a161a6c6628cd11ea23cfc42585b10f5e4ff46c64cd19c2636242d893fd0b0e49f2662c3fb0802384a656c223000a070466e4ca5876633124e9d3fd12e34fec3f447c7876611b222fc109258d00166528333068a32b410c8971044637ac002845f13a64f146688cd7006a07fc66c93fd0fd21fb43e3884919be3d44a734cdf8b3e011404883d308723e846934cd99a3608ac6db4cd79b0608ac6824cd18a1e14142ca93892566133423749d386760d1412589030446274c64bc15102a60ec4022802693a725c44e982230a1e054427e815308ae325c662c08d004d117e1a289d3066632b410c8971044637ac002850f02a2141427e815319c6336466883b308e6335c013804508ae337c662938908be33b266bc0050a0a143c111897106760d1412589d319c632b46f58cd919a208ac2398333043215a40488991099a331628784fd08ae337c9c4840119d932b6111850f02a214140a9817b0086009c1d9846f194b039c1114c978766088c6f58ce31c2610fc07383b31b560d1419d824b1a22))) (q (ReplayFast.packedGroup 6 0x26004819700e23cfa004c0091995065e0cb8009100e32620cbcfa11e7d054e01e880a829701a446c40dd81da076a02ac03d0b264ac2004ce9b0012015406e808102a601d407a83f30295054e1f980050297484465840dd9d36052c00480551c7a0fcc2ca808101ba1a942e08851197e181439d800481bb388c02ac19702963a6c28783450a0a0cec1d98e8300aa001403b824b109611ca02ac0e300120fcc74d92110766065c741814b0b8a0d14282833b0496334430586a510961a1464e92790f41002602a88070011015600480e30766065c741805500b6015c68340558766065c7418deb02a6054402a802702f63eb4677800902963a6c9b880dd0d4a38cc0bd814b1d364dc41d981971d0637ac01880870f7a1eec91e91ff0a16069421c93dd0782335c81841a5832e0ecc741814b1d364dc40bd850b0062021c3dd91ff0b8a37ac2ca808102a602d432781fb19d615741f28cd7034a068c30185bd05a21ce46cc450b82a6360c404850b0ab90156004814b1d364dc41d981971d0637ac1a2833b02a6015403b824b10964f1406e8217039e02d421c8def0062021c3de87bb247a47fc1e08559034a371a425c0190b8a0ecc2ca860b0d4a1a142be83e91096181206ec8b301ba386466f803129c922ce0a98d951c4e00bc2ae808703f61ef405a923d27bd03760a9869301ba07ec05a843910124ce499a87f49013360c6d3802f25ae4f7206eccc51b0615746d340099ade065c6f58809000a002445980550032006c74d814b0b2a338c01580870f7647fc81d80751b564ce4721860b0d4a170406e864e8013015400d8e371d0601ec03b80091bed22ce21c8005010222d4673800500aa20246f5814b1d36338c428802b010e1efc43488b2916b4acc404814b081e3932459cd791c8520260a58809005622cc66a81cf19b9202640488b387b2201a404c3d91d36052c002801b003222cc30586a50b82202406ec0dd0c160ccc27e93649013001474d814b07b22024459903b00ea165430586a50c9e4d5495984191b6522ce02e8deb02964b3c2ac85b719e240e465e4809800a0f640a58e9b1012214600c801b0b2a182c35285c10afa181406e884b8a0a0cec38987a081bb143c28280dd0d09202e1e092372561201e28785050f5f038c23740dd81ba11ba39dc75b042e076a285c4392751065e00580050096065c6e7850b0806375a285c1970296142c0e18dca8a17065c2858dd300160014014814b1d36367c39d8de32796038c684473b8b8a002c00283450676201c235824a8a17002c00281971d36052c02e8dcb0386367c40485c1100e089440541978052052c0cb873b0f5e142c0e18df3278e3812423c0e300091ebe74d814b0e76171c282850f001600144038249032e11ba39dc73b032e002c0028e9b02960d1419d87af0b82201c409c0d304951ebe00580050096369c6d583f900524f1c6dd473b80b6065c005800500523a6c0a5850b0e76170440382250f5e202c72485bd2791202e2df8faa8f5f3a6c0cb814b0a161cec35285c100221654009860b001600143f7833309fa045239dc02900b6021c3dd91ff256a4ce49758e428a17002c002804b1961065e005800502963a6c28785050b8a1ebc2858413032e1cea285c5c5008e012c005850b0096327402d804900523a6c04387bd0f7648f48ff933910160f046c78e75087215740fd93889017012474d85590b2606946ca8225100f00440098595066613f430586a50d0a4d943f7c64f016619423d7ce9b02961ebc3f781c31bf51fbe2e2800b0a1e141420981970386201c23947af8296002c0028047214d1cee07184728a1734fc6b48e1e8297020474d8ca502960fcc9088cf50296329474d83f3242238842018e568297052c3d78db70fde38fc28585bf2599142e0a587af1b6e016c652850b1c4200c40408e9b0e76021c6c887bd0b42085c0cf923d03c60ae415d8d4d05463a123f7c14b0f5e36dc02d8ca51bbe142c71080311d36054c3f7800b00ee1cec68d80871b221ef43dd8217247a47fc05a934908724afa3f7c3b3029632940a881530fde36440bd8049004d1fbe65287af029636dc02d850b1c4200c404387bd24ca48f42c9873b0786062402381091a991ebe0a58ca5029e1ebc1d98e830fde37fc02c8e728fdf052c652850b1c421ebc1d98e83009236442c980471a9a01f401880870f7a48f493288b507851ebe2858e2100623a6c0a98e3f00ba1ebc6c88217009202d421c8da28f5f01742858e210e76011c6a6859300ba00c474d814f010e1ef43dd8dff247a499495a82a303123a1473782a10b3a1d6437a86bf1d0e2284739473b8a1638842c9803102a6021c2ae87bd03f648f442880b48a173a6c11ac59f0096423a0a5cca51d36054c0a58235005200c40178d10846b052c2858ca5046a1cec42383b31d06012c70c473b994a142c11a83b30e763a0c025804710251cee285814b046a1fbc0a881530e7649b485f8e5d1bae36bc2c387ae8e771cec6e747ef80aa01f403b8dd7101636ba11ac2350296142c3f788479b5e016c6eb846b10173454a7288b28fdf08d41dc814b0e76375a3d7c05b11b51cee0408e5d0b5a1a446d7805b19d908d6652850b07663a0c023814b1a8e142c6528585029608d43de923d24ca0f0c03e83b31d0601242c288b4846b0ecc74180470092) (q (ReplayFast.packedGroup 6 0x19dca7754f980d601bc12554f78ede337c95285450b924d2294ed29d074d4ece1b993b2a9eb045c68354f38026009408654f18a821e8c3d086771bbd53be33e94aca9db0d8437686490f0d4abe37d8117255d53ae28e8778a9cf196ca314e3f9c7e1f7aa72c3e708e1538630b8778a9bf171c0f254dd891e1c543718e829caf18cc72b857ca5570df429992ab28c5536e1fb8f10a8170df4a0554d985260bd2a69cef51ff6050482954d180da04d2a67c5c30f4953361f294cb8a7611b2a64c10d058932662a08cbd19321e8aa63c53106fa344409292aaa98b0dec9f942b385660d2aa60d3db297f01b409d54718b924cfc39a546f8df61e62a2ec65b28c6514647987e127c1502e0f7824b245602dc32d940b1cc150ee8f88d88a8634a9c683542983ca0774979c06f25e5429603790a4a8230414166540ba3e2518aa02c81f0fa1500e38e8cdea7ff14bc6c453fd84d607bc9e3520d871a48329e3c38d278d4fee39193f182620be29f7c11b05b94fb629d838b0e5e4f2a9f0c53325414f7e7f684c6a7bb0dac1cc47eb82421c3c16f46df8fd61b7a464c545072223229edc29501f60b129ecc3530ef94f5e39787a4a79719c43d253c9906a0e729e3c67524a14f161a88a2ca787190c66b52cd8cb64b329d9c70728a142463219090a75714ec697539b8df6196c3cc5397831a09f410e53958bfa109a9c9c71d027a1e229c8c64504392b6e952866515b54dc60fb8e56a6cf17643a35365886a19dc30a535587ca108a9a4d21502293a8e0c182c6919323247518de0a67719c406d530d8a824de2975c64125114b8e32d92d78df63782966c0b726f14afe6e588f4a5670f9423852af9a324aae8f8815ca5373464767815ca51b150c33a928ca52317fc356528d81be4de2942c1811c914a0633992a4a4bf518c92f8e60a4f3110c899526f89ea50a2739c6831ce548de19b82c4a45f1dd40f9834aa4330d840cd86eb058d449e32d80b7216542d61698238a14f1c7474a50a18c4a07a410440db8a821e8a062c0db0189427e2ff827d031a0772848c27d19a1423e1468828a08747dc3bf503982a20a549064f358da63cd2818c6ef058d3eae8fa81589f431b2c3a14f9386de37dc6764f5786de33646764f3f8c16086a464c1b3119201d446d466f89aa19ba751cfd1119201e40b44e9f87163a562a087a09d0f048482d4e37867e0cc41a28e3698470cfc19882c6960f308c08e8b069d0b14743bf4e83852e1b2273fc7d7107939d628f8a9e9ce70e3c06f92529cbb1c6c9404e57886a1852724c295004d390e375875e9c7f1f540a34ddf8e5a377a71ec431086607e271bd22320860d2a710c36d1c4138be0d082de9c571f6446b4e27a8320b7a711c18d03bd38861b58b909c3f0a5c1a54e198aca158439c48b79b460b323f4c8b70fd11f1e1da87c69c0b01e44644dff833608726fdccd9254137de8fa83949be7007409d46c58d8a15f26f7c09b03f1378e0cc821c9bc315141c887a48cff19fc2be4ddf8e4e15f26e9c1f327ad373e1b5921a9b9720fc1cc4dc786de057a6e1c67304d61ab26dfc389069536ee13e818d19a20b126dbc1250a6205726d9c62328b936be32d82389b570f1c2d44da7852635aa6d1c33f04411c8638b87210af9367e333866d0af9366614990a09b2f06340f24d958a7611ca337c3e5099519a6334866f0af936463b592848e770fec39d40bb80c202ea693c5b31a4d363e1a994be9b1b145424e42e587f60b926c5c5b1267536261bd94309a0710bc6814d858a52484a404c5831011201e2c88806994300bc6504d8380ba4f6a22fc35708bd35e629894c09adf0a0c9f04d6b86c24fb26b4c0732721359e01a8f5685c703fc171476d80c24d22304c76d0c110a460bc829091171db444547a782f21e9a407c179101d348e1328d229a3314cc68c4d1186ee34426b1c53726f1358629b8d0099af0d8c66b4cbd8a8232f26acc5212769355e13794109aa71474a1d42a380760a8a450c04f2815019e03388a09aa348649574d078a86341a46cc5a111b121462d188509a870ecc7414d3f86be51ba69ac41d1f2534be03e922e9a5b01449864d2b86fa47cc47485331a32057437d81170991348e1c7867f035a48aa68fc51708fa153268dc53311ba239c8f988e9107e057ca31822f24e534661be87949a2b06a49824d118a5e449a686c52f06e21c14a38839c9a1314e41c587a09a0f0e3406f81689a0b14ac2a54d03a4de115a45ec13111793406290855699eb4a340ae42d391d21e5c3c984ef05a620a2678c339065a09ec10d4cef88e613e42ab4ced8a6204740ae4ceb84ba237a673c52d0ed6153494288910cb647cc94880b702bd231e1bb88c699c7152c941879498230e1c6084cdf8a8a0e443d04cdda52a153266bc6e90f0d335633892a499a30cfc197818d043532fe1a991e4997b19f438c879c996301d49794ca5809e509a64ec64d2511326633b857c8f731ee40af4c95871e19cc3cf4b178e324d9a56dc3910a8a4a943d0866b26cd236e1c890b491b3012410b819e916b112c227851085c316746bb42df85c20c8416f4113808e4d7408948b380b64a6a428c04f07ad212e2cc84cc901712e439b48098b5e1d042ef4807854e062239dc06905c9143e91e92da8a17071c16441a580f6359a0cbc9930d0627720a9c59302a5) (ReplayFast.packedGroup 6 0xaac06982510cb62b1450994630a66200a155c2ab15892f161d3838117222b125dad1f3103e20a40ac823105b12e46509853310063624522480391e61f849508a6e8557284c5c882ab1856200c5e24b918a662d245af94511b110aae31282ab176a2e42401c65f0a66053414783770ed6096caf581e911da1f744015619850a1b5c1bf833106ba5864b0dc1a910254896912877eac332afcaffd0f9145a57be12d8a449007200c3cc95ff047148b614795ea965f16542ce875e960f2cbc5834c7986ea57ba5fcc595245916962d286f097df2fbc63c8bf897df1b545f75617861606a49dd8c10ac2b169437b56138b42067ab08c29f0695583e26d911cac1b1a5488942ef8722500c129813a853f0bbc14f558986d65622362d2150d8a1442b05c6490dce1e1aaa5c14f0ee2488caa5429f81fe1b1c14f541986ea5062b04c14d1425581e8f68d10ac0b0d4c6a995b9a412237a8c4d1890e890aae15595b922bd568608d95a0aabf0ddcaaf5161870e4582b01c35f2b770dfcadd55e98c4a57a2b00c23721a50ab61a782acabff0b5c0ae55e38532578aafec1311a0d57ee1a7839aabcf0d4c3bf48199032579aafcc48f0a2157de38a848f098957d638a871f0c6557ce11382d8a583173c960549182125242af8d3e10e0e57be3ef882327dd57b61ba837d185957ae0f48355102157a636a877aa7df0a3c9f755e786ae1e02af2c5610b4254baaf1c30b1a2954961be9524abc347dc6d952af870e06a41be85331a2a4abc17b4bb5851e506c5da55dfa3ee1dec152c7fd10220a9410455dd89d21dfaadcd22d0c1656e264ec3651939576e9ee94bb05bd3e7e1b28f9eabb30d941a554f787221dc40a79223247e18dca7b504d86e641325f7c6d317dd31e636c8c78abaf15042be8ddf0cfa1e92aeac3852b5555d61be9574aba709940d4838728154ee627a93b8a45709940d483872455558e1b89562aba3124c36455cf86ee557c387812111a952f614794bca96f0e3406f94b6ab9b17641dd8408ab9747cc474925ea8371b6c28e81092835572632d8790ab8f09940f780df182157161a795b6aabf14bcaaf55c387ca109aae0c3571b6556fe32286b4ab7b05ec0be81dcab770c241d3559b86520a34acd55b98ac21a12acbc1212b2d563eac78834ab6f0dc41cc55b58c821e12ad9c83511d24fca16dc70705b556c61b58371185956be58b95a98a4a56a2121c42f048611caacec6010d6920c60ee959d03c50b6e1bb828f029a14cc68c8c57106223bc05b81e710460b6c12555ad870209b4ad5c313074d56a632386e70f094f5e1c593d6a137149494487890c6a191c84d46d786fe0c1c1d346cf8d9e1b5c2af55a78db20ab2ad2c5c50af908fe365823e9a6f149432093b49a6734cc69b8810ab4723a46c4425583520952a3dc387035209b418395a30fc223cc68c94630df6196ca3d55a3860e09b41be85331cc2057405b81172b3f567c60855a186ea207c8f982d902b2068405b824aab3f0cfc68a50a78716429a123c675292d026e123809aab3b010ca47559b85ee56660d08238ab2f0ddc38788d51a21206e3eb881a9cb3167472c559586de0e52ac9c2ed0495564614c834aab1f47cc7305161a3e623a494d833f24bd0c8e0848aaa8557197c8b0423f83060aaa11dc23f064608eaac6c59b0439562e3658760ab134874a5d8394a4bf0df492f4db786ea36da8b1c6d522c55066092853105ba50640ae558784ea0e041d355858092011c162450b8a160b3233fc6790cfd560e30081e4ab030d8c00994ad2aff0b2402682c6808301040ed557d8a660df40ae4e6186fa3982abdc3e7084955e60228458aaef4a6c41a4e7f9cfe051aabac39923ea4f82ab9c67526f155c62a280df2adf10bc3418472aadb0f949efc53b27bd55a606f9568965f048408d8b2eaad7196c05b824eaad319d412755678ae615ac39c5441825a5102ab2c59d0ca1558e95f8796a8bf07d4a2f509da1e642741028f62aac3506416c539fa8c60df4299939eaabf1c3c3cc52d98eea4b62aaec52f0f2d556e33d86810af955662b58650aaaf04b40938026aaab01e41255553858e013495342d586ee14cc68c82d502b9387e3b98e1eaaa32b04537870715894e2e1b194468137026c9c5554f872215143d2954d91b6130c238554b8a4a4a2431a94f6aa9310bc3388472aa8f180435950c98e124322aa2c4910a21550e7c1954186a20e6a6d7c1a11b5d54fe3ef953d8faa0512a9dc6cb020a52429f2c47308e210d49f253fb87124fea751c6cb1d454a6e299837d253554e646e91e4a53747cc474929aa8a70e2ca2955378df6133aa9ac07b0275541621784730cce54126dfc2931b7d54ce3f0832aaa630d648f2552f83ba07940379258aa5b0dd45c8552b81fa0432a94c5250c821e32a93c01d021954969f988f30fc233b2a91c5a1245942d61bd88012169536609894d8aa430dc41cd551f8a7e05a2a8ec71d05f1546e2fe8766a7e30a4c9f851fb8cbe0dec8fd8d88aa330dec32f823c828702040a155178bb21a8aa8ac54326f1544e1f5846caa2353bca2b550f8e12123409284aaaa1b0e141d3550b8bfe1ad2a84c3852675541e2ce85970d555416239866d0afa18c42d18454aa0719ac3cf55018a8a4852a67c5c1299d53fe38494fd891a33d62988cf4a9f707bc132821aa9df))))) (q (q (q (ReplayFast.packedGroup 6 0x14249fc8e008a13373468583f30a0614240388ce109924f34073967a99c337346d28d0b039a07240dc80710766010c1a3850d068614240bd80ed01ce027401381031c0e37e47188da91ba2338468785af208d37e62008df89c0f169c4504dcd9a160fcc0e681b9067a0d0c0368dcd11760bdc70384bb1c5a4f34b3d4e07839a37f26e6cda51a163734700ce0107f6100470a4e019c720fdc70d4dcd87e64fe26d2c1d1039a3802685c1cd03a2380407381b9039207347038dcd23fe36949ce8d0a9c5b12ec9944e07839a07247038dcc9c171a3c6ea85cb1bc9381e45381cd037207447038e009c131dd43b9817b0762169c2be4e078eea14341a4850309f605ec70383b31c16169c9608e089c1736946f885b31c164f3a703ce071c5a37d46f885851b1637e2716c7750ee605ec1d885a70afa17247044e0b8d3637e2704cdfd1c164cc44048e089c0f37d470390ad1b49384e2c285831c59122e21e858b1c26122a3b6c5bf0eda480402a56cd86be1e22b65c20125615b261879586ad8f11f4311927cad8b17042e681de8c5b1a2c30382050c595b0e1b7834f051e0e545da8834ab270cfcac952959a0a4a549ee431b86e21464a26423d86da09741cd831b04795b0632f8d90ad7f191435856bd86b2189493e56bb8a5a49f2a23c3630a46511ab5cc3850f415ade08d953f2541062e2c9818a86830d0419d82f4ad674674b599180ad6b1d443a79152a5d316fc97456b387ea46c295fd2bf287d5ac6296854d2506346227fc4ff0aad5abe1ad966d074d062e0c583c4a53b0d7494e56ad816209fc10e56ab86be1e1a6a8c34f04be18946a856a982360dd4a505597851e565aac7d58f0739550612f9540ad4f0dc46e5854ca89b0d4c6828dcb9b96227221dc6d30a3e1da42468529289a2244449887123ee12643be8779063a10ec417542186a6097c31294212a815a9634f87b5112d5a8eb4f8398ad430d7c975569fabfe20f2b4ec38f0f3d5a6e1be93f2ad330d3c1cc56978a52152a439cd530db621cab39d67308e1582e1bd8ce2aa1f14c4a87509f8622427a669c06319a5517e1b2960a9ceb146473a48078072201a06bc0d728bd574614e95d0a6e319ec9b85695868a002430b8333043d5a4e01790be834f01a40d34ce786fa339a169c37705a5524e29d9492a93f14cca4f52ef8bda4bba93ec51924f9238e03d88e2a8ef0dc4a3b569186ee2e1ab47c51528252696b4789a52c2225b2b47d41306fa0dec4a94d1b86da346aa09c52b2826152ab46c4bb2ced549ea9380b4accb59942a5568b86e20db41b58b94ac330dc4b0c56898a8603449bc51199e0e100479250e781c64ed2868d0e722324342b43c3590ef95a1619682f8ad072264511568186a6410a00ac015001602d24a1c92912921b4c4a1567f8a5614b42948b36acfb0dbc676567b8a06143423956798a76131ab3bc07b07e11f6e3ed854caceb174c2be56739b2a0fc22d4c6eb0b5122de45b83d08b53066c2d44e578afa07cc72b56718ac20fc2b37c3630f19504ea098890acdb0cdc19682c6acd7491c45e8d2eacd314ac1b89298accf153cb32d2950739594e0bd9652acc72334212566186e23642b2fc5030a1a11b2b2ed24703c5596e202916e9b7f053c6df5659816622dc22c55138a76544ab2bc04b2705595678c906f0282406ab29c17f043530ee28b85151875594661b8c01295630e25d5c5170a2a2eaa4f9c5190a2a27caa90c3532a41593e9fc8458ac9b185c004564b840207fc7c05649a4ce0f3c3d585a30595591eb1686ae99bb14ac66e4c478e0e1c3c623486390c620f2b22c5170a2a2a6a45bc051116d590e3838a6c93bf145c28a89deac83145ca55563f86c652b43c6561d89ea5872671c52b19c558f629284549ccb159473244c583661312b1dc379294158c60bd9630ac73185c3575585ab0a02d2b1bc0af004d32a62b08ca8ac6b123c39284c8ac67146428a8ab0a4f349e48a4563182fa076ab17d18f23520ffc78c54d5a9aa3a6a99bc361266d58b62cf83ce96d7110c5b5562b86a20d4c51947db8fb60572a50c52d294205727cbc77105263e5a45bc3610096013c45b562980460044086562787e215b424a56258da64ae2b11c51927b130fe28c8517187d58868f992a09c93488c724834aac3f48241ce50e7845e08ac8735119846e4462818c17b030240c2b0ec4f908d950961a99424a06315ec2b49030ac330d441cc521b997e0d4c90d561186f2530a8a8d0f121ae08b48a84c6d8a32145c28a8c6ca94714b41b794a2a0a3414477981411ff157fe43a854eabe309648784df3802a37caad7c5790ade1ce292fc8e923e607bc134838724bd568e27b86c8976b0de40a68bb4aa2f11eca8b51ed86e247b49f955518af2159c37a554b8722552a3ebc7d70415426e65e8541213618d4943552da3da3622a28c37106de2cea84dd09b2b5e0cb43d0540b829e58440b44bc58342502a3ebd5a30ff50aae52d816b050a0aac2a083850f4249245e28a130fae0de4a9647d78df629bc08d93ef104a0c8c3eb8144978b492455f83070dae0d74aff4b91823a54fc67642ab958a0aac0b58313060e2f145c84c2b86ee57c45604bc594265144aa88d1897230c1c53742ab850a58641558ac506be0e9c1c0816b17222afa401c6cb0f110aae55f8a5b02d62f14196833106ba) (q (ReplayFast.packedGroup 6 0x56a498c0250026043428989291286125c2aa8dbd126e135449885290a9622448f983b311d602dc4598d7911f537161bd94129b7b0ecc80c891d07ea408a088c02500260ec408892151c6604346de8d5c9b8324c408e88fa9b7b125c4944111876238d401280130222125c0868d5e8b670dc46714111876238d42c781111b7a0ec471a80671b3a00f492d85b29b7b0ecc72883b11c6a0fd4736411180ce3674012801305420a9c0888d5e9b6b224c8fb8d529b634a0c2a44dad876a0ec4a414da98a6e343c1d983b5076211bc0738423123936862918d8b8a72155a6bec267246935ee687891c9adb35b44f2862b130135b6311862512f935961c092ca9ab71634b654d558a46351629a85569a63080402a476d84021db2693d5ff11c9349629e85109a430d6ca86418b807a062a68bc26f01a6585a689c5250f111f6e29683750fb5342e2f089008f8f14dc3e34ce99a160ecc1da83b71a1e33a42a9855507ea393472885109a1f0ecc1d896b29a170ecc1d896b30762154c2aa8e351c66485267dc40529b509e6071847082f30d7413c95d482ef05dc0bc881099ef0d6cb644cf384ba49ca674c5530aaa39ac736921499cb09ec0c6821c99c302442114c5587660ed45ff48b387660ed42a188b297ff19c423648d98ee214e490a48b381a211ba453c7570de1222e24b83c49113101c2c28031078221143fb48438c16183c128480b8ac215ac32947f780ae101c043412380ba00bc09146cd8b0e17722f0c3590c4a14643bf4223887e088a2efc2031bf1175691f852302e116ce01e83c28b4b148cb66458180b637e2284c5b30d3617521a4c7750ede1a9432742e581d211ba15dc06327410a8e3b987710ba20ba439a42279d161d0475541c785ea1dcc3b885cf19c1025e3ba8773076659d2033c067036e383a033c5091c1e071c6fe80971b42329c0338da9057636b415188a9247a089a151c5851b1636c2113c0971bfa142465380671b5210147078db5044e370415188ac857710146da82271b8204fc6e28809115222b491e82a38f820a8a09fc7730ee21d4c09f42a380620a8c698804d0572044407d88431ac9019e2848097194e383c0e38da11bfa019c6d68db11c12172c6de86910a060ec40bd85a709f61dd42868349258237142038db5044e10346e09267101210e499a88aa80cf01442848097194e383c0e38da11bfa073c1ec805d00ce109c6d8869b207d019e6d882271b82160c1ff805d1c1201441728d8b1b7a229c45685c9256a1f046e28067010e359401693d11a61025e2848097199d04fe2e784b90e65025e6fe8097027e0ffc02d92c2827f025c8ff88a70fee1f046fe85b31c1e071c3b9876f057616042d3813f1c12169c1d8817b0bc2160c73b458191b2169215dc09723fe229c3fb87c11bfa16cc70781c702f6089c2ef83b10b4e38242f0805b0b02160c15d8e471d22101c9fb840d242233da2f0c5e1080e177434d8e0a8bc31dd428683490a0613ec6ec8e391cc64b042e58e671cbe1d0434885da8bbf383c113809723fe229c3fb87c11bfa071c2d2ce130b4a101c2028e1a8b4b16cc2ee85df1ba21a6c70d409780b637f470781c7012e101c1ff8dd9273a4ce472f8e3908d6345a15dc5831cc5089e3b9876f05761d642d240979c1e236470781c71bfa025c2f08227115a1f042ef805b1c1e071c6fe80970bc2229c99c939d1c52343c23581bf1c29177e0188db8844f384c02d93390b664da41688e010bba177c34d873f1cc620244058031075222cc12e822700b64ce42d9936902ea36e43de87c1247a4b6c366935890171dcc3b88e31244e38a2366c76f0ee21b6436986cd111210b444588ed276631541868bfe8bc316cc02d936905a21dcc3b88dd10b0a23646f38ce50bbe202439f8de91bba1cd440585e11ba9339601893f491b31dcc3b782bb2c29025e70781c7012e37b22f0c583101237a42e48de505ca376209fc2bb0ded025e02d8dfd0b66383c0e79339027e397c34d809705760ae47508d550b0600b42eacd0b0bb9025e02d9339273a34842d383b10b664da416887750a1a0d2428184fb0ee205ec2ea8ea5258239142f093f719e623647478d27114e4ad497481211af601cc04b45e18f761f0495a88ad25d21784251873f0e6d175602d9339273a348470487730ede1bec99685d51af601dc04b8cf327ee1f0445688090bc23a8439f85a4812f016c46c80971d1e49b469380fb115a35543e09398827f37f49ce8e090b66016c9b48e0f0ee61dbc2e48ce527464fdc09f8cfb1c0220246898d4511b233a46928cf69a8b1dcc3b78e5b1d22349634d90bb0b49344e2d387750ede0aec0c68e9119ee114c32b4cfb9bfa383c02d933d19c904fe02d93f705a234947338cfb0d36021c0168d5b057223640508d27114e4ad497484a3024204fc6be4ce59c1217242e5939d0ee61dbc6898e4b1c724cb434d8d6d19ca1f0445688090bc2391c39f82bb0b493396039805b27ee021c672802d012e47746a24e018d2e349a6a7c1411a9d37f670781cf1d1537e63468cc4827f01cc07d813e9beb1dcc3b887330e6a128c1688df093b31c1475649b593b21c1c4da4df1a6824ba26e6c7750ee60eccad24da587fe017499e4d0b80b64fd2670c4b90e7914260e68d0b1b4a14246fe83f326ae4fe46fa83f71be114266d28d0b07e6) (ReplayFast.packedGroup 6 0x4c85f40ef922e03bc4bec28b130d03be00d91b5076245c44cb910b01de33ec4bcc979139a189c4ea40ef876245c40e490bf130225f422180ef1efd265e34689e513aa0eec4f54981840a08047bf80ef2215259610086971301008610281ff2219004e00983b10042470405a8c5512ca3e124c7c3812471245e1d9801b08e202dc1da846d0a86150429394cd129224dc4ef854b112247cc48b898b9cc223ea4c3c01b0d6525b63d8877e92cb08144be4961868e47724afc28b0d61252600d87c6922f25b46bc89f8847b1474246810910e5006e00d823d02de24da00dc917003625224a9c0670431252611e893702da36a432d8ce9123a13444a78371129223cc3f0837111f614cc6e0815c9293518c3cb852f12c1248e21f8f8c803719c400d423d9166248c11e801b0cb619d44a4895f12a6145c6e24949924614ac11e865b07660ed4a31837d11e61f840af80b708de14eca09851713c124a68bd919907f23c8a491c01b17fe253a480c3b3076211e488590fd07ee440a46cc2570739211e1ad8e008d4308047af44558a561e4215ac3771b210ac678782b51e2d08f61da83b1047a115400d8bff129e196c1d988b311d623ec05b939e847b22cc00d86450c2e36b45ff865b129e252448088fb0a320d64012d22528c5006e459801b056223ea00dc929003624dc01283b3076a1504341846f1166277c05b892308fa08f2158c929003624dc3b883b3076a0ec42a086830de602dc48383792986144c90a94b11356115a11ec9652c2226720cbc0eb108d03de16787a0804b0ac411e8929032e004c1da83b100420094350898b01ee02d2350c52311b20ccc91f4025931e0ac4012823d0cb624dc480854f113a20fc44991f7132e261c1da83b1122e58f43504987922e24f447d898713430dbcaa0498f804a08f4494865b02da24dc2a7889323ee38e44c785251292265e685893c931f245c48086a1927a263c12f8d0e856324a411e89970aea159c32986170ee20ac474742b587ee3cca158c3b507624932012c23d12521dc40cb85750ace0ed41d8816f126e268401282b10c2e194c26d853d242a115c0788008856300940b7823d126e52c43504025925205bc49b89a1032e159c2bc84f505621bbc01242b1925205bc49b89a1047a265ca7984f509fa0d7cb5595510d0624a41c287710aea0ecc1da802103f20d2c23782b5056203ac72249978aea159c85d8652931f24f4313892293171dc429c85550aea159c32883b50762485422e8e9b12b335b44fd89870c4e279a350c5750ace194ca3389a4837f06fc3f28d30847b22cc494868304f624a400d8937134224f432d856f0ace0ecc1da854108de08f430280e719f6247211ec9371342150411e854f0a820ed41d9846f0d42039c70346a1912e1ed444891f3016e0ec42eb869d0c2e4c7447d83850a5a057c1bc8375132e262c18383b6847b0ed41d9846f016e24dc2a78891112e47cc3da823d01ce381c2eb86a112b214b40af836f131d08f605b856f0ace1814856823d1385009601291c491b3148c46c401b9252065c29c83b5076611bc00d80e30aaa23640758004a32302c49314d0fad4a153a494c56f0aea1a148c8865b07660ed4069846f0a6e24dc6878929126d4776033821a9a1f23ec4a78ce186fa504a4e8d17b23320fdc8dd499388fe11e44f2495da93652621dbc35f074d08f644e883f112220044ea823d1325065e45983b30762338432d8da9126e343c4ae852d13a2224447483b728c60de40cb49d19a1e36a449b854b0a2a27421dbc8e923e636a449b83b3076a0edc296815d02be518c08b80b72cf211bc2a08ced13f146461d983b50a86037c23749e199da278285dc5250ca126ae30b80e50011268645989aa932f265c31189a0a15b039c67d509586a636ca81fc353252d40661a793dc931f0de44c7495992ca254c12e8958935726ac7d24e5f8a325aa24dec35b1c8d26ae47d9249214e26ac1ba8e5e935714b42a096b90df60e1412983b3076a40643ef91f3104621f4448846f207e26ac08e84ab09ca152a4d5c9bd27de26aa81fc35b061e03ac1d35019a54233b44de4ea5abc220da494c515125133ee1d983b119f652741fb83ff1e0933ee1d983b122ca33ec8c84ea1872605c2748c11d294138a61f98e289d1f00249c74e39829e38e273bc39104a5399e9a588929cc70e14947879f0a7a56ba72fc3791315392e08496b69c8f0c3c1d34d21860234825ffc3b3076a15045ff4e45a46e0e9a71cc7712a0138c61b286430f0d38b61b293e29b5b14946d64e2989c2343a70dc1490faa20e41cc4e15acfa0474a9f4e138df64f52705c64328cd382690494e29ba30dc46e84e0787660ec42124e01860242526fec3531ead37a63748de786c60b226f2c293071654726eac6d3284937461a795b32b6d36f61478709283131568bd84431f09269649189490aea159c00983b1004202d432b8901113218ac472918b1f2221d421f854e92870d4c9ee490d85260c041bf82f48f5f0c440c682ca8223273423e89d4804b044448685250a460094009810d0a260ecc1da83b1125224dc49187af092e45ec23e893d11d65874459944918aa02dc32d89a48f5f248c1d890130f5e3d1421f90228f5f0ecc1da87ae926334141b88dca921b04441d88931129224a44a186db121a0c4489e415b816e))) (q (ReplayFast.packedGroup 6 0x25b21a4c51d10e50b9602283d085470d4c6e793d8844f1464a1242238ac24e0a109c5950c9d074e6b3884527ed06feaf58836834f12ec26e41539976101c72a414b8b621b3209fc067068e0cd410c921112c1025e10085808073025c728813f00723a2c70781d9199e0ff4736413f80723a2c707813f0386372209fc0131c1e025c72880391d1604fc0df87750ee61dc40a58ea70b8207546f681530afa069c4ed41bf8eb639f20d3c4a30ee61dc439989d913ad054e0338d9d0b32165471a81bf1d39052e04b865b2cbd04fe01c8e8b012e394470780671b3a070c0ec8dc9199e4ba401780fb90aa1f0c6dc40399cfa025c728815301f6333c70780390ea60a8c6e480671b3a161c04b8e511bea17247538e03029637b40748d2881f7383c01c87530546372404b8e5100ce36742c383ff1bea1724753873b1cd900e604b8e510072333c1ff80671b3a00bc75685b10b0e175c1d581730ede1dc407d8dc91b4a4c4439f8227034e0b4409f93511be23a743f987f10e0a1bfc932855f18d2187c44d41a7812e39441ff80671b3a00bc2d885870ee2069c109870903a6364c95b92b0842737c43828c1883a707ec2eb82270e7e0ffc0338d9d005e16c42c383ab02e61dbc38487011b26213c429926526be22b40c4861f0d9a0a8474e86871cb1069e3b7877118d21c1c60b413f8ee61dbc2ce86ee81f7025c7288e0f01f606f46f640fb80260ffc2d880671b3a161c2eb877301f64c4436682270d221a5c75382e11d3903ee1ff80671b3a017401793f480733ab4707813f01f6070401c40fb812e143428182e48073025c7288dc91c1e37b40e980391c6a088c736403980da019c6ce85870bae4cc475582271012069c45480fb24ca00e46af41d3812e054c728413f9d5a025c7288d81027e3724451815387f639b209fc1c11c1d025e7078e7d02a6025c74588cf269a36046af81d90282333a04bc1531cfa04fc7568e0f00ce36742eb85870b5e025c1098d5f007249944548e6d080e333c998822703a6176c34d8dec8427054c73e850d09f622842cf87ab08b6025c736840701da333a04bc0671b3a161c0a98e7d027e3ab4707850d09f6084c6c080970072357c450859f0f56116c0768ccf021e00bc8e840978fca49948ff88a9265a20246e48eab02fa168c04b403980ce367401c87730ede062440382a11d561d6498342139cfa054c09f8ead1c1e019c6ce968d097615849d288a11d56357c4049269100d054e4d58ccf136a019c6ce8e350b2600f473e81531bda084c74588cf1b020164043855d0f7a080491e8e9d078210e473e8e0f0eb617143ba876f0b2a18140e183490cae1a1c6e48ea703f63312109c9ab199e39b40a98ded136a019c6ce8e350b2600f473e813f1d5a16bc284869b279e37244568d2f0f8212ec04380591b01054e73689b508ae33f44d58ccf136a019c6ce8e350b2600f409f8ead1c1e06f40ea8dc91d1616f40a98439111248c4694868f08d63a9a0a9c13f1d5a383c0de8dc90b7a075474589b51c6a39f43ba876f02a610f474e82131952195cb46859d1b02089c3d6415380ce36742c9803d0ede054c62c923103f61a1c31286551d39115e7368e3500ce36743ba850d09f61dbc04f843f08ba115c0a981fb0512264c32b49ab936a38d47078e6d0446074c6f6422380ce367411189aa936b38d44da8e8b080239b24dace35136a333c2018e6c936b0764707413f9c1e04fc73e49ab81da33f222ece351d3a019c6ce83470a1a0cd427d8cfd044211741028b6a934b0fac9d8499d867e0cc4162499783fe274a4c9c6550b3e115a4c5c013015658da4c3c0130b4235da4c0c00f263d25f64be89811efa10f47ba49818882110c8b7497da3563e2421f917e92f3033c0b849658e0a51da4afc705287d25660f788b2929f0a4c94d4949a3e659f249ec6fb1b09241e1b8852b0a3240fa3e3c0cf071a494a00dc3530731004e00d87c7002522ce1c69250802722cc009817091f7528c37c822f2825149e29c879c876b0e2c3d143b3839e0872009c013127a0ecc00d847101a602dc1da846d0a82149c0b588fb129e241ca1d8e60926f151494743b186fe0ec248ec30124e9245e2958d8892030decb6043b7870a0eda3d4cfbf2c0244aa2bcc5ff0d6515d608d87da8adf36c485b4013929224dc0098bff00360ecc4a7852b13e6152c44891f308e222cc05b898a8027004c140801b0c861ac22b3c2870dad0ec618093d484f30df467641b98bfa1d92088c35f2b550286069824e8027004c00d83b30762028485540ef8bfa1aca050c01b076609e2009c949126e006c2ba856707660ed448b801308da587429d80a112fa03bc32b835f0f1235ec3aa84de81df252449b89170026028400d895e8143264c08840138762004c0dc91730766464c0778917003615bc2bc87a903b20c4c1838f1d1cc61cd41fc89dd136a02823d4c013229206e64a485750ace194c07785ff122e38a448e40ef8aea159c077897d0ca503be009891700360ecc1d89193237a45cc8d983f7050a261c3d4910c80270a1400980ef0c2e006c0dc869725e906e600989170036185c355897919f603bc4a4893707260ecc1d889e51202259485f81b925f227ac1dd917522ca4364034822d26fd004e00989590c2e006c35849598c2e006c1d989592c3a519a009c6170396) (q (ReplayFast.packedGroup 6 0x42747dc82370d4a43d24aac17d02fe15ec22e8c110ce6489a4a8d631012225da17ac96f003e23f4b1880e701da0204ade817d02fe060417a811712260d444a8816d02c6092c4aa82f7028e1f5441c839d04b24f744c44955822e15c42b483f30c0a175c0be817b0df6255412c895721463d9c7de820521a21a9488b4957897a137a4aac99f0e8a38ac0a3495186a2045cb18801901ce02040be817f0046060409b81351822255417b84bd0e5e3a2c4a895f112ad2546af8895092ab0e2c4aa895112cf096487c495586d20d444aa825912af268c2998cd892ab0da41a88e7f07291cce71f957c85eb58c407380ed2b7a0bd4489817d05f615c42b483f30c0a175c0bd83510e6626bc4ab896712aa260c08d825912a219cc22e495582f626bc0be82fb0ae215a43028955023a26ec29e817102f638dc3ce89890d4a096484e4967921e046c4b487071359255e0be82fb02fe243c4c1825912060e34125473382fa0bec0bf817b137e260c12c89af133e046c125838d12cd0bd6b1880e701da56f42eb817d02fe060437d89b118220bd4399872f06d20e244ab89c713fe259c4bf899e938f0d444cdc99b0731255e37d85d71392272c4ab91891a3126c637d85710af605ec39a88db138e26c44f68956938f05ec4e38967137e27b608d89ae938f0d444d649afa09e40f40ff8f46935b1d1446b883f27ba538c4aa499ba81e1d124bfc2592a8634624b7d5bd0bfe58c400f817d02fe05ec073897f21f225bc125838d2cda1bdc0b8498d82ca1bca4bfc0e7003e05f40bf875512fe38e4196824b12de43c24bfc01f0dee05c4a5b896f21f125d61ac96c692df25d44b7898d04be266a4bac9ad12ea09744bf49ad84b2096c4e34983a1ee413c16b90cc803f260c00f832d030205ec1869629058926a632d87a9045e08b47db4983803e0e041bf838507060da447e894b121223dc4878903051e05343b595eb0fba4f82350c6d91249007e00f86a113061bc62b4857b0ede1bc44d48eaa93070c4c00f95bd0c0600e2350c01f066a391c00f83350ede0c34818401f802205fc00c8181003e1a841af834b0012001430b9289016924662b4857b0de91a8635088fc914f1e5c345854c8d43229c48c80ed02f6260c3508f69130705ec10282032151229e7c489190ad205f40bf857b030205ec1a583a70626077c18688a702f637ac6cd8ea90402260a4d4c9a913fa26bc36c89f0935327b44d486d313592466004891924453e9e067824a9f1b42c487981ff1ee127b636a86db13d924667c4835b069a15dc2b4857b074656f47c686f10dee17fc3018651126624e47d389189f1b3e34ade4fa788fe47027c6c909128a02440b5816f123223dc4999163127e17fc49c847f2d753e260be817b0746076a7bac17f03020d74b29964d06953ab60be81811fd53a9e4a2862511f93a76a44892c9d1f0dac1b689889d1b1c3c9024e8b86de0dc44b44e6da8fa50fa731c28f283539661b88e579c8a354a37bc6f71ca3394449246f7924a15a42bd8e570dee008c008810b1212251436d90349caf357c269892502de05b4728892d1226385447b4e5182122422724ce491ca2405420190089ca30fe41fe900a9c933b1476183f51d8d3916473883f2d3138e60088023030205eca6447338ae205f42bd818105ea0bec1c58732930b20d42718fa69307260c4b986d5130938de29c947e9c6b1cbc99146158c5e38d43d184f50a0248fc19886149c6b0cb419c923f09f21852714c80924f5383e3958d669c0f063c0ed4e038ce61e92700c1a924e937d6039807b11d537c682b900102823bea6efc2510f5a092a6e7c38106b60e9a6e4c53b07ca1bca66cccd902b937063b4851d105536e604680f49b63196c6c84dada7be11c408b865b2555237e12c88de9b5304543d04da58a522b6a24ec6d90939367e39587250a053676341954d2645132629b84c909ee155a6c9c353284536161f296789af71c6c3708cfb1acd261e0f789869aef07bc9298269130f092c9108987043135b61dd84449acf14f43ce4d5f8a464e32698d53f02b934a61b187889a1714e429187a1022a1e8a67ec11d29f933ee33e86770a05074e20181d299d300bc02d8e8d26d103ee2df80fb1b25333e3c484f509fa1e8491187c0998b3fb498d4c9987f6120496893a098b300c4201805b268d2ffe1b28f9f28be48fc31b8502822b172491f860b02291c7638e8d0896d7182c2e58502962f135c2fe875c95b714542a549fb8a6627e61be91f311d239843cb80b70cb6358a4f9c35323ca48244a149eb891a14a425449e78a8210d433b847293cb1ce47cb873293c3168c3c640138026395a4efc0132c7d2776009928493b3004c72449d58026426a4e9c0132aad273600995d69387004cafa49b58026556a33fc0130cfd26ae00994ee9327004ca82496d80264f9244dc0131b3d21ce0098c9890ab004ca884853802653c2062c0130189213e0098e36908b004c56d48098026377a3e0c013162d1eb60098d7685c3004c1704633802618ca334c0130cd11c8600987208f17004ca5a473b802652ba318c0130c611c0600994ac8dff004ca1746cd802650522c0c01325dd15f600992ec8a1b004c3c5411580260452281c0130af9009e009802689f714f438d879c88bb09dc12742bb87f64f0415d445b860a49d222bc5190a56) (ReplayFast.packedGroup 6 0x38fe80181411df900860108f64856f0dd415b4e39869e3d5a4afc52b12bd38ae0a7920c911700ec4454e03866e564a700c2832d7d35961c38d649393096c4e449038506240a5fcc6a517f137de1c78e02923b0dfc48e4de5860a37921a3c339068d258619a89609ba718e46e94ca380ce328a152c355054937ae3b793489b530c84acd4d9b8ed642d24b6c53b12d90b4e3b582d2916f58b445b40139136004a6b2c26f2c35346e1aa95e8998b0d3cac44243869e52f2120c241048527361c589cc93ff1654af249f1802256024e4c359214126b61ba93ee90a70d94a7b484f8716214a1a3c347109d25a629e8d9f0f41251629e893f86be0e1449c429b85361b2249ccda9251d24ce29d9572923f0e1412949139b96152a484c3651391240e058939091ef26b40bf818104ae240c1ae96530c2e002447b89fd07422422487c25713523f5411590ee92130d7412b817f02f60864076963091ef23dc1ae82572ca6185c004890f1212211c49f816b12d1243e0bf81810ee20e141a5490986ba0c3c71c48f7928a095c0bf817b06ba0864b29861712120d5c058891f0a3e1dfc472887502de24cc0b5899111ed240e4d682571206594c1b282ef85de244a481c90f135a244c4f88939120527f63b795d893e3190c177490f921e26b40be817f02f6095c489835d13e23592487c9ad044a05fc0c08257296e0bbc3b783652ca6185c004834b071e243a4fcc38f069527c60718218814700d405192b09297164c62c490f82fa240c47b894b070e034c487945d049d24e612e893893db16f499349db8ae215a4ade9631012218124ebcf75003d241e1b78906934f09744d349cb851e0ab24e4c6432ca5270618282c6931305f48699053225e1ea416b898893770f9466249af8f0a48fc1b186f48def511c37b49a78a6647f46c4497f8cbe4aaa4aac2ef134d24b61c494d88e971d4c3a582ca920f37dc6db48fd86063802177c8fd12960dc417748fd920e24b44aa89af11fa243a177c2ef12fe24fa4aac2ef127e23dc1b7897e920f25141a989071eae23da483c16d128a0d4c4998519120e24b47ab969711ee227441f839d0732095c1b694b71205241e4a289330636252c1a9817d030223f448789af07161cbc47b82ff06de045c4dd48fd85de24fc1b5897e85df25144aa893911fa24cc177894b06e214641a9817f02f634144838457113a095c4d68617107e47bcb4c890885df0064011892511ee0e4466f82ef2806094c487892d0242416c3a9907e924b0e4c84c48fd91fa05b447b836f138224944a549c182da23dc1b7852106a615a40088533271a27e426b883527060e6c93180b1135923f637b835302fe05ec48f851f02da23dc4e0894b1392240c68d88992bce23f430b828323dd27260be8277138e20d48f988e91361271e1a994e293833d5c74e4925924a4c6474e86fb19f925564a289550dee27041ce883723ee271c75395e70a3a24924e3c35313820e7441b91f71b66247c41a88e923e605fc0bd8361016238e410c8221060a09a430b890f1206579c2718d892542252c17a88f6938326b41b083111c7125564a2835302f624cc4e0825704ba26b448194b711ee0dbc29696c7123e02c44aa821c938325144e0890912e624924e0c945126614641a9817f02f60e7441b91f71b66579c48f86171d4e02c41b08220937714b466c49b3a4765a5a4d6c257017525ce72b832128351a8629692a0817726b435085690af61cfc05d86ee8de31c243a142f5829e0bd215bc11b29fd02ee4b986f10ede1cfc35080bb003e246418182b70baa185c00492230046006409a8969071e23dc47e890f1206046c12c905293633984ab5946292d323dc4878cad12951bc600f86f112251d46795907f028240aa378c01f01761a840b686f1296e243c181893312d226c2378c14f0e7e0b4418a82b705ea24941b58933129614543838ce28d431a84378816d12651bc6378875106c606040bd962905991d463a880bb003e0c544b989690d4252dc4d8c9b1137626cc4dfc0d1117926ee28a892493675a5c49649b1913a20fc1cc836d120526be1c4817d030204c486046f18d42053c3a880bb003e26bc18a836707121bc491149af8d4252dc4d6897301760c0c747897e935b1d4449f49a38a4a56d24cfcffb225a0a9c85446a191ee1d44350893e932314b44c1c5190a951a864b986a106de0044011818102f60434166836312ff249490d89448d4339444b9896906de05f40bd94e31c3620e404087b303be175c3a386a1121125ce00f891292df08dc11790ce8ea3007c489875101760c4437b801f02e125a61a7835112e51d4647e80bb0ea20d4418886f7061605f40bd89690bfe077c07386b30cb624cc4b78399106a252c47489778a561e5a4b7c17d02fe0da4125968a92d325a4499475182fa0064011817b05de337c46d875101ce077a4b4c351296e5a2c1cc883511d2240c49c89171295256e3b581e90cbe42d24aac6171b1d25463a1940f07390bd63b88391244502eeb18801f05ea02ec04889c0817725544b782f512a258c4ade85710ad205f40bf809101da039c30289d7017609644c8845d1d5a092c33989b3071a276c656895a817705f40bd90cd1ec642747dc80930d4a02ec87a495592de0bd44a896312b7a15c42b4817d02f6024407680e70c0a25544c88259219a)))) (q (q (ReplayFast.packedGroup 6 0x37360908cc49b830c6486447b7907e1edca2583949b5b0a4c9fd4c97886e10842138045030106c613481b090f733b4497479b992e357c3cd44a78a46155c29a816f094e4e2c49789151c72242a430c3a9075a1a343498444894f24bc3b584a71281111e43084468f371e6c4a3892f124e14c40a683af075a370443d479b992e251c3b485350aae13dc28983e52cf2045c3cd837d0a6633d23cdcc97129a14d42ab83e511d613dc98d84f9299a19dc3cd80e7114a4d542cc842698ef31dc4a04cf5829a0ebc1d684f30fc6057262bccf5016e057c62b87e10df623cca7383e51af74e04a6644a78756129c6bd4d9f86a633661b78cd89af705341d783ad0a6220ac43dc87b18a935de38d931a9a2b0f944974d0b8a3e248267dc3a9075e1b4c28e92c9197d33d61f28dac99d31c241ba812519e9129e2538ee52d35325e268892f0a62315444087e32cfa325c674894d01462452674c53118aa22043f18278992f134464b892f0a62249c0a683af075a37044a34c9789a2325c298892e992f21ec62a892e99170e2c3e04c7787520ebc1d687690da645744424c55875e0eac08e84a889430d6c973449f893e13942504bff86c61ba49c94bf7828a3b3c3a14bef85ae33a25b5c5412795277e36591f72c45276e4ed918707f246824edc40507fe45b24ebc4d31a8927561498de684d709ac1d0929093a709f40c69428939b0eb41d7882a93870f6494944a789ca138c38284a68693354c1a488e509d626d643a8ada9357148c3ac87530f120cb4749499f80ee47a24c9c5230f190086b25802093172fbc5fb8c770db6322a4c4c045083a3fa24b6c265182125a61bf826d1a2a52040d4833f0df657241264919870a0d7c2928918914f20f443a883511d20dc42958519114e3aaa4aac0cf049d25163118faa927f14dc9d7493994a6042454641a3845601840d146df8dbe062206ac59d0c1a009a008c01101a906c600881b09233004449c4909802224fa47bc011128922960088968913700446bb4883802238a2439c01116d521560088cfa909f00446cf411580220452422c01117fd20260088d7a8f830044685478b8022262a39dc0111b99004e00880128e4300444ef46c580221b12380c01113a91bfe00889d28def00444e646cd8022270a33fc011136919a6008867e8c6700444d546318022264a310c01112d91606008889a8af700444394577802221522b8c011109d031600880c48ad30044422455d80222022286c0111bd5140e00887c087a7004431943a1802219a217ac0110e410bbe0088c96830300443c5417f80221cea0bec0110c6105ee008870082cf004437f416380221b3206ec0110b0102ee00888a48147004428640278022140a011c011004d007e0329352803317f49c140118022188400f88f702fa05ec6f689d707420372008c011003223dc31080bb0aee15c40bf857b030205c40a794b705de24241b289fd05ea0e240b181670d0a1cd44c4401191ee004431090f8802305fc31080bb0dee485c2ae817b04320d944aa80110046042c10e88f70ad205f444181df0122039c48c864507a63da488980a3087e440248cc17b0c4205f42ae8011004605fc05d86f7242e042c10c836512aa220c0ef80e7043a15dc2b4864f0872028e47b8621017607ec0bd91231ed242a47df85870145220e47b862102f61d5c4cf46f791ee18840be8011004605ec07681db0622042c7288ffa8abb18840be817b003e0c4c06e401998aa148c9c680190c4202ec62a817b02fe0d9410c816d00461bdc48489db2ca615c42b4817d01da077c30285230f1224641818135046a0fcc209888311ee188405d81fb02f63bd4854855d220131560b782ee93c71c6c6f049c586f647e200fc62102fe05ec9c2801e932b4a848fa91ea92f720fcaa0494b83d25462483c34f120d141619d85050f4518862bb8569051203cc07880eb050a09ec1378fd50c42400c329462184ae05f40bd845918aa3d844f189c512f626541a8836d073620d4400862121da3fac865462183d218843458239129608147708c592171252e7af8eb912963dda7b0c45902f63e247b08feb088210f47bb4feb9fa63cdc7c8918b00c2074a7eac56900220f5c0788feb276a14947ea4feb84f615a42bb82890ca2113c075826f050a00449c180230af6372424a876f085e40c47f585110a8605c2818c5770ae2053c282903b26f210343428da102e1400e85d92608147024c0514c559f0a42fc7e6917b2382024c2c9820518aa028a4aed49912ba46ec2028f229fd7149421785371ac21bdc237840d28b53f5614282ee9f7b0daca104f6182fa3d827dbc757200d3eae28f8d929ec343b48728f61040a11044bd4f89a17e3d7c22090ca9eeb14d42698d009ecb47ac08d8faa9ec719c49864f478236261277ec3611f2d3ab608b95369d5714646c94ea98d66182c35a40d98332277206ac0d901aa009c4e995e29d4f17fc13882f183c6010c0ee42ed85e20bb41a54e9d853251aa747c5730ca5052e1ff814a9d17356c10089709cff0ff496748d384d648823f4c5190daa234c420462d8b2e16543c2458d801e002c09d4187888216340c387e90c59391e1ac825f2c3e1dfa4c2c36f2a822614a104d7793a6341a0d8c38703de092c0d8876f06ca35dc37f81512b2135de1b2876f070e07bcb4a92771aed) (q (ReplayFast.packedGroup 6 0x2ae244fc3572d8d1ae656d8aa88c3f0a044de4589863a0d64448889311d247dca318d192d0e1dfc35c85b50b12187c44f4c799082296263bc5191cce264262ac7dd0fbe204441195f293ef0d943e049d38bfe274c3b249f598f24a824f7d45f0af527a600784948af71e84389857a893b042424e49d586e20974a9649cf81fe26e2453c25d114e33ca4e6d1e524762b6a4dcc079027526ce1878dce93331a34b3049958bfa47a24bdc25d073925ae65e884492c709644ca42d586fa1dac0a691f311d20b54414494d8dd25aba4a3c29306064aba4a0c3f11277005c24a4935914e5482497c183055d249e14095ba92430c044a7419b833636aa48dc72f076124562cc885492230d9464e83cf2c5a168c3c3490b8e460ec2484c6771149241631d96aa91ff2024ad1885491f31dbc9c58cd706c61ba427b84f50c7618bc6678503066e1b243ce866b02fd1c5638f8715004d23060fa86fe917f0dc46c4897b11e914362478e828a0b1dc43d18505065a1434288860d247d18563328614886b10d431b88c0910b188c12e8d9290f70f9421794ca818b1244062482f8a7e06040b4482d9c8a579a3cbd4a51b291e561f287970f2a196c37d8d7a905718947234711917e1c4224fc0f10d6510261a786d9093e0e621d6c72f075a4f5a1d7c66b1c1d0eb623084ce87570e4439793f0875302dc6e4432591320964adc431f8cd613ea18ec409126a21ec2048935063e14ac3b583af075a0c74192816b12290c762048935063e14ac18e4325875223e218fc325125e102449a83af07560eb44a6853d105a23e40a6852d063e24541c2882b0f42424c72784b91cf520ae20489350a2614644848946863f102449a894d105a23e4296831f127620ac4a3933b065a4bacb22831c905714b4415431f929a102449a88850a9e227441f882d11f2102449a89a111fe0dbc2969437120a09741cd831f10f620ba442c94d105a23e4192892f081224d423e847f1242246c6e480b7294621ee28a8926905b0c94497853d081224d44168cd5127611f423f89211236034468a86f2905b20b466a893a905b05ac48a8325125e102449a80d1117a153c488889d06d620fcaa0882d073920ae0a683ad075e1da428c882b1126260a417c3af075a0ea60a69092864b0ea4493431d875e0eb42a5832511220c7c18e882e864f14644d98840864b0ebc1d68913064a0c9c849482d84ba20b242dc5411231129e2a0890889371d643c443a98752102449a43a9894e14bc251840907520eac28a885b10f6387470884d9082a126c655487b894e216c28a852f094610241d5887b09b238ec437849b196d21ee253885b0a2a14bc1d5887b0937152c1d483af07562244449887910e212a40a0849a90f721ec71d841b195d21ee2068411196d21be03896710999218e18289d490b71454297876b075e0eb484944a7894e10241d783ab126a253447c85291b4a224443c84a90f37045c344c0d111b511160848444894f10241d783ad029a14c408e8c55110221f43f1815d064e221428a8934881310240b78914893f218c24f44458db2127a204c4090f36246a204cde708122484344893b088a1e6c49384a719f6251a344c4450e7e102434385d910b61a24490485b881224841b7885b2a825a644e388ff1216251c430c0b10c9a339242dc445106a20dc4fd91f7129a36844a3835323ca249a344c68907520eac49f91a122da17044464689885e15543cd83a90d123e748c385950b8a1812344c5550f3600e49ad8e8928b511164a08409124214846f389d708890e8635886e10741129e21785210c8234dcb1e878500964cba24cc7d910b51026204893b09321a242538da12912218449344a789321a243cd85390ce24c6467785572c3a173ca42449982da249c4a684a70a360ebc1d4876b075a23e40a68533105e21bc24c86cb093620ac3ee83710d1233d408d887b02122444485872310670c143b044a7928233ec4a6868911f2129c4a3468993321a244b189f7106605b44b54963933224bc4b1883319aa23e24b1c409133227d40b6883312c52666204893b09a61a24493851b129a14d41d483af254651fc488890512820dac4f989470a46505c47f835104b20e5441b887109321b2c33893130f1121864a38cfb128121761e883cf001659c242bc3cf2c5a168c3c246899bce11142698533029a0dc43b58409075e0eb449d89270a3631dc4178947106a505c1cc835111fd1116419892e88131a2442e851b088a379c3cd83a90756273c23d883313d2134c4f78cad0bb226e4204885723e623a4730957d28c63464a3280b7022e196c37d82551331111621c84451bcd2176344876b075a0ebc6f38533029a20bc42e89cd11da518c43093c8906714c462a928b2cf91a264a6868904ba097c416c905286e23fa344cde70f36246c23d8439088a0dbc3448945128d1a2629c879b12360ea41d585230d1210242ec89412716514c269890b1222241c497468986de215c42d91f3107e33b449792a323d62442222c833088a248219dc33b06661f02222c4450a66251c6d0894c888b11146d08946888b05343cd83a9075e0eac1d6891b124e253423d851b0ed620b441788f310ae2174a3184450d121022685c38f0f8120ce68583530f360ea41d6891b124236cc311847b10651e6e3cd8de782da23e243fc87f1079) (ReplayFast.packedGroup 6 0xf2e51d8c3b0796034445e92cd14f629945448a2314a2145c1b9876b0a5607a41aa828f0a9a22447348828a59b034445e83cb14f6145c96692c1256130ee1e580d1117a4c7c0098c3aa63f4c7c53d4c3b98764b3298fc51725614c5e32182830d610f2e51d8cd5001a0f2c06888db117a045c53d854f25c7224444b881f0f6a29941b98a831446294495b92e324090f2e2a783cb14f54c462cf865287970e4406888bd0a7e236c702800d19aa39dc2a38891112e225440f87b50faa1ecc54283cb01e22a0c511825b256e3eec11b90ce8797034446d8117117a29940a28105028e02046e18373025e0e441b18e770ede053c988850b051a0cfc14b82dd28861bec4ec8de10326215402990bf0796167c2708f7d23560814511531181a2361e46d81171b0e051a006c3911cee4b5c06888db117a17dc0cc83150019066696b839101a217dc0cc827b2621003613d808d00194c4610e864921814c3612c862b1d554c1e4a18a70a5f3292c4a18a38a5eb0d4412c9668a59f0db4b4c8a63272e063405680a919e24b3a977d66704ba2a82976ca47143a4ba612f9666a5cf28e480c8a36a5b75a0c54352d7872202b405492cf81c620ba966ca8312022a22958d2b115114b261b186ed0f0d4b0e66f80b711b612f48d852b78c4e4ada46fc35111bd0c961a9832499d720fc67552c199ae53749c5863b0b024ee2868d3190e4a434295bc25b0d3d4ac65328a850adf14ac2b74b8196fe188c5c052afa9ba1bac01352a98cee4e2439052998a764dba945d24724b219b42384873a60221ca942d62b219a4c5a941d2230d69131692384c52cf149ee32d92b2a4ef01141eb526da8e2133a934c1171235496e32f8dc4898b491c262525189c246c2896c3e5207644b2818c0271c8a40c2896c3e50a764acc8f78fed22592fbe2de8beea46b17ec91a524d8cca229291cc69723811ea648787a88e6b1914ace44cb8e6a132a91bc60b0b821a943425235884a48c646681dea44f408c83c81411e4522961c288a49e7f07cc79f4909870a2422912d4a70f0d2476397891c9a4b1dc469244558df6196c22a45f79f5e04a441784370bed488e2ca958ca42b0a5c72252118a7a4f5a906c48f11691cd624787349c0f4834524400d801a381c990520d9496210451b429b891e0a6a703ce07105d47e620984152cb9381e4648e06875b14ec8f7847108de3fb426783ad0e6244b28f7c3e511d547962118427009617ec1eb4e9d82563a7214dc729053506460c881dea3bb182c31051d18ee618e44b051b58842109c02294069f133e2482d518986ae2972035c07500d6078a7d8c5611f6145fe97a917523661a448de51758d1a1a5c8da4d958c1a36528b8c18d1846485a8b1c53b09aa17f41f286b30d6a57dc33683d2a2bb26a46c8512f8672485a896d4b90d0943ce2e0856d0c4143be10f85a104312ebe28c8517175d434630a884f004e19ac6b350cd86ae2a1a4e9c31113a523fe129833709f61c6c47f4e0f8cfa383a47fd45f11fe25aa865c6d3150943069528cdf0e4a215285dd63315122a0c4808a3aa16b1ba4aa98de8a16310840228426a15b16041f593aea1571bac2f88766a1474c849534dbb86c236ea45bc3cf0b4622da850c67d10aa18e46ff509b9cee2aca849c53d28a51ab628a8a7c8027190ca2f8e310dc2004c2c085e504fa1ab2842c35315a1415e8f988e91cc24b34a314dd388c24faa1e6c345255102ce31c80b308d611646e983cd004d40fe0a89544a07b109c211859907ad40c60f9821e93f31dc40f789f8922b0f94a669355122a109a3dcc52d0f71400e7f684ce853b0a74a3543ad8a7a0eb26d6c1330256008a325c3051b5918e63258639004d09960f7826504311d36166874d05890ace03382b293b70decb4845f7825e06042be809c8bd717ac2fb8026869304241a442b193b60ac2110c1f30441269624786c891a711c499987968e23190c46946d1a9ba16a438f866d134916a61e980130be216a230ec5b52bce588c4a1861d0da21c4272ec6731cb9235638388d5216d3fee37d95c9049d3a3e2b28e8e9fd719b43594fd58df627d27d5d29b11213e7e26d91529f1305048034f658db21d1a7b0d1f3069e42127afc60d08e5273e4e7824a84d7190c718945f0dc209aa767c109081118c621792a90c6139eea2f85029ccf06bc0094e51869e2962334d45f108a3e7c33487192d39393e08481449c8f0404a9a4d8d8db204246c64e458c9218dc0134dc38d9618cc96b87429b4f0c2c3748da69a47145c4804c858db20424156479f9a4619cc1c785ff1b861e7c38983d2990331246238c0496f332146408c2496bb2d745bc457b8a2e4a620cdc5410af617e432586eb033538ee2b293be9c531c7455e47118e22198a70ecab70bc228aa708c5190a9a48ec44c4b5d96ee1c1c5ae4ded9572590c55e4deb86b227326f3c36f1ec936ae2ff875e966f1474af349e986e20dbc59b493b92764f32367c9e927050c7618e86ce9af70c749af455f863a157a443c31d110d35460f886fe9a2b3564a13926299f7135ca8d492786ba249a67ac03908d133be9508a6c996f1b8c3758580995f148426b8d8a89d346acb16916e854b0d4c1b68395106e1da4a10862503d2354427482a49957365c7118303119104ee81c884d027526ce13389b293cb387c4f24c7998f2))) (q (ReplayFast.packedGroup 6 0x11e44b38b1b174a16a46328353002623ec633401388f211f428b8c5d0a5a0d4c6fd8c151cae52840098be48b532e9429685a918ce528cb5488fb282602dc60a834f0cb62fdc5f245a991fe424c5b68963182908de0398667001a276c8588cd5046e46d41b88cd5236a11e429585a916de145c48945a981a222f429585a917a220f443a8adb15192f46b4c8be912862f4211bccd50a2e11e427c91b506e2034445e8939021e504c51e8f950cb608dca4a928b1fe546d623c8a98a16301cc0068c9788fa11e454940738cce00344ed8c9700e64b5c26a83e501224e52074c4d507ca17f421090b107ae167c8da93950f0a1ad407491eea5af2bc426a851708fa44b405b94c309aa2cfc295879511e621d456d8b2a992f135464b92d70e3603444dd52d781a244b6959912d0b9226ea5c4c2892a8d2bc61b6837106de2bc2333c6671f49259e1b6836f15d9199e006847913b64b5c333843501a2259c45e8b8908f2483c28b89130a562a624b3c517259e2b3c06888bd2d16145c9678ad124362aca333d2d7001a11e43338966a00b0d44489496799aa034445e8a950a2e2a64a558a668ccf4b5c00689db19aa145c9678acf01a24acc336866723de22f428b92cf19aa5a2c52690050c861a9c84d8a35062a259a802cab30e420c540878a631d9e042421e9004a5af145c006847d08f2276c54980d1117a4aa4959865b25ae4b9e8608cdf07ca14ec068846f11b610dc25e81810bf642c296bd41315954aa61b58a708333034446d853b07ca11bc21b8181011e4acc33e89e723de0664954872126221092967c37101a24acc966c65b28254b0e28c9276a57b185495e52c186de244a95ec363213605ec27b87870c7605fc4278e82a4f70d4c552527786a6244a5d8c36d06e22ec28b8c34f12251b4605b81170da135de29692bc8cdf3a9444840738a760f9426a95f70e3635dc337938113761244a6680730cee17ac858915d8192008a64bc4d507ca17f49ca8c97084203a493b859f0d693a961be8ea4a17711f454148d386f6151c46950038a76400a469d41329865284b05865b016e045c4694de5a986528405b81171bc9276e4ed8fa489f3537466b938b0c7605fc27c85812a253a961f2853b23e623a40af815d016e045c9598fed0cb651bc2674e69a986504c05b927a93b729ec734800d08f2276c0688a79192f14fc1f284d50bfa11bc64b956c93b7003475284790a2e034445e965101a222f475285172566196c54489db2825426e1b1817b0f1140ee08b8fc1816e0eb2752cfa519aa39a60068a8308fa29ea6f2c53b07ca4acc7f68115099d202637388089b97188caf346ed8dca1bb43104da387761112691d1f7050628642ff96392bcd337651a8da714ed2fdea6e83630dd20c1414982c7032a18825d7c99d0d9604145fb48d38df6234a1dec3550db2042422287430e8e0abc0a4803d077a0eec2d792fe875b0f9481d83ac8af702dc238924712de348a1e5c36d2619004e08b8de4801b3e941e580d1117a004c0068baf0af64be466e8a4c8af703445258435117a28fc1a992f91d4a291a009c3cb0af6004c6d180d1117a0d4c28c8e69146a0c945534da3802615ec1e580d1117a0034636962b1cd22b4221ac39101a210d22bdc3cb06da15ec1a996a28af7004c0068c6d079603442bd82831f9a444c117966115a115ee009800d18da0f2c06888bd15920974480857b186516a606894dd1b4611c495983eb0b51368ea6e82830cda16041e98d918be21ad2691cfcb221e11c4115924721c530fe16686171b450f2e1e58a3a886b19c4aa68b6a879700341e58435150e2a242958a231c2229ea34ecfcd21ca08ac8894435886a0a0c1e580d1117a003461f8a8906f6364432d8471248e45722d4c8b70b5110d61e5800d21750f2e1e5800d2912278c32d8a7b086a153c44b87b515064adc511443581a2278c45e88c907224b5c2fb865b29122a1c2a78a830c46224c44b91f70f6a36cc34f869d219a095c2eb8a51011a388a1e5c00d01a222f40098c3f2561004e068839111b63a5425e92c31f9d003621a800d0796348c06888bd2d1629342958a3f0a2e004c50e854d06a2372a009c0d1117a28e40098a471a3e227441f92e723d61ba412b8311031a35ac8b882cb021b0a54056810c9a4710d400680d1117a29345248a3f2c8228e221ac00d0796034445e84351a463f049609645021e408c84d8e6906a20d3c50f509ba13604245314fc19f8214ac9668517144e22fc55052cd92024bd45174fc1a59a28d2691c3cb001a10d406888bd0026348cb22852b0026034445e836d120259842a68a71113a20fcb4c91eb14ba08bc1888fc09a4729dc565825d0af75a7c8f5443581a222f41e5836d001a10d46918acf14622a8c295835104b215ea691d66704b228d45138a210a2e15ba21ac0d1117a14fc00683cb1a46190c9678acf1546145c7349661069e196c52f93b908e2030c21a83eb0e414b3e45e8d2306da5a8c2a7834f11222274474883f25de42dc96752ef917a293c672818d19e202b4054882e9a474bbc5678ac71a462a8a977d66725de097428b8acb295629c2734d6612cd2196c116822f08e2491c7da400d801a33541e592ed01a222f42a7889d107e0664973400d879633540068e68a63f0db41cc4e699cd24b36b4f88de9cd328bc61dc25d2ccd) (q (ReplayFast.packedGroup 6 0xc344ff48eb8cde145c5b7852d0a9a224c145884723ee2b3c568884114c519be29685170cde1532119c8eb001a08cc57348eb801a23ac119891f149a08cc57285170a5a15344f7889095cb145c296854d112223a468c86fb23e655f408b800d002623ac1198ae507622c6e2968a471496227c51b4ae595ca2b9e0b58a0295cb247c28b852d0a9a224444991f323ee2b945e6889925422d2c4938b9495cb145c145852d0a9a22444b789efa3e64f8451c496f86fe0c24add832f253515ee32d85788467003447582330af6247c4f7457b801a08cc2bd8b4e846715ec119800d11d6247c28b8ba30a2e24040aa8b1a8af708cc00688eb0a2e15ec48f896f13df05ac50d496f85162b922bdc51706f21ee405b800d051623ac119891f12de15ec34e90a51532491c2ff831315cd25be1bc89ee84670034475891f00261c8c0b58be512de00344758285001a0dfc39183090a2e58ec08b82f9051a4e1c1d883790f7202dc296814d002605ac5f2891f04662b4417c8299067e0cbc2a7889323ee22645f48b7f113e2d5a5f4d00300fa059ca218219031e008a119c54f11221dac4809413046620a48c48ac897cb0c241bf854f112647dc28b828b124e0e9c19782f9022e58ec5e944f9a3ee13e25ebc63f1bfd2f4e50c889914012f46145863f176317d435a4b6f8a2e2dbc5c5830d22992e2ea84854f112647dc5c54ba982d628625d3c51713b52e96b548b9297475aa453b4b8bad522b3c619884117ad2dbe28b83790f720a2ca09865b0af52c8607381e2874b0e948a649218a9e224c8fb889106fe25bc27c89211499161e7c48f02824706dc0e181c1217e46ec791858707fe048a573c1e524ce0ac24b7cae71435243e487896f1f7608b47da496d86ae28123cbc54f112e1ed450a92b7140118768fb889904b62b2227cc5171c0d004e006896d0f2e004c30e851709f211e41af816b051656ec5b78b212d5230625b7c28b02d60d7c9de8ce328261bec32d86b30d6217940bf94dd0dc2043c49c89a520560cdc3ad83a689f325b400687970c3a13e45c58b6e971b1b840134b8b86be0a2cadd851715cb0dec4f7d4130cb62b948899495045a496487244f9949a0d7c14595bb02d6153c44891f309f2043c81189ef021228da4b6c00d0f2e004c30e896d08f228f454c828b06be145c2a3837b2826196c35984e105164474117822d0dae17a47e790e9019a4962572c65b0bd21aca3cbc013192e00343cb861d15ca2dbe0b5851714365aa453b82852c052b96572816b050a145c480835f2b762c6e28b8ae72d5229c2572c16b050a0d7cadd851715ce276eb548a388f2f004c28b800d02d62b943cb847908fa2e944698b1a8f2f004c2a384e10a2e2b94295854b112223a48f9800d02d614ec4ed8ae70cb65ac45b78e611a561bec25f80b70f2d2b9630e801312da11e423e8c6692db004c475c54724a1004e00685170c3a2b9400983e511d614ac2a5889116da25b414594130cb6551a5c1c37b1b62551a5b6c8e923e614eca4f957d16da34625b7c52b0a9a22448f9853b293e5ac4abe8b6d8a0e3ab2572c00d15ca2db4295816b0a2e15344488ea515cd2db623e852b02d6145c2a588911d4a28525a7c16b15cf145c50a890114052b96006861d02d623ae1af8517149a286c1f283791bca530c05b88ea93df2ba49f08b8c93b7504ca31896d86f6280a487d10f21c608ac7e5461d8a2e00342a3891f25461874270950902d646c423c847d182a5aa458d461d801a16a647b91ef07ca0afc075853d251e4a8c7e880e72469066600688f70a7a4a8c94783e507e647bc8cc8fd101ce038c8728f23258e3e12039ce451f425aaa009c16b001b004c4ed8073001a03a6552831b154d00360068547086a05c2006cfa5002600341e5800d0026276c03980d1117a16a40748c6d2566196c0cc40e9a5ce0f2a039c0130a8e28fc0b8801313b618740399489176213e40748aa72c8a504c68280d10cb62274238966b121e22f441f91eb2d322f4a46ac37711a9004e21c801290e74cfc439473584fa1cd2484c69922e90afe484945685670afc159494d861e25324b1c54113dd252e12d894a91ff161c0c444a186fe1282368c3770da123f61a790cc8e230d94388486f882221ba47dc1ef12d922de1c388fc84cf099c6e7488b8b1e222a368c1211d19142620385088ccf197cb47413198b611fc63740739f4a004c55189db002601cc30e8cd51762151c2709645147e2a9ca09960b2956196c37d8a6901a204c43cb461d801a004c03983ca8b530db41b58b8a87972a2c23f8aa080e701cc7d2423786da0dbc57340738026276c0398cd52c8a4b3c55340738026276c06892b30cb601cc5d896450333504c553407381a2236c08b88bd0026276c51f8aa114d22a6c12e91eb10721f540a2810903322952009c00d13b6199c0398237002623fc1e5852b08f25224578873f0a2e11f425185a915ca2e9c5d18d7715b647dca0985b3113a20fc30e45a988f2145c682889d107e237c2d48ad916de23ea2d4cd051126504c32d920f11f6348a1e5d48915e2145c23c8c6917520f2c5b89489164216a4a5194a1116e1b4247fc9db046e199c006807300265224578851708f213e42d48d05113a20fcb4c8b832826341432d889d107e5a6446f9317169d16a65908beb0a5a45c2009c51708fa) (ReplayFast.packedGroup 6 0x2d2c5ab8891112e47cc4748859254239844d880b7048a51ec5398a7108fa2db495983d914d657345334b7f93e2008a5b7c0d303612d5e2968b4f8a2e152a4bac00d15ce048c139851712ea286c50b8a1929560d7c36b8a0692eb0034573812304e6145c4ba8ad106be1b5c5d149758a5a145c2a5800d120a14b4343827307022244449889523e6572c40b88710faa1ecc950957d066204644ba8a212b0e0c345398a4f077a29aa4bad47b001925be06986752565227e0d880e30e21048e4b78123001a247c139889f14362854295847d2d8e5af44b689b31401227e48f852d113e2d3c8f992a116ae0c248b08acb12ea28d25abca7112ea28825a7c89111ba347c44c8a2e913f14b448f838103de26cc5a58acb113e298a5a5c52d0a2e2d16ae58b259122152a58dc309253525be091800d19ee09cc482896f15cb28144d4c349141d25be48f85170a5a152c448889323e647dc9508899144225bc51a492184e60e04add83312915048e00689a9124250dc5728a15140211f40914ae58a2e2644b54889323ee22649518a20924326a400682730a2e2c6c4908891112647dc592889915ca2802592d1f728da27fc50d8a052956211c50349218a2e152c2a7852b12412c6e58d8acf0a562b1c4ba8a309637145c5678ac7142e11f467349a9801a26a4573c53d28fd091e06982469353003413989a9120a034c33a92b315ca286c5008a0b0a5611e47084ae58a2e2644b548891112647dc44c946d146a288450f830122c127fe0f783812b962e8c53182678602099a4d4c00d120a2b3c5728a30920b0e040f7948a8be722448f985f291d7189c8df48d38c56324a395c53d070a1e843958725251e0a2c926817f120a22962cb86b48f2b1604358401389aa004a38fc08d03bd19be29e866f251d16a614693e88af729547258a68875b1ba4a6e8cd7061e05fc2ff871f0ebd06661bd876b245904c62898c6d11ee2a9a091cd270bc1004e3918122801b004c51f80130f2a04c4289800d154e129c63641318262004c006816b141904c60068131123e1e540098aa682630034009857b0f2a2294b5496112c7602dc08b88d3033211fc0988c21183e16a46074131875a4a8c09841998f2a004c2a388eb1842307c0cc925091d7004c3ca92a3154d234e296854b112658ec00988d314d247dca3681170f2a004c0068aa70e5e0ec452a48d380262a8a452cc6f2d524a8c60e47958f2a14540098a9a8f2b0dec006816b0af6004c4528795164922962bd80131542245c479887516351e5632f94128af7004c51f800d2a12004c55396450f2a15ec0064795801a004cb22816b11a628322bdc37b051615eca0944f986f614acb0894130a9602dc32d8891135211c44b7924682470c240dc401389f2048c23e8013001a22943ca8bc9113205ac4728aed10ea26423cac8a5024600343ca89fe914b00344758ae711d6229400648eb801a13e400987952a1223ac0b585171132239443a8a1b163714b42a54795801a13e40918479002605ac28b879515cb0d64315845689f3048c23e84f9148e13e40068ae515cf542452648a5914a048a572c00d024613e4452cae708f2145c1be8e69147913e627c8123001a22944ffc16b08fa248450a847d0a2e5aa49518a70924311f456548a589f2048c006816b06f611f423c8517142a39a454944f98246004c00684f9114a0a2c48f8a35123e11e48b18a98914b00340b5837b001a004c09184f9001a048c295828b08f2145c2a594131122196c8f980ef144a282c49393e114cd13e623c851709f22294475d50915a122960b5879594320dec7348a9689f313e40b5861d2a12286ca84828b0a2e14b42a5889323ee51b45d1884714c51876a848ace89f311e40b585170a56152c44991f7112223a414584f9216e51b430e8a07108e281230ec52b0a9622448f9837b2826196cb0586fb2c76398408b80b72566299c1d88a5289f32a547528a16846728c42b78a20824708cc0918ae7001908ce00684f9123e048c119816b09aa145c30e854d0a56286a30ec89111d2286c295837b0f2913e609184f9002600340b5854f112647dc50c8a150c46285cb128a0e874b28644b68db31429048e1d2800d123e048c28b852d0a9a22448f984f900261874184837f0a2e14b42a6889116361ee6149929b14990e9609185170a5a153444991f7002600341d2827f0f722e9444c96a916891ee6951800d002613e4091815512410e9609185170a5a153444891f3074a187629685f3a54228e21d2c12309f2004c00688471635048e28b852d0a9a22448f9823306f21ee40ae80b7022e048c26a956c824700341d2800d002608cc27c88eb0be614f429685170a9a22448f9837902ba045c3dc80b711260f944f392b31fda19f48cc84cf114a444c34e85fb0c3a4bcc09196632a5d23ae29685170a9a22448f9837902ba045c7e087b88be714b428b854d112247cc1bc815d022e1ee405b83ad0a760f949598fed24d913e61198013001a17cc27c8ae68be7003400982330be613e42a7889323ee0a2caa3816b14362f4c337cbd1249917ce00682330516145c5c144f98cde17cc27c8a4d25462e9a27cc5f3174e145c296854d112223a468c86fb23e655f408b85f311260ec427c45f38be619be26a91b08be7145c145866f11d614f4947924d254617cc5c586b513df)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x205c43887d50f6629641de8aa884eb145c006827508ba05aca548a8914fe28ec1bd960b0a96504c38788910cb6299443c83890a8603440b48471022e0f644f58a7c88bb145cb3f89b709f211741e5854b112223a45bf8b298a9a344450349b7951229fc2a68a0888bb59fc28b84f90a96224444988e923ee117428b8d110a9a28645038899124e28022a6c37d1d2113e6145851714222af427c8a4287970a2cb0142758a2e003413a89b70a9a05ac54483cb14fd15364db8b5b0a9a59fc2a5889111d22ca4a9294c514052ca653f8b0385160d7c36b49b7936e2d1213ac517001a09d45ad89b716062ca25add67f168a152c44888e916b62dfe5d18a1a96b752ac51c94c514d92d165248ab904d6285a581c52b2956152c44888e9160653140b58b86960705ac60243cb879628ea13ac517001a09d45818b2982d62a22581c52b136e152c44888e902d629fca628a3a936f05ac54242758a2e003413a854d957a1176526826b143509d613a8a111406285c1e5c7052c1509d61be8e91157629fc52189912c1658ec44986fb022e47dc1d88c7884d70de4748423388fe153a098c519284103ee1b8836f165103a61b78dfa801b03a407d8275001a39dc553400d81f600341198275019e22f4098838d2a3e045c094812f04d6263c2a6883d10ea14ac22e426b94d207bc13481670496068490b824314a904c607d813114f508ce074800d01f604c4b228e5d046609ac13a80cf117a29ec4c78aa7252a29a2119c00d01d2397407d8131154e59142958a7b06e249ec48940e9801a03ec098827501d208cc4ba83ca931f0d44513454da7ba04ac5ad43cb81f62a9a119c0cf117a08cc1e540e9801a03ec0749249154d04ae1cc812b073903a66368275001a033c45e80fb02621e3c0748c3d2956300a1e5ca7b154629a45138351216e3e0cadb42759f4a04c60b580fb026209d448f8aa684eb03ec506800d01f609d413981312c8a1534670865b0a920f2a2a6c98f2c8a14ac2a6889123e64a84534498f8a560c248b0889108bb2b6c54d4131801a117407d813124922ca2098c45d01f604c4b54800d14d238d45534589932248ec2f0445d801a03ec506947b154632b45344275801a235407d8275001a2b9c5534275801a09d422e8675278e55a435983310386263a22ec9b7001a09d434380fb08ba16224dbc247001916266368225160626dc636852b1546289c65685890a952c0e59394ab160526de0f78c6d0a560e045a2457b8af62a6a2c4cc1f136e1622119c38d019e547c097812903de09a411944c3898612ec3ae4b6d8c4e313a095c25f255103ee09580fb001a25d60678d9c88ef14fc06f83eb08ed25a61aa828f0212569a23cc19303c907de1838968825703ec00680cf117a04ac0fb8b8b08f211f45658517145e0d4494a8a7088f3003407d812b03ee2e2c06788bd16da0e34067951f022e22f428b852b06e259842a6865b1122227440f883f08f229c4aa08a2088f325d48f581a104ae255215ad51f025204bc119c167172907de09580fb02d642ec07d816b1512003407d812b046607dc0b580cf117a145c295854d1122225440f87d514ca0ad41bb865b08f22a1c137838d019e547c08b816b12aa22cc0d0833f05b20514147810514a20c446f444799c22288a0fbc38d019e547c097812902d609a492981670cb607dc23c847d01ea024461a41f7917a145c0fb8a88846704ac07d800d019e05ac45e8b7f174a08cc23e8acb0a2e28bc1a88930974b003407d8b8b871a033c1348b8a972b0d9410c818f0bed2e2ea8f8129025e059c07a808d0bed2dfe28b92b108fa302462694ab18a12db651a835116fd25d61b882d9063256da095c00d0256235613b89748e23024407a41f7856a2992095c0fb001a0e34067951f025e04a445e851703ee1c445b6823308f204ac46a8f5d153123561a88517126104ae1c680cf2a3e045c45e8b8b02560c6451088d5146108ce28b823306a22dfc1a885170a565a9a119c23314692db600680fb019e05ac45e851716da4ac2388c1670e2107de07d800d27fa09dc9e3867503ee1acc35885f50cad2e2e498812a97070dc44894b7fad462dc61b58a7696db11e433a85492ca12d2e186898e96370dc4aa0415b8352520417b811702b6380a4bac6750af125be0d489219eb6304242cc7231a2d0ef608483bd0232051207dc0fb1f491cc61a88a1e8aeb0d4c50c456f88fa153a2a4c0d32565048e2968e4a81f703ec091800d0a9209cc2ba891f0a2e15bc1c08b4b067e04442968ac91a3e22448f98b1b254229d22a4c0fb0246003413985490aeb0e040888a188adf2b44b018ba28a9303ec006812304e60e04088851712422d5a22ec35f2b0e1156069867508ba070c359412b92de2dc207dc00d12ea03ec50a8a17020e492450d410788fa09cc28b852b0ade1524503889111d2034c0d483071822093c22a93ba81f725d4091800d04e60e0428b852d10b203ec5ab85752d522e8c2a5853d076e22543d08a6b0f661bec3a186d9061a293a07dc52d16da4a8c5658acf1a3e22543ea87b303520c1c6b2833f03ea07dc9dd80fb260a1cc4531813302562dfa07dc4a3067e4eec98286fb022e130c25e8745028a051c8a090d70bb2041c07d4b6da5462b422bac517158e29cc23e857496af5aa453a48598a5a25d400682730702) (q (ReplayFast.packedGroup 6 0x2f6c9028373147510ee43180730a2e0034083843b2a1205ac09c8953142a11f4503812120f10e9628b85290a96224c8fb83a492a709ac4ed443baa1211740b58a1080e7041c3b8854700e60a4c21d82671c5605c221dc95300e6003453f829306c2041c1c5843b166a053c4e0d22f05260e2c1818b28887727fc28b85290a96224c8fb829306c20634541847d150e29f4311843b0ef22a1436589c0966b145c3984b299ad605ec39681af24e927fe1c5933a93d7145c2948e9104d60c5c4d8ca4b2d8e291a4a9c073020e09fc690407380e6218ea1b810680e7041c006807312a6218a4b6c4db2055254e039854528a6254a4b0ca5115065704543495380e605ac52885170a52152c4498871150a29f4480c6d92921218e0b58a7e80e7145c039856f0e6328241358a3a8adf09fc1ae86d680e701cc5a7852d162254242b78b308d730d7413f95ba80e7224c44a91f70f6629fc1ae827f2b760e2c55c86b90a8215c43d085650ac21bec03946b99576145c63c42c585260c0c0c682c52a7635aa083c6b9020e145c006873110c62af453b8a350a520dac8024863801a041c35c85170e622af4294854b113a20fc51a88df149a22448f9967d14360e7412b825f035255a456547318a2e218c3988abd0a52152c448889d23e6207c41f967d1202286c5268a7703de0e34067826906d6048412593dd03425152480c5290a96227441f8891103e0db4447831914ee04848f582d9219209740d08acf213e2b2a447c54b113a20fc98f4731957a14a45b8873090c7145c4318293157a14a42a5889123e659f444789010ede286c7158a4c9203145c294854b112247ccb3e888f112647dc1498a1b149a2b441348e2b06a61dfc30b8960913f0d840f789531c55223e2a588950f661f54149836105a207ec447876f143633741c48dbf031a0c0c6b58baf159d223e1b692c315a1218e55e88630a2e14a42a58a4d112247ccb3e95c71435218e28b836d157a14a4398c54b113a20fcb4c8a628d73041c35c88630e62003428b8d05113a20fc2d9870f111e5864510488f8a2e341444e883f2c32145c2d986fb0a8e223c28b8d05113a20fcb1595b6911f223c18286e90ec21d7c30184d8911f145c2d9870514611ae64318107001a223c41e88750a561ae2447d6191455218e3988107001a218c447889f0a2e16cc3878d05112223a41b894130cb6240451c81ef04d222cc59449018a2e16cc382870f1a0a240444888e9122e29c2480d3c314e5227e28b889f1201241661296a9166124062958517156e11f468f96611202224432d8a4323e609a44ac8cef1421227e9e18ded0b65223e4318731020e00344478517113e341444888e90b661c1448289171b4e1dbc2a384db1cf2213452449058a2e16cc3828da7158d223e3218517111d227e28b889f0a2e0dc468294131122196c47489052456290a482c917156d227e321888f8b661bec0c68303272e36ec67880ad254e4f52431c107001a218c44789b10a2e24141b8852b0a2e227c6148c832d5247ac23e890128262cd412b8bc10cb6256244fc3532d8e4c1a447c10710c6003444f888e91b335446cc489f8a2e341444e883f113e236428b8d05113a20fc1b894130cb615344b689b79a0a224447489171591223e28b888f0a2e320c23e8901178223060f78d6490c71cc4083800d1182218c4d8c5170b661c3c1b8852b24ee29d2431c517118216cc382886292db0dc41cc83531496256450c48638526145c4478acd060a486484f88631ad5230628b88c1120b20f443a8d0491ab21d435c48c186e20e641a98aba90c71b8c7334731820e003446088d510c61cc428b85b30e0a1c3c1b894130cb6341444e883f120a1bec5278a5d08fa240468b8a36920b0dc428b8bfd17aa11f44809541170a48ac5a947318a2e16cc38283712826297c48285171a0a227441f83710e620e62482c65b0c860a0c94848d58a560dc428b91709183041c28b8d05113a20fcae28a61113f145c447c3712899218e28b8e511261183e6df83050c1e49746114011861609c40d48ea700223044460959e8fb71ba4431479188823ad227cc70f2871056e13781a91ff6585a083c1071512145c006816b2cfe2af42a5889123e621e450d8e91023a09ac5d18369149a09cc183815b04eb1bec9098ab2820f09d428b800d0a8e14ac083817114fe152c44888e91a22299428b852b0a9622444748a8308fa240451d84f9150a09bc6b281f511360c2c68b81a9011a5ad40f144f9911e196c13781a912a9041e295851702d61e442a5889111d22ca428b852b0a96224c8fb854d142a11f44808a0304e6034c27c8a011c2228640839603142d13e613381b109f228623c8c16b0a56145c55b8a1108fa347c4808891148647cc4748273254226c40d48a6c8277555409d47458cb6255227cc96d1b65117628b8a6d02361f6c23e8ab6877b311c3828c0a84eb09d446a82750a2e00341de94a9151229fc54289b70a9652ac067889114ca23a4447865b292d0ef60b582770d0e145c22e8abd14362b3cb4b8ba31126225440b88710faa1ecc27c8a35108e298c1de8ab289f35a5c4488ba304ee227c4ff832715a11176b3f82770a2e241422e854d0a96285c44888950e0a23a43d987910cb61d142eb86b288bb59fc343851714222ae45158cad14da152c4498895108e) (ReplayFast.packedGroup 6 0x25865068a7b1c7229524afc8db00365914b4b889111d22a8c4af8a7a91b705ac46d490598da003400d894d153a5a5c4498905154a47dc550896114f524160b5890492c30dc449a95e70d1a504a27ccd11024213e24aac83f2b892536b22894d003600344aa8a9d154e5a5c1b885b3113a1c14387883f154629a4b4c851714a9255693d8a9d154e14a45c1494d8036236c0b58a7a927b2a941938a5491b7236400d964511b5241646c801b18da236eb4b889123e6283413c8aa691b3003400d8a9c914b04849094897808e549a447d2a705991b1e1c2827f1379036e95286652502337c1c8814f0ee21afc3638e31069607e46f780da9063048408e8afe8f2f048438792128d0717fc144830b0d661ad4754863b05ea1d7c37082e11061145e3748cd7060a18ec31782f51b5511f617a875e88bb501472743cb87960a2c67b86e9061e253446685ff0ece13648fc94e8874b0a2c42342cf8db65242159c361029e0e241828293285655fc163922f24320acc17a88d8820f1f84479955e80e72bb412f8ad28037006c03981070a2e003416783a50a52152c448889d23e621e441f967d11be1a0c66a845d148e11f4976468391be492450143a586a2145c1d28cd5156e11f497442cf8a2e28acb4b8891113a47cc40f883f2cfa0e74500825719aa28bc23e825d25da341c9918683059e045c37d89551c5e288222ecd0726461a0c06f811708b91bfe12e8a2e8be709dc09d43a594220bce29692c0827715146fb8673019e255417988da803701cc1c981070a2e003400d83a5112e14a42a5889123e659f409d879712c649241c88a028277145c44b85290a96227441f889310e2224440f85f308fa04ec0a783911ce630ec52486ff146e240452045f3912e145c294854b112247ccb3e8393074a28540a783911ce6291c294854b113a20fc448881f06da5a644478319158e297486485f314e1225ea1b8897148611f461d489787260e9455b47978a2e14a42a5889123e659f444e883f112621c41b2836d2d321e5c12e91eb112e0e44a0189ff149d225e5078a05058a281a3cbd1f32cfa28541c889ff14b91bfe52485f30dfe28e22f9c3650be51bfe1b58dc127b91a261c8814f0ee207bc81c8269019e213446d89b9049517ce14989c0874b151c30a8e2d1c6213d41d2945f1cf61b843ce866b004d0e9671886430c2a0d940b8828312a6337c91286bf114a009a00dc073020e145c00683a500362aec294854b112247ccb3e85f3149639cc50c45f38a2e14a42a5889d107e25ec564401b820e01cc1d285170be614a42a5889d107e0d4c924801b136117ce006810700e60e94a1b8a430a2e006c41b91f71b962ada00dc36d00350e961c989da83c3053c77e8305031a308a09dc3931f49036e6f988da80e701cc083800d03c2036c09d8a7f0a2e14a42a588970f6a224443c83a514463354541847d0be629940908cdf127a29f22f9c3630722053c3b882931b7e0c0c34481170be628ec0fa92d9116e1bfc39689f08be74adc32d80d108ba37821d2c517074904ee7d280db82d6041c0f08073001a036c09d83850a8e1e5c2f98a1508fa46c426d89bd2716335c12b84f50c2e343c32d928e8be7151c28b85290a960474135838510c641fc26d8bff137a09cc2f9486386b61e6c09c479791f2136c1458d21027241fc398c121023a281a09dc1070e62145c294854b112647dc448887923e62f4c08e8d79016e1e5c4f540db83c201cc083813b0a2e0034a8480db17fe0c3c482847d2299036e083813b06b60e14006854709b639e42a0857701b61e843c3867d0cee2794329833f1c32168418082c68277041c006950902751e5e991868308b91a8e1ec84a888bb11c437d83d9095d0b3e069826f035252320f0c073020e145c00682cf02d629fc294854b19aa2a0c23e80d111b6492408b889314462a0c3138a5106aa225c3da87fd147607a412d92b725c61a8c104865b0bae060c6f0930b03660bac07981e0859f151c1678170874b14a42a5889323ee4b6a167c073020e145c00683852a121174294854b074a150492480db0f42196c33e8677059e429c431826b142a11f43cb42cf820e00341af82850dae0edc70c82cf0ca61e1a431c5f314051e6e14286d6874b145c00681072a12117429483a51d2209ac18b9249136111762a0810f08761e6ca29845c8f37151c4b6443b94b20424554413b94222adc2968d1f112647dc70e8aba80e701cc21d8863020e00347d2879b0d1209ec1c8814f0ee225840f780cf027525861b088c9031a0c444b049ff86c21dc43748cd728be18dc667479b84f61e6a4fec0eb11b51e6e0838fa50722053c3b8800d0f3607bc067813b11b51e6e00681071f4a15141c883610a2e27f453f85290a9622543ea818d0f36051c0a28081020a32aca6792a51e7e05ec99b9215059927f67d28107001a27f428b8cdf254a559c70c85c9004e193c06886bf11b6045c53f85290a9622543ea818d24164cda4fec10713b733547d24961a982076a4a9ce310c2a337c95285c902f5218e13f8107070a0d843fcc30d074d1cc6a84810688bb1174508443b80e6041c006843b0a2e29fc398852903de0e3c134854b112647dc53296a91412053c4ac80cf0ce6236c125896100f21fe44fe47318a2e29fc29487310a96224440f887914ca048466f86fb2426))) (q (ReplayFast.packedGroup 6 0x1e2c9da415baafa213468c412b957e28b409583510c4e097c16e815b2b6216a45628a6f01a2150c1cb89eb106a20dc41d8ab510be1ed44ad8a45071a2aac23b83e509aa11bc21b882e88ef146c683812f01a22a4423d84ed0d3e10ac32d84772ce5135626a83e5011e26ecb5a84268b530d445628a132aea29ba276c47b1ad905a641a84ed2c41056e2d4838905ba04ac21c876f0e9a033c45e815b06c60a4c37483050c1e1e3485a84f502d1056e12f8ac514b62ad41b895fb0a5e20d4474815a8e9b0d443a3ca45158a27542978afe8b530b7409594510b520a4c1828ac51426276caa083872aed16a612f8a13158a082442c89da8a93135489642dd8256429c7508e770722337c95286fb04be0d443b7854919ae0d8c374860b199e168437d8ab514de04841b58395106a20e440f87d505ba051414681050e99152612f8a5b156a3734537420986de296c3a38ab482572afc516820906a2189c12f812b2b620e5c41d87b51582545cad88397106a23a45378ac515221c1c9d989eb0f2629142a48ab482572b0421c89250412284c12f862706a204ac5378835106e20ec41c836b103e205c3da87d52a2e2a445378391029e1dbc0688faf13ce2ca452d8363166a37cc2c685a9016a09bc6c34b3581a2279c1c88faf0a8a0f94aa791ef08de19f432e8721086e16542cf8181011e10922d4ca6f156a37cc2d490c8965325a45554209945a2afc560825f041224945628a131a1a2bfe4df8ab484132afc1048a2c84170d441054209924a2b0412f862706a20e2c3b7839d106e20e43fe87d50f662bfc1b18293142603447d78dbf022e079c10481831b8650440a24aff94b60e2c57f4b23937e284a57fc25f073a20e43ea8a1315db03447d7896f822e0c8c0a2484da8c61bec08b865b04a91d1e7b08cec877f0e1c4b7432986de0d3c1cc8837102e1b6476781090652164c157432986de0d3c1cc88390f661f5441b88710db23b3c0848da327ce0ca41df8149028a1d1c2d7825d00b24bfa194c36f2bf620e43ea8837102e20d44008109190a0514194828d022e2132569ce310dc21e5252ac705234653124ffc33f052e377a4afcac52502284a061c5412632030c9dc84710b9e1412482c67121a2541c31d87868e5b284c5378ac115560adc55a43af875e4af209ec615120a04f4396895e93e3033401149eb86e2581a2a4c65b0a91279632f825d2255276e5228abf278a27542998a1292d707cc9b24669871e19a427a94750f4219e473d496384ba291232ec6770c66215430cc84f0a1918260f89442885b517c1b28cbd12c625ac19b842d250e2e343c3442d89ee18dc72287831cf61b220f6c42d0cba18640f686088fff14c4092870928320c6466c420b8ffe082a4e0d465069e27023ffc7ff11bd1f061b187c0938333ac47a49b9933e11ca083c1071b6d26c62ae8d08931f1b940bf497bac5a49fc35a41bf86da0a3c0df88de92e709a4910495384de304249ec789247e1674329860b1ebd236626893548d231a448e148a5a2023da421f91128e7344f47b9843f22991a26269871b099115ee38d8526827717c401340db99be036c39c4111850a044200dc8a5024624dc09d87db0036236429486892716337c28986fb2d2e224443c857a8d1324f446c8529114a25b449b81230fb6006c0068aa314f60dac4b98689144e263c12f825912262a849408baa8d13254c3448aa104ba28fa4b9c709024214a48f59665106a1394903496d82d62296b2288a4926f23646368937003624f45529697113a20fc00d894314f525861c28285137924f600d813b14d124de0b5893c914b006c09d89368af729a44528a9a824704ec3ed801b001a048c0b58cdf0df62a7452a8a6914f6048480c94bb2439048e09d800d0036048c294857b1419048e60d8b2317da048c635493d8276006c6368937941a5aa453449058c2a426c37bc5610ded21361c587a51b5e0bfa09dc7db0036003409d884d120a24dc4b08aa1153a29ec294893c92c318549528cdf0cd6257e393855d02fe4b2249bc77106c636fc49b830119be184c396855d02f64b242d08c22920b1f6c4269403120924f649e96452cc924f612f825d144e571c51f4905803600342a384db021e40ac441ca5502122a6a426c13b0a8e21340b887db17fe00342a383011f3d213609d87db0036003454e8a0d14aa38e453d884d0a26129a426c26b249228fa37bc66b1105099ea8487da82771f6c3b8801b001a31b41338a9d2d2e2244449889d23e647dc41f8aa514f659f4506814f0dee04ec55085e119e6289c4268a3e8277006c3ed800d04ce2a7453d8c6d2d2e22448f9967d141a2a9429492c32cca0db412b813b147d1bde5528a5512e62a6a0f0c3050526053c0f08efd03e6486437186f684cf05ac636800d00362a74b4b889323ee2414180893d154a28342f0826b144e099c51f493d86b631b45508a0d2b0e09ac51f490598da003400d87db153a5a5c44991f7141a09ac51f890500362a9449e85e115461ae45134905954224f4339931515451f6e3ed801b154d1f6e3ed801b001a2a7400d8a6909f314ac1bb870f09f2139467148db8df6484a3edc8d912be236c482801b0fb60e244b0836305260c1453d9645216a384c2d9496180365914b4b889d107e29ecae28a548fb714ac4b087db020a283408e837d1a61) (q (ReplayFast.packedGroup 6 0xa0c3c3929f021e0c8c488820880870ca40219099025610b4562876b0e7e0d3c7108abf148a5a644ea865f04ba20d441b883909de23a4400881702ee1f543c98a6f153e366c385870d03da07ac191828f069e1ddc4e582a90b22157c44387cf11961b74727811f05ae02f411d432980860c540878323200d082654f8aab15220eec80687591ff9010e10490990256190c1b28a1307120a0c068878d025a049c0b3821d043e03d4021857c84132a0484c8209157e29143c7825d073a20d447493ff06522be44df8bf286530d3c3a38a12841308248538ac484132a041048b2314b6136c087832302562afc522825d04f63fe2104cac1041214ec54f8aab158a291452d872f065108261048963157d0eb612e8238833309ec388413d8e0a468c9f9412b825604f40cc817f86c64baa09eca2d033204ac09e817f075a0f2a224c52f0f2d05fe09e84f102e22a04095813d03322aac2248cd70c7618bc3748517156a537438a817f0bca0c443af451786a20ddc297870f0242484c440887d107e209c477839511be1facaaf8257148a06843a244f18256066428b8a6e889304ac09e819911f22b1209ecac1033204ac09e816b0892284c1d28a6f0e0e046c145957d0fbe208c16f81a101420df4299957d0fc223cc3cc865b0fbe208c16f81a1148a08b418690f7209e4544aa389568893066409584490256066409e83a502d61cb209ec4f11501036e09e80da89e32b04278855d02e20dc40cc835106c60e64537883510721c1c47487b30f26196c06887432772200a278c55d02e22b043c784f10dee22f40678a448abb06640b8812b0aba2b1406dc363254a0ebc33580da8abb0664095813d158913c61b88351073220d447493f31569030e33880c289870df43828cfc88930ebc56240a184ee19d405040198c8214943c286e12b5234dc7ce8581015e006435543a18512542a15dc5250c821e1437092eb065a56a430a85032a06009a123c53b037f40fc3c540bba4de116405d87a0833328b452d812b037e0a2c0b582bb048e0e84562819906be56b452243a186be5752123c2bb025606fc123816b0742112452d845d9856284a0ccd60903321f749f08a12889315745fd43a182d61cac39642bb848e29ba0dfca2d037e296a0fec23501e906fe540812b048e05c40df8a6f051e0dac191810f02aa0d543438aab0e4e29141d080cf071a257c54f876b0a3617fc22e8ab52a3e045c36887b5102e217c0fe89cb055213c46a58cff0d9608040ff84c308920aec6a047b58fa60512368c36b072a54f441c445d8da2048422e472786aa07a412c88df106e0a2469941bf862a043c1918d391a7a29bc1b5828f037e291413b92811fea07f441b95c5158907f61aa881703fa20422aecc7b167632346168109023625a440d8144848f04ac5818246874309dc29286412b520e843c243bf86fa47cc4748e612afa02dc08b949727360efa123c55d048e04aa2aec12b0d0615743938a808f1b03447d7472795820dc49e28171073220d447493f30e4e26fc5ba472782e229143c786f784b226fc42c455d82562b1414486150dee05c466f87270aba05fc5d8412b82562afa3a6c42f2c790b762928aec82570b740b5812a8a170e34067814f0a86341c217883b0d3d0b765168a1302e21e342858273070226f416e450b8f1a142c0b882dd061e335c9c5852510164c245628a4504b6197c14290f485bb0b743da8ac1195a29ba16ec17105ba51ec3da42dd82e2142c3da88c506fe04443a695ef05b91d3613c952523e21d3216ec5250ede14cc5228ab5085e07a432f853b05ba2712402c11711e224344029598918b05c43c687b506fe0444560830105260dfca92929b118a291412d8533148a2a7c55a81e90cbe189ca8b92ab138a40ec54847b58a162b123c6c2ab02e115de08e92aa85bb02dc16e450b8a1604ac3c687b506c615dc92482bf0f0e0a144f747b58256216c095878d0a160e14088838506c61504a2b85770f4219dc3c38e190ca51e3628583630f3604ae0958a808a1704ac1558a8082572afc516812b0ede3a840a7850b0f1a033c4928a9f0a4a25bc92086470f6a14fc21790b30a22123c33f496fab620e340678ac514de296cacb9541156a20e4a8f87d512dd1e3628593c5124a1e32576d241137703442a18aec8f1b1e344dd883495db4de443986f29377097c5628a4512b629ba492c9250a4a142c750876f1376276e06885a893770e4434f492582562a7a285cea102562a7c292850b11c3033c45e85431a0e10bc239812d024e1bcc3c593cd01ae49841e4889a90b32b1455a8d0d1581142e750812b153e1494285838901a2150c7d7842f08e604b409386f30f1621cc9da450b9d4215140958a9f029e21641b18f9701331dbc292814f1c7a14441498363071203447d789bf08e63fb409388e10132498443792e50a1603d242cca4514b6237c41c87d507122bb2426c42f05b920ee28884bf0de51ed61c685250ede1a7e2a1869e8f1b56c4aa0474d991a4ffc5e1469f829e10bc0688faf0a22391c7f642dda07e14ec85986f310e60fb416e450d8dca143232ec53d0a4a1dbc21785a9207e03343c593b51a0618d432e884f1acd183e05b85a98a7a14943b7842f26f21bcc81f89e707da1e2c6818855109e123c9818d2489ab1504069956e88ef18d4323855c85bb) (ReplayFast.packedGroup 6 0x11bc4f382b30262066cb3b4131a9ba4abc09842b380361c0466a816b05660e0e5418323950e288c53e8a7f0bc248ec6d242b38566006a18dc1210e1212aa16ec3bd19010656062816b03290ad63828a72832b1f6c0ca8a870fb61464544837b09e107c61bd891727e62b1a0cac52506c6053c0688543032a2bb2091c3830c3d03160628123146d066632d968882470314091819903e203141138a5d14b2097429482a38646295a0ccc1f1018a1f6c1b68199193a298c52e8a1f0a5622fa0f8c2a3018a07c409142a3818a1f6c1b6814f0332298c29580d10a864de40ca865b069a558a05dd2a519be17242928391057618544d1864101761afc07886f50c5a1ad20f8c54501a255220ccc0d10a864de45308a630cb6117206dc0b10c8a593c48140c5818a066400d81f1056a036c5238a410a2a197452185292cca097c15142b583e22934520851512620d44151c861143907c6525835303e2290c29481f3939a29020f8c3cb149607cc51c81e193e629020ccc01b018a29240cc8a430a5207c466a8a470132292c11489831472224c0f091f70bc228720f8c199148614a4526837104864b0c52541999cee192c51c836b149a290428a94130cb6034485941318a7e034437983eb0c72145a062c0c5003604c40cc82a3013106660f8813105464a9466f85c90a8a0e4415a80b101a21bcc3c681992ced0ad666f86fb06da13d4b1584fd2cce3aac4cd92c30d2a14a455b40998a4a0d8c2a283910ee2053c06893790d3e18cc7cb921f01310a8e098822799be15141c880d10de61e346e488ba83e33354098c7db02620b744a6813106c607c2098c7db044e04c405889bb19c904c63ed962b09ea0db41cd883501a2150c9bc88e90cb604c44bb8a34844f089c4a680b10c8a4e5a113c94d054658ac113836d073620d441e80d12a2a23a443a865b12ee2b4455e85192d2d089e11382a384b228d418d8a32844f1cfc2a380d11b921384144911c818b031411383632a96006a06dc8f901b5089e49b82b519aa0e442a3822719be0a8c068878d0366136c7e790e9045609ecb0742a399be4a942e480b10e4a18e46724227893e0a8c28c81e106da089c5388229156d0a8e28c81e107220db42ae851914e2363c2a482a2844f09741138d930d96185c058854507221dc4068842f0f1a182434f896b0de611cc98e965909ee37d49e683c713ba215428186c88abb09741138d930a931b2c30b851781620344b2c85f6893f07841c88771159229d412e91eb107a21d424f8abb2d2e144c34f449f8a9e034424f42b599aa0ad41b68acd0a3228c4a108ac6856b24dc159836d09ea13f428c82b50a5228aca108ab689fb2aec29482b489eb096437f449f88fe0eae6e48a968567278c38d94dd0a8a0e44068878d0cfa19dc42a86f3255e12ec18885f90ec507ce18183aa818b03140f982dd003507ce1b1801b03e31494a94814f01a2150c31841958a4a18c4a9440c5832a0db424f801b15a22b3c28c80c5157a5a5c1148893056629da062cad10a3202c429f864b14ee363c15186170d96031406893790a921164b2c930127050316a6e80b106c20a0c6b78bd703e607c438a80271c02172c29f8361043e047c19c882f03020314267449f8036127c28c836d09e303442a192cd26f1127e1b689370a5603442a193790cb625dc47989b51561065600d80d10a864de40ca865b026228cc51a88a7145d04c61b688df106a23a44bb8ad102622b2a0cac0d106da545432d8195146628d422ec51928250656336865b06da237c41a883d11d221d44bb8ad1159e1464b4b8abd0c9653742c085f106220a240ca952e885b14545dd43cb94960c6c52643b78a3229821b3c70519c50ca628a8aae86471454b3242b5ac5658cc94b42b393be0aca154cadb1775090e292938a845314a41b592c28413053408d8c5502b208ac114882083f3423c94d41ed86ae1da4aef41eb865e41220d8c1f906ce0d2a095d1191e31043603d8136811f050480f408b811e022c01140438256327409583650ede010c0d8814f021a07bc13488b3019e0e3470f8987049640e40d58166821b06c40b5810c835f1124772955e823f02b46f1410d8256010c0c6827b023e1ba41888c230219047e095827b008606340d8814f06ca53b408f86431c6242446728cf10dca48bc0f58026823f010c095827b0362047c0d78a6f148a2b045408abf158a4ecc12e91fc835f06340a783650ede0a4c1c48dbf060648bc6b5817b035e24b49dd874903b9047ea76818d06ca047c1c88853254a1e342b890c10f0621542c68297111d07ae2f480ed2d8a127a0d8c12b02e2010c13f8365031a0c341d396af253a0ce437292171c8a03b4a6f942c821b485c18887af021a35aa08fd4ed04f606341b2923f0f0e334467884f509fa1b9491787a30f4203de2e48026808704ac021827f01ee517c155864315a503de021811f0362296c09580f702d607ac56240f79c1613d41b28643244a38c413f866f076e0e1407b41eb88ba29ba0d8c2ab0085047e021812b04fe0d9436b410b8016042a021c04303d62f7c095826903de06c4603811f189605c4acb80cf071a0ad462141eb94b604ac02181b114de09a40f78171019e0e3412581a129ea090a0d8c12b12f206c20bbc0d30cfe093a08fd4370255010e5408a5b02560d9419480430c86)))) (q (q (ReplayFast.packedGroup 6 0x128c2a384db1cfa0a8406d838d090a053c1a5801b001a128c2a384db0e6e47647e7960f0542036c0aa9689048a27b48744041832601044ce4485867e273a006c16b001911d626584c6874b0d6c5a5400d80360a8406d928d00360e9423a800d0542036c28184fd0a8e121407880af0156226c39b960f094e4762242c439019e05540a782251f9e3e2c73e91b10a16341c0b2807b2d120b1406093cd09ee1f2c3e483f3247a2194242851723a6116434a840f239d145e73e88b517f246047a891ce8a1726346834503819e0e340a7826903de0d844ac80b11c3e261a27ec00d1f4513c64219564894f2de4640825f16b9003615080db019e0e34006951f025e04a43c581b303e220ba23bc26903de0d8468e44758542492406d43a580361dbc15080db0a4a0b16470850a83e309bc6dc41b383ea425a06dc0db0366031404c801b03e2090c11d81b30132031406d81f1058a0e94853801b04861174b4b889111d2286c9ff8a14858b006c0d98099018a036c0f88243061e11d425382c508ee0d6c30f83391add11de28c9697112647dc25181390a8e3a1c56a8b0d2d0e582c36586fb08ed129e58584f916850b16162845d24b6286a23ad509003607c4121845d2d2e224c8fb86c7057d0a1e3b8854108e907c600d828706f233b413587e111e61454b1996a110b607c455942c5961213e459f428780360a1cb50845d2d2e224447482c5142e531450d42c5aa120a1e162849f050d0b161ad8529094e1464b4b889310e247dc27884fd14020b1450744fd8a325a5c44888790946151c26d813909fa2c14090907e89fb14a42468a170636281a278c5e106b213f2253c01b10b62862250c67108e111de3af87610bfa136211dd63304d503e61fe934e81b7036c04c81b3047603e4a8482671422006c058864515762af493789910567415c44840f9818a06cc06d823b0132099c508950908ee0a2c1ad8a2b12562aec55e80f915720c3cadd813914da046c82d423b813206cc06d823b0566284423b827f2d52211c53642b3993a006a11dc099018a06cc06d8a11003614b411d8ab714562aec2f088d511c908ee1bc82430a4a2ae455b8a2b03d2096c2538abd195a197c48b8a6d100a4aaa0cac5f10c7a1ad206dc19503660acc06283790476036a237c58108fd036e00696a12c6614ec29694c30a9602dc4488dc920ae036c237852d094111be187846e89432b44559861d1bd628d2159c0c509e2146400682b30a760de40af94a1016e045c8598dc90de6196c98083eb10e6371434286130a32151cb5484a1121629da250c03909c218148e991b11cf2473c2508695186113c6159800d02be02dc1d890b32c66196c6e28ad082bf0de4296815f29861f8428a88f31566519455642b386f213c4006853b123258cc48f85472986528405b81172166372448d84e10a0614b4b548a2114e20acc53344f1801a14ec48c963306f2528408b891b09e1140e13f80b12c6a4282278d63316ad11bea6e853b21661bcc278858081f30d6407c42bf88de28520cac1b3018a02640ca82bf001a090c48f828b14360034a6e847f0cb611746e2447f8d621acc2f2817c857f247c006824308ba0a1e50d925b142906560d980c50132285c00681952a120a1c50d852b2d4211746e2865b10f6036c5008359139a283a143c00d2d4211745a194ab074a2c2a11dc35b050d065650a8503032a003422e8a171402286413f80b124b6286c50786d3047611fc505887b2142159415f423b8a9e224c8fb94e119c906562818a150476286450d8359032908ee12d81fb001a11bc46e88e5100221d42a7847f1416372443d80b70cb64c3c11d83730342247450345038a060034292876f0a7610bc1d8903f019a1e2c9da864d1401140e006852511ee28540f4800d04b60ec405b8a1b0a5647ea27ecb3d139a2caa27dc6710d6512ae2178f630ce2150498c8cbd019a11b43898995095503e60f4876906f214b40a6854b294252ac671941308ae224438186fd0cc218a4414888701f21e9a278c5f11c8612e485544ab82fa1aaa18fd4dd0e360c7c27d8665255e009c2f8875c893f145450744778a322aea237ca010bc2286222ec5190a2a2cb2059c0b10c1210bc85994952996008c1f580b2885b02c410e43cb8a2a2ab21d8c53b0ede14942d4884c873714eca3443238646097412c8ade86472c5412d8ad6804b1a4c34c8024860310bc48a42b38a32178423f924a855314545204267ad42099a062ca37013203140d9896d04862584501830f05521464296854b05662244187837f0f710aa62968bcd055247cc3508b9306fe253a178c08b01e90a0e3228283253e036a159ca031496397c51c40c5813203140d941f399c2449ca6140c59492280c06281f306fe0a4c180852d148229347d58ada83e728e46568a4c818b25b45018547056614b40f996a9149628e406283171d2252849348a4285670d6c29288f72512218c26d907f023a046c5c7847707610aa644882a8850f0c34143950c83e7146421641b381323e920cdca1d04be291a062c1f3149102660b58099018a28ea04cc16b0132031452841958c4a115a098c1dd05e2584a04cc195018a05ac2a283910a8e006c0688cd50f1a10bc23781312666089c04c8a831d2a06cc8748fcf0456583c13d83228263006c2a280d126f219f41c8878d085e) (q (ReplayFast.packedGroup 6 0x3141db8a5d140a2984296826b06f2296448f839b14be043c52b85892d52530c3698a1f149e02dc057827f016202a474e80f50c2e05fc011423b8476142c0b5891f142214b42a090a72d723f54536450b82d6142c1a48aaf18ee283a285c23b01b62aec48f8acd021e196455881090db240d211dc16b04761464b4b9509047614642b8850b112647dc2f0857d14062874b5486b9147115f644991f72a1209ac0bc82be8ae3291c1358a148a17142c11dca4b02d608ec50c455f89ea2ac2285c519064e142a23ec30b08f907d60fa8dec826f01b409b42c1829a0b02019c0e70065157632d8da8848f14943b78d37085e0e6c123454981a624ca2a3c32f2d0904ee0be813a8a2f002c92c413b8d621ad4332813a8197032c6298709181914160848a7c824b36dc092814d069e241c1478484832b15a44fe819489cb1c64a8141f583ea2b3c3848a7684d3026414b8529003609a42a28391047e5a5c6d284e501a21bcc7d78a4107b2045c1b684a910fe5a6211fc34f1126227440b883f2d320e74190836d04ae066c52580b1047d09a604c834f0a52006c13489130a2a5a2432d956315650c5e1b692c2847f193410e823f243d0ad6058864d06ca25ca14bc547056a0a5c29485170a32152c44991f70a0a00342a48e9104d60c5c062877f04ee19cc30b86b08a9354245794547856a0a5c29485170a32152c44891f3001a59f450245178a0a131c15a800d14c1141615a8297001a2814531854d0a07145452b44f1940a298ca928a5e852f006c14b82b589e20ad41ab85190a520c9c2a5889323ee1dfc30b85030a0a0a2c35886730742142e50b826b149114162818fa489db13b450b450382d60ad41ab85190a52152c44991f70efe185c1d082b50a3214a42a5889d107e0c9c2788a8504525a64539836d0be62922278c2b506ae1464294854b112647dc3bf8617112247cc19384f10742285c13c8ace89fb140c294854b113a20fc2a695c5141113c60b582b50a3214a42a5889d107e08f400d928d09962a2413496988997571453e42b5856a131c2658a191c72542454344cb99aa0ad2263c01b2d4202ec7d242b5856a006c26384cb04ce2b440b58a1906fa58cc74844c7856a14a400d834f1c72131c5688a190332558a265c019150d0ad627882b509fa132c281ca891c72286a27ed28d003513d62948adb0a2a1b649d69490856b0ad4278c267159a2b44a928ba88997132ca9284ed9c722a12265ca091ba2285a15ac529056a2a241a7826912260d9e28a8ab2856b128c15a837b06ce0ca428a8dd114f90d9e294854b06ce22744aa8a84856b0ad451d41b19be60a7c0d844c78032006a255d699241251b21dec0a913e100961a985190a5a24d4012899924f90b763c782dc875b146c27640e586da0eb2065c4a30779030e07280c280ff032c03f417f807e55e205dc17f0175129e2b28618859f147416743a586de0e921cdc0cd0735036e15080da815302a4304448586e63152152c25d054911fe28e8dd488f314143ce40a78b221b7a052c0a700060292010c021217d11de12d895a877f09c41df445b8c562db2219c40525fd10c63128c72804b146401243479b6a3692072c6711a6e03941a343a586fa0de45d04383a6760cb448243478c821ac217ad48909550bc613b8673192a1c4c23f42c1851e54cc6db42b5818a290c6e88a4880e70c8c0394297a51a0262134c36d06e22932125c24b14e9066e27a819a84972aec6888ad08487202c9b941f58e1e0ad20d9c617001222d20d6cb8116e5009601289348357432c53e419da7021734a65409d8ee20e3c81c836104d202c404e969513f102761b081ef04d202c404e8477043e43bc0ce8022818f10c42f540aba3ea2682006c547001a05c415083a501b502760fa80c7086602ac04e419d819627fa0b2c78b000901fe04481ab00fd003600d82a101b64a34006412f87fa466a057c5190f624ae2006c2a101b6492415080db001a02bc182864b052610e41c68155044a033c09780f101e606cc68385432d1219ec37982411136238c22d802907920fcc38b82f50bd615fc0ce81ad0312059485f41ad8fca1fb43e4884901820f047e241659f66431c7708889217104be15080db071a003405780cf05260c14a20864b1a0e150c379812711c61e2c0d982f081bf1d5416540af801a0c4415080db0a060a8406d800d0a8e09bc09786030bda037c26c81650ec21cf405781ad037650c416541ad852e033c1c6824b0662341c95382c8815f0a8406d80cf015d059600685f90542059406d40af815e07c206fc00d0bf20a8406d94dd01bd04be15080db0a8e0e9413780cf001a090cb19838d029e064c094812f0ece1d7c26c86fb0122078c0d083832c5616cc53b8abd0242576a097c26f0326090c37586e309e204bc0d683470e7a009c3b284d9012206ac3ba871103ca02ac16089d8825f078c0ee80ed0122593a094c0cf071a547c0978129105e1e2c0d94193811a11e20b2c6e301bf19fcb44400d801a0a8413780da801b0a8406d80df0542036c0068d06808317bc2fd8026801b0a8406d804124920032020c1a912a604b4181812703ea0104011400d801a128c2a384db02ca0a8406d838d0b1a4a9c81581930662355c128801b0a8e136c7e78155044a1bcc9e680c107e602443e68f2b0f7e00b4a004193801a) (ReplayFast.packedGroup 6 0x20d2062c12b018a46a4201917c818b101cb2d40c38a6e1442057ce8f092902662978964804b18943118b6080371b0424a401983de0d8444f80d904310036006809900320094062801a804b026452e802514a202bc0b58a04815f026406183b7015e298c2a680da804b02640618a61076e02bc531801b00320dc401289352842281412b8a1f01a65a242a1838d016207bc34086f303e21c4407a94f902520fc2061c099003600640618a5d018b0a5c2a48a58818702640618a5102d602640618a51140a031406dca59015e0264531837d0036140c0f940c5803209cc04c80af14c613e42789603149d030e04c801900360ad450f85250ede02bc53183712a8220d406982c523e623a4502897719da196c8598a58817704d423a4099817614ac06280990036006406d80c304e6050c1bb816b143211741ab84570a96504c30b88930cb6057c8fb86b1057d030e04c80c50176036cb1980990176031406d852b0185036e06d811102d6127a088c01902860e04a55816b0222285a0a1c16b140d036e06d801b0a4a1dbc00c82c5093d036e00d852500321dbc295854b113a20fcae282c5141102ee05d80c5003614943b78019015e050a062c099018a036cb1996a90a9a053c53640db8032031404c8fa90702044429680af03ee036c0a7851514d632b419441f7ab2e549453940db94da37b44fa40c5813203140578a771cbe2b42062c01900360ad4296814d015e29dc51a828f2d521a841ba811b06aa139c3ef87e10656336441181e715120b641c082730342204a04cc099018a036c0b589a91431057e0588d7c81b700640af80c58132031429596330187030c2a540998032006c15a80c501b609ccb0181f702d614ac00c849f141e280450b854b02120d5436c8893102e02620fbc0db0032057ea3d80c4829f0df40f9801a81b7053c062852b00323e94afe8a7f06e22aa406d8a7e829f0064062814f04e6580c0af816b044e285a0afc54d2a4a0ca20a7c01b0a4a006447080af09fa1ab471c849e818b02ec05780c515120d7c3cd4143858a286a062c0af029e006400d82b5146a0d5429282f311c2286a05dc0af15660d245684099925e22543ea889111d209b418381f70352045c0a181da803300640b580c5015e1f6c05d8229003202640af852b1486091c0618adb1481031614b80bb803205ac11480af0fb6057c2958019013202ec06896890cb608cc47e9563018908ce05787db032a290a05dc229055202bc3ed8019013202ecb4b8a3b0eee08fa061c89d107e57140614229803205ac05787db02be0dec295801901325a2432d897711e623d443a883f15b6132a0afc0190132057c1a480af156506c60848ab282bf00640b5815f015e1f6c00c8abd15a203440cac2470761057e057801904d22a2206dc51522e1006600c8a030032036c572815f0032036c24f837b0a5628148b8925b141206c450a415f803202bc50d40198032057c154837d032a006c0f98a42832b0aa4748415f803202bc526401982be006406d85190a9a14b400d822914ae065452c42298a3215342968349155214ec82b8b2482bf006406d80af14c60d24559401981b608a40af801b052e14b400c8ab1032a2aea00cc37900361904b508297048e00643a6843b1552296453f8ab9077210220afc22906f208cc11d815f2c6626da0afc01b015e0ec405b815e84772adc3338aa88467153408e897f079508a60578ad101b602bc53183790a5a006c0a7826b298645c455e80b71512099c1d841b184ce28620cacadb0a760aca0a7c0af06cd03160628b9f06922e6205dc0c514960d1c52040af801a02ec0578229013102be00d84d5029e006c05d80c5036202bc17a8afa815f02ec06281b1032a2bf4057836d24362bda0d8c52d015e0db4961819501762982057c195029e0a5c05d80af15e62f845ee8519029e02ec05796a927da2f3a0cac4c7029d05fe72294fa829f08ec05d80db013228140a780db0176031452e852d01760974151414f817602bc06d8a50817702ec0bf801b05e202ec00d817f05760a84057877104fe053c1c892a51cee500c66f81950cca0a0c0d8417f84fe05fc114d571003505fe13f817f003602ec06887012c6608a41a48a41155a0db467982a5105a20f4514861710ea02c4b4b93b5155247bc1198a8c8453034400d823f159209a455d8233075505fe00d80bb015e1c04061ca87069229f205dc01b017605fc11480c3158d08a605d822902fe0ab400d877709aa034413485a915710ab605d832904520d3c00d817f193a28c412f86f9142d08a605d80af150902ee13f817f0eee1dc400d8525193a0ab41148321003602ec27a89db156d08a600d80bb055a0c5c29287770ee208a4190c321003603442d48aa88643006c162826884530d3c08486d9045213ac6c6887710e21edc468869b1ec90c5e1a796a30a9e599c1908893102e3214514825f15590ab60578a7d003602bc27a89db14fd08a628a834f15b6244c4498321102e0ab2113c4f5141d05fe00d8227064e0e6c2558349015e31d428c8529052e08a4276831702fe29cc524882b019e23ec51844ab869202bc620439b864e0d2405787e90df629f425583691d290c9e566801b0abe2aec113c22704ff3e94057c0af0477135400d417f95920c9c56340af815e216c00d40afaa1225b406d823b0132))) (q (ReplayFast.packedGroup 6 0x8e60f482ce83df05ac19380d1117a0894006848103de0d5418b41ef801a05ac19380d1117a04a441a88012d12196c11c8259059d04a646f8348803305ac1938019056617ac0f7836d0c4a05ac00c8129055a14646c941ef859e04a6094800d0d0e17c400c82b306da132a094c16b064e17ac1a9801905660974939883723ee03442a1841105e2185c74240198bd649242f881290032033c18b909511ce20fc4a188fb07610066683838d04f607bc7d380790f8e1a040548543019e02c420891d100320c8430b82c506e2144c41682f282530b3c2f89249019e17ac19083711636508441a84e31cea23a42a181288be305ac19345eb801a0f2a216c6172d59104613d80b10de603d498e8411085917a61b489f715e11786506967d1539175623f8a9a8b930d84a128d930d9630fa2d9d155228e11047b74589a1063ccc0a0902e8afb452c2be915b0d2a455a2bed14b0afa1a3c8aa457d8d16452a2b8c3fb1e49157e02b90410abd04be203812e8abf0ff422b454f87da0fa426e454d897210346b9454b823a29fa2a4cec31d8e10047644541a272452421f8f708a5b4facb13452b86a63e4a292caa7153a2a6c0d78a68897b2b245239605155908861b28637044110265418ac7156e0d7e39f84bd0a4a00341af8dfd0811149625e852514e22b1c3ff8a148a4b12f45638a151c2a0dbcb3e91f30fc220d447993f315960e2c29287c10a5329740848aac8a4b271c56444bd82da0aa2219c70506e24afa08cc1090db20dbc1a785332b8a51dc698883710723b3c70d87030232205c3d98031055e3d942c9843288c7148c6944449862250d2195c4d329ba15ec38d87650ec2165c42a42ad855a0cac12e8462855b096c12f82ac85bb44a4b06912281970b740658c48865305b409542cf82aa28040b68328848f134413f4155865205540b78a2282ab28a4194824714620b3c51a8155143e396471c8a3314560c7e29189d682ab055451785330652511cb1589d501d228744a38a20859f091c5188155145e0dbc194853928a614a45108a2b09a6521c50e819b02d2287ca238a330a3a364c3118d6109f905a608d839d02d25b0a123c36f048e1bec2248a35059e0c7c515444986de0ca42618a2b0892287c087834f02123b3c8158e1b09a2408c2018a248893091c3838a210df6055451789a7116e2872123c32906de486c51985230e7e33f45158247146a14cca3b844928b1091e1b78a311452486c51983932546288408d831f0df6149412383af097a287c087831502123f6a292c5252492066a292c3290a46254466284498d9634a450f431fa5462884194836f243628cc29185350f3a1e840f9832d247e1e24305859d2632066c329860f1bcd0b3e1948cfd056e1bec6848a2082ab0554123ca290a4a288c1b78329048e14d41678a31243608cc51942cf848e1494511836f0652275c27b85130a4628ccb158769059e28d472e9093063e28745108a1f02360a3c10496c2859f0ca429a85331cb234ac0748a1f11ba288418293d90e46562a123c52514460dbc1948a2b2cfa33f43ee87df0df621c48fb887d048e4c6451a844914420b3ca238a1f0707042470a42cf946658ac28e82cf0efa287c3658832848f14945118a2b2cfa1f748fb83291462130c65f8a351b4228ca0aaca2906521494511836f02aa28acb3e8cfd0fbe1bec43e9319146a130c2248a311442135c5128531091a04742928a232cfa1f7c43e84a90faa38540a3810907fe0ff450f83050bfe451a0aac32902aa1494511836f09a613445188a25243628cc1c18247146a289c1dd8cad1d9e288450f83630baa58b4181913c8a530ca429c945314420dd4298967d23e620d44e38a33288e287c4fa95fb0df607cc0cd452582de0ca228cc51d05e1145613982b28a1710bc29b929310e611ca284c5612ab1140e2908f9c8863020449483fd080645b20d6c1ad0a06189c218450391a631ba27eca270c4a2a9227cca2f11d62a8227ac11d02422c22278cb471a8d13b614786db1031139e300828903c50d561e5832905660c94193434986920cac4a1835489ab0e445b544cb87960c5c15982a91cea2212245c90922fe1a4c34d91da885b02c422c93f90859010e201848a801b003402144c7801a262a255c00d1931122e006848a893f003458342ab801a0aaa244c00d28a1121e006960889070034af64481801a56c223ac00d19a502fe00680be88c700345a4445d801a2baa22bc00d090510260068c888797003456143b7801a12221d8c00d14dd0eae0068c128737003455a437b801a2c621bbc00d14250d9e0068b1286bf003459c4355801a2d7a1a4c00d16f50d1e0068adc865700345b34329801a28b2193c00d15010c860068ac4862f003454f42f3801a296a178c00d15550afe0068ac08577003424342b5801a1202159c00d14890ab60068b9c8553003455f42a5801a318a151c00d18c10a5e0068be285073c8c079911284ff14cc62b426d8a660dbc08d957525420c64ab0426b943659f455e4269a01640741fb901484cf043c74e84dc847f1eac0278d148477165493842338a46155a114c7730eea009a113d58b27b107de291884483e70e3c74941f180e20fc20afc2571f1a08041018f54829f118c9f5414380621614284412b801a2a42094d44526f104460588d5881b7486c54640d9a4be) (q (ReplayFast.packedGroup 6 0x77c09896130ea616340ad8fd91fbe3f747f181431fad05fe0b683dc82b73b1475e8ebf11463b320aacd2f279a077c0059612825703647ac863b0c5e11f426b89a32c5a1a9ca23810f0b4a0c7ca0b865b214a04c43a989ab0b025744a5f809d0256293c53282cf147229a45358259077604247fb412b8256298c52b81af14b104ae147852502560eec08490111fde0b5c7ee412b9566573c55441258802402206cc6e10dce1602051cf59001902761948a0b013a2a5c09580d9153214e40518a79024a056c549941702aa51fc12c8a3c82b7027454b812b014629e40ad8a9504be09745128669147903661948a0b013a2a5c095815b152a511c529837d024a05fc53c819914ce067454989a704be5a6451e80d91449067604e8a970256056c54a9447282e1a0a0ccc09d152e04ac0ad8a95288e294c0bf8a79069e0ca4aba8a0a824b04ac09283291416027454b812b02b62a54a238a53069e3e4c18f8a8e82b704ac0cc815b151e0674a928a9882b704ac0b7819d15320ca450581fd152632b453381f314f20e744d3958f106a28f405b91f311d2056a0fec329141607cc0ce8a990a66027454b812b0d0e505c167817f14f20d44ac79563016e196c546811914a61bb423141f3825604940ce8a99195a299c0f98a9304ba097c51e95d3144907ce299809d152e04aca0b82cf06a20964a718a3d077e20d20cec12b0332027454b812b014629e439f836f033a294c1a796991c7220d4547881f2546299c18a828f023626b470686fb176a07cc51e419d813a2a5c09580a314f20d8c2318c8b1a161b2c5468a67147a0adc54783af152609744a886fb0c66359a0bfc16f02550276095809d024b05bc53c409d813a2a3c3bb920f02563d5c0cc40db8a5e10ca04ec12b01b62a54269809d14ce1c8c0b68a0b0a6a049454c83930eee275c16984f70a26294c695830511ba089a06dc12515320dc406d412582560274533871d152a05b4505836f01b502760bf809d15260dac3bb920f0ed20ca409280db15290496505812b1c6e28f40929489151d049608d814d2cfa3e4c092848504b2294c70a828d144a04141b0844882ff04ac54c817f033305b4505417f8eee483caba409d8eee483c1948a0b013a55d454c409d82fe20dc8fb809d14a6354c546409d8652282c0cc8a8b06d602747a38154813b04ac290809d016228f412e926102222a3465293f90a3a17220bfc19915160ca4505901919e605fc529809d147906661b5851f128a508412e8a25286e28f20bfc9a11449054e3738f58806f07040fe81c32b8600da03cc69b23bd00de0ce81bd05ce01e492c81c103fa070c01b812f018a4eac25f817f01ae4c846a1815307a24db467c415382a639c20bfc1c1038600dc09781fd097e0314173816d2642350c1e88039018500de173803703fa068408b819902da045c0d082e703fa00dc03c819d24b206dc92b925515320664463824514ce05fc505957d0fbe208c16f82d90e0e0a3c5f3417f861a08945878b1d0e0e576c1a6835306a20b3458f8ad90dca05fa112d57d0fbe208c16f826d04490916463831f06220c4c1228b011802305c2998d9e848b091416c88250fc255f4505424586320a3c57a84e117b1066606b837b054a0eac12284832afa06643ef83111046518414b424586f60a941d585331c4e4a820cec1fd0ba617440ce403783fa0b9c12281c1006d091629e8079119213140808134806f07f44ba803705ce01e40fe853d037a0e3c1869321026a04041228fd10f4509163b8838f2072054400e81710ee203d406180b4806f07f4138853d05ce0e14702877100f20e8ca3a87a11fa2091433c829f2816213c1a59321006d09c60fe82e7062a39dc29e8079026a0404a4384c483fb0b9c2f885710382070c697842905ce491c0de85f3055209c406981fc8be70b9c00c81388ae3070c0e084270ae20b9c19481388be305b409c4571838607040974543a1f2453434d91588a7f5424154451985e60ec41bb8dbd057d1416a84832088df3644237433194ba0cc464786db18f913862998cd889970dd40a6882903ce5682097d62f025e15c4789448183ca50cc0ed4435a026408c200902e86631b5436c8c7e84e70c1c1c08273074e0cc46b24431a23e1a2c89044118a4600320afc15f2139030e290842f01850e361c3892084e309c49db4349a4fe591a19fc5b9274d0ba62828a5085a72a5c53c8a8d1cb22a62162c3cf2c5a2782112c225186d0ab621889291e1e0fd478b42a383be07941748cb0847308e415191b907ea4612151c3fb07ee45e211cd19722d610048cf4225a8e630e20f7d133227e0fe477d419985460a9438383aa825318f4856817c823f10f480640d7801a0f2c06888bd00de0bcc1d88e6305e101be0378019055101be21a80190552034406b80a904f622f49fe8129031a01bc15981990f5207bc91b8cf1023e20ba0f7c18d04f6388c38f80ed225e20ba0ccc0d127fa22f429f92471fda1384262406f8bfe0c4484f8d9700de4a2a094c0d101ae09ec1f280910c02109407a82350d69035e094801901ae0aa494682b281af0064154812901a20a240cc80f5011a0acc1c680d7105d0666144812901a20acc1c6948b0cea52cc19f833108aa5612094c16b064e034445e8321047207bc112800d2c5605ac094883507620d541698199062d) (ReplayFast.packedGroup 6 0x58c26880531302013c20c82a303ca05ec55781810212297c18181f48117104403f80ad04f60494046800d0a6e063c10e85570c923274a0b83650e7e058c26882b1001a0d9413d807f015a063c10c833913ee0994a0b82210a6e104410e81250aae327404686490e7e058c3b7800f0016001407a801b00a610640f282a3009e05b426889810d9605bc0a3817b01960c0c174808a82f73cf481b81412119014e0298199021e17bc0bd4163858a12049bb8052828f1dbc208807f001e02b413d800b000a049404680f5001a14dc0c7855700360d941328221193a05b42f4814709a2027416282ac828f1cfc046898109ba051c0b1817b0bde5b140c982bd29a6162434d869082c7043ca69825d146d051e4c082a1069e5a64087883700a6534c43883b904ba11145d98f5715d104961b284110f11006e234814f0035033e23d809c80ff09ec03f80cf01ea024413d807f019e03d40068537282e10441b281252446155c3c4829f26560b0c14b4125801a14dc20881250aad04c62498022824b058c2088365001a01fc13d80cf247e192404e80f52d2a08e40548c9d282e1dbc26e9493024a043c134810f02610496092827b00fe5a54208876f019e00340b184dd2926141c21583650f121b2c91f86490c6e185c04e8c9d01ea02040b6853702de02a4a0b909b0dca0fac70786210cfe045417084cf022e36b40a387d10fa61f648f9885f11ae4d9c112412584f601fcb4a84110ede033c006816309ba524c1b2923f0c9218dc3c480f5047202a4a0b812521361b941f58621022a089c5634125813a043c294812504d301c423082a50045058e006807f04f6033c04e8c9d0472505c0fb94470b56043c09885d302c614a421a416382c611ec441843482c73e147e690e5208e444a098c125110614a423d89d0819f09ec03f96950472003429b8c9d08220d943b780cd077a039c0678163288e507c18f823309ae126c0878755013a04c40cc888308d211ec0808df082c7039c1de827b00fe5a5411c841106ca1dbc0b1819908d21244249826907ce391491f4269813a1374062416381ce08e400681630b8a09a446c821684d309140b1856b0ada010426e42459abe003210bc2ad0139058e03f827b2446033c10b800d01ce0ef4069816d047214dc0b7941708220d9481886050ae6124c46c8789213611e4365808b02c60ba421d89e5146e38e4501408b801a05bc0c0808b14fe282454484c314f9022e00685e90115060655c8a851c2a285a067c00d01ce033411c8537282e0604067421781ce0ef413d807f2d2a08e4006853708220d943b7846b08ca066428892230b82124c8184181a88e0c7c11984d7021e14a409840cf801a039c1de827b00fe5a5411c853702de02a4a0b841106ca1dbc2ab923f0f1218dc10b82b111b2053c067819921360a5415e85c328d606045634217801a3274a0b8aa100fe08e439c4211962a047462241b1a402007a0c6c44124f1058e0d88a628117022c5018a1114aa286a045cb9114b2290c4e08abc80ff10441b2923f00fe192431b8239001a14dc20883650f1203b4071810f254e426c3728271048a18841f58115031901fe10b8211047203b4071808b00fd040e4ae809c811700340b6836508221e2429b855704f6022c08187550eb20792081c64904f6040c26e828d2af5040e2b696c50c41022e006816d06ca10443c485370aae1924a0b8e4503ee1b0436181030116134414f84bb0331022e36086c3020609ec30b800906ca1dbc26e8139051a0bb40ef407f8822003407180ed06ca1e2429b85570c9202a4a0b81670116058c0fb807e82c70fbc134847080ff18dc1b284110f1209b4006816d0a6e155c0b794170a9e529c238807f2612058c18a81390b0d01fe47d813900fd09b600685370822155ca23909b09ba153c13640cf813a1374133814f062a033a045c08b07da0a7c0cc42b1801a505c0b784088263027409891e91c910a963108471264a0a7214fd0f326550a5e2e08470851b18dc00684131fda11c402086c3020604e40b18b6f246d09c61f3826da9ca09a62e08198848b155c26e9447021d08e664e82390c920f5a11cc365001a3274a0389928117022c46c422788220d8c64e82c5001a02a429a8181031b400c2678491077906062868e45013a0034a0b818d030236b41568117013a0d8c04094d127b6076411c8e0f15961ccc3838b08844b08941138c2f167a4f846484227844e2c9c63889a71879089e23d869c844b2f1c5dc83ad175907f62cf92c480030ad425588670002143a0f9c65b2ab907be1b78e1a82fb18f40be82292bf104be906817c819f07bc77c8ef707fa44c2008c16d01ae004468340a1884e04bc04e401182da028426c80cf02da028400c82a90022136a067cdf30b1a05b400c82a904ee033c946867512b202d438840a182da00641549153006e02820cec5411ed610f47b64199884a0ac404e417f877602720adc4af09d612b20aad241021d054e27b84fe82870f3cb16815282631524098900b080e403a098c4050806407206cc0d90bfe04ae14486b2824b049413440d9801a148c9c680d90d4a1d547ac40d98cea0362092c125202e0fd4807412587f6049206cc0d91eb218ec317847d09ae268cb1686a7288e043c18f941702560554158893902fe04c47e885cd24b2005407a41318562))))) (q (q (q (ReplayFast.packedGroup 6 0xeb41bb83b102460afc00683cb0ed205e4179828f06ae1b545da881511ba513c420877b030610b473a4179861a048c1bb8013057e0ec46568321070a0d7414283a6828f1bec717412386ba0a14009816b06ee0eb40a3812313660c3c15482b312fe54341904147802605ac1d68377090e00341e58769050a0ec4179828f06ae07b4159837302f20c840a393e10fba1f7c3f083131022208c47982d928ca068411882a91f7217fc59041ed83da0c843cf82aa83db004c1d8801106ee0dd41d6838105e60a3c14293e10fbe208c5e282d882f7035c1cd4013801a004c13982b28027004c2b782ce80270c1c0b5837706f20f2c00982a90ed2121c1bf835904b607a40bd82f306b60a4c05691f310024a6c4148ced06420e6c397855d242105ee0f482a904b60f2c312837706f2121c15081ed11da51941138320815b18943fd88dd13923a8c3bd401380260afc1bd817b059d004e1bf828b137a0bcc184801307420e6c06c83cb0c2e0eba009c5ff051656ec19a8333065e249c06c837f00261c8c29d83a105f20bdc59787650ebe1acc75482e1264a12cc32b86f3116a039c056417b82f60c5c00683cb06b205ac1bb8505001a0f2ca92839b0a760bc482b953882f709cc15981e9001a0f2c1ac816b06ee0de41bf87692a120c8444c88dd060e05ea1d7c45f05e10eb61d8811b06ed01e634c80788723148407880eb1ab2340c4f3865082770e4400c8285055215a4272856502750eae26b8d00837314dc07880eb03710e8e0488052872703ac078850b1ab10e3e196937c86f70d742b340438d32010a11bc5b70d2608da0a7c14f133d0da69fc8fe90a2e076a1b3cf1504d23c7a1b0c98f036d01f60f181e51a5e01f218ec1530a6a22d4b16417382e616e410f86070fe61fc418e90ae846f08dc156408b8b7e022a11bd2d1058903ee96882cc814f08dca1b80fa806b147401a86bb014d0b260b7828485033c6c2208eb683734de43538d58824733dc49389d306ba0a044de816f061e0cdc90c83690246249c0dc929f09b253743ca41b983721acc0dc8cb70ebe1bec366849f05e20ddca7e839a83731d543a785e5059255fc1e9952b1d0503de07784d719f64a7c30580f703710d2e2688d54868f20d4aca433f8b9659da19cc25712890a1600683cb050a0a24154432b8c4a0b3a165d32f05950a161958285064d0cae19582f10a3a09ec1b6833886570064178851d04f6095c28a832b08ba00641a3862506ce364c9248488865709ec178851d06560dbc19cd421059d0cae28a832686530d64167432386a23e4a18cc6a725f90bb69788d8a81ef1afc07b42df8a6204748f988791af212a405b89c2810f0fcc04342d387e61772166c3f308ad0b161f983b685830fcc1e142b587e60f02158c3f307c10ab61f983de854b0fcc15a409d88160272042c08501390a8e202809c853f100c04e429788020272041c08301390a561ff809c851b0ff404e427787f60272138c3f9013909b61fb809c84d30fd404e426587b60272129c407013908ee2ec809c84730dd4160400187f60002114c3fd0abd089ea8482aa825314ec094422585121c42021c0310085088604884e6843f018419f42198d4a08ea104c573094d07e6208909a83ef104439041f58c6606de231800c836b05b400c41938f8200320c7c4112cdd0606a23800c82f705340fc414786e6082208fc27708a9042e11486c481970d4c1cc8a3f106e147c82140c9873605b45084017802e042a037c25b04be2e6a010c0cb1cee15ec269871d00de14f438d810f0302155c2648521264252240649407287a008455085292036047c8134021819615ec0c0853d09a6155c2909489019250f438d84c90e3a39dc6fa8135003a05ec04e9321280e144c037810f028e095c1298339065a521c48f8021043e063c076888300a611ec3ab914c831f095c10f80ed1f6e014a010c655016a4a14a47802104ba096c54382e916c62d345ac802509d9008612b82cf04be008423d8b968303032c2698da082f7032c38d84d30c061d7473b871d09924c84a0380912465051e0658e7709a61c74037891f0d12051c85182e92055051e06488092912521c0378147097a2972064c0cb04a60cdc2bd84d30e361d744d280c8828f032c129871b09a60da429e86cb0aae054c289931b284a0274922847b2361032e73b891f02e101f69fc819880df01f448f806f02e103262fc885480fb0c441954073864601cc571402380a2169c1eb806700a2350c9fc81b50046169c26680f5081a06dc03e81bb0f16114c06480cb08ce4db2065c0fd020201fa064c0cb018b122c8bf81470861008e03385a700a206ec6a181b527f206dc46680c502f61034266807d08d2032401180fd00fd05ee290844f08d61abc2be82a8818b233403380511a864fe420681b7036a06ec0bd810108d60314061844f0d5e0aa424590f082f7014403e915c82c712fc26088b4828f45fc34786952249032e3578d63055103160808468817315540a740ad833211ac359408d829e0fc2045c069017102260468089004501fe71f905880a70314214809c80371044006827b06ca14dc03f818f011a155c00d81f7093617b40f2401b81161dbc208807f001e02b413d800b000a049404680f5001a14dc0c7821d0aae006c1b28219067227dc3248265044232740b6816f282e) (q (ReplayFast.packedGroup 6 0x31c54480df0159063605e82c91411037ea928024818f02b408e8285006a009405e82c914fa12346748da114ca0e2c6848193021e0ba47f3937b200d02b61648035017a282201ac025017a09ec1428257028e3e4c8f68a1b141e12341ce8835107200d443c87b309c60c6c503838b1a12064c37d93e7140900d641b883910e21ecc4808a0506c606dc64586cb0de2281a012c18d01e60674142802509ae09ec0568181018e195401a811d094602f40dc8981249e0f440ba40258946067405e80ad006a04740c08025018e03c406f924f04f619548a7818d818e0674056818104f605aa06fc27b0caa3d2c837907d088206b4550868b2555031e14280ad033a060401a811d017a09ec07580f301e2037c0638d590632358a063c4d708b220740298e3b018d037e21c84a324c64fe406f8981249e4a9c16540df89464fe40c68fe90016013c8f481e701be41a476b8f9904ca08a206fc75b01bd079e837875b1be1063683c908304a63b72012c19d015a060413d82850722128c05e8285033a1c7409c8035023a09ec05681810caa06340129086837303cc76d90730372094c146885d24fe41aa0dcd06101e641cc14f8eda815b00d40ce82c904f6095c0dc80ad0a5609bc0f681e7050a09ec1c9865483db0a140788d5903d9079e29882c9050a1c740f38a651c9629f20f6c26f04ae00d4142827b059206740dc80ad0a56047425180bd004a07b438e8139021e0ba47f241ed8a620e9467687e111e62a0c5448d89147506e60dc818d006a0b24174837d172106e60c684a3033a0a1401a811d017a0b240f6871d0272043c17481b883db06341648a8883cf0b24528418d806a09ec12b812dacfa051c0c640ad950e2d547c94035833a00d405684a3017a0a1450a8a1903ce286c38e8139140e043c09681210371079e16480bd141209ec0a3825706e20e5c41a88e927fe09bc50140ad806a02f413d8a15059e2814312845f141d00d605e82c9141206740c082a1017a09ec14281e703da0a4c38e81f306a628541678a1b0c4a0dc429781f5141a081c50181e91b121f5c47687fd23ee02b44e4877f006a4aea103c371050a095c1c38397106a23a429b82411cd907d61b8833883e702f450c41ed817a079c25181391d0e281a0f3c30503ce02f413d8a0f0a3a28541678fbd140d079e05e8181143106e67f089ab1fb506861c98284833b02f450b819d05922a120ced67d23e620d40ce827b13420b3a0cec2c904f6095c626832316f906368f98346830b06e41424183830609a41468f0e83073c5c14f916c81cb03948ca8f1f04e245da0bdc29705463c7a0bcc17102f105d60ba914882f318b430241759e020a7c89c41718ada158440589ae807b42fcb49803d1e0903960729169051a3c2a072c29f06cd02f60b68284812715040c6819c80c30d440f4865f0ed60db4aa08835106e23a440084770ffa1e4c6c4894b01ca16f4277806102ea4da440887f30fea1af43e680bd000e024c407820b040e061430d8d7a82d713e4167862709f90096164827b150e00945b4862508b62a820adc0eb050a0e4c0fa8d62828f0d44167412d941e0424502412991060b941e78561025a051c0948528828f033c7918141052a41e48d8968d233104ee8d591932d1a41ca096d27f110604a429480cf237504a6144897a824f3e1c8e484412351048e1408f2c81af3c643c88f2681a346048d8829f1e5502a68c584411eed006698d82eb1b0900460098327001a0f2c1a9801107624f7409d88350032035c06888e910f20aa41cd8d1102420c8426a84a10df60f640ad4011802605c400882cf01520a141c480d10f1a04b40938167011203d2008c013064e048c1908371001a07ec09d801105660d5446f8317106a23a406b968903e60e6a091c00d0796048c1d88013064e04a415992a300220e6c6fe83768253004c0b8800d0796048c1d88013064e1514a2982bf0252237a091c5eb024604ee00981708247004c1938011056609641b5835102460afc1cb8129906e47dc0c1412380260c9c00882b304b20d44192831702760c844f5817a815b1da48fb95dd1021004e00983b1001a0a141e58123059e02b4159801106ee04a415f811b195a0c840f6837523e6207c0ac80b72646051ca464129815a0acc09482f307020a144de4129815a0acc008837702d649241908533025105ae00983b1051e0a8405682b300220ddc1c0800d0796048c19482cf0ed20a1415f851907360b6c1908ae70552132c46e8d1a8253004c1d8828f015a0acc008837706ea121c1c0800d0796048c1948769050a046c95087dd0fbe1f84408882311e6079c16c81a1049a196ca3183130642008409c905a815b004c1d880ad05e60a3c09182cf03d20dcc00683cb06521da409482bf02d6121c1bb95eb209a23b446e90c51a3614fc1904129815a0bcc00683cb02460ca4167876900260ec4094816b06ed04a614781e906e6053411c95eb07361f7401093e1064102b61428179057e26f41c28321066e05e415f830f02d60ddc1ad8123059e07a400683cb06520a1400983b1298e0b541cd88dd015a537444c82a9062e04a4237417982d60ddc09182cf03d200341e5832900260ec40bc838506420b540f6c8dd030754c4178417986b60a143fc412382d6004c1d88123057e0ddc656832102f250dc15941798026) (ReplayFast.packedGroup 6 0x5c9ba80cf03aa02142cc81d90bf644246eb90fd002e17e42cd90a90b2e44442bf85950386433c9ba8dd90196053c7dd910d007a243c887824f02e600345d640cf9ba61372065c59903aa17ec04291090bf216549ba8f9c814f050483b40179de209c4881400d801a165405385fb02fe02148e086230b2e16540c78ab0801b02142cb85f9002e003426391c4802f166c04290bf014e17ec0bf81d90b3216542cb8017017a03943118627019e043c06540cf97e2006c5a840cb833a0a9c1388ec6802f165c00b8085014e17ec0bf81c303aa07642ca85f50bf2158406584430c46189c067846b01c60e7a067c0f502de043c18a8e9d01e2033c127890f1eb22eea078c13302ce0b3a067c5630ac2595425c838d1a121a12065c3d903b23c7409d8141021e407a00bc0170153165c2ca80a2802f02142ca85fb0ac202a40ec8017017b464c1388f1c802f47a4b3b801720e6023c78e40a98bf2029c05483150386075404285fb0c4604b406588c1133e02f2065c5f901520c5405384430c4e0b442fd81c303aa0764042859b217e01543f291ff0196038c067827126a23b9a067cfc72206068c86e40cb9d6609c47bc40bd8d3a292a054c0a7010a17ec2fc81b5060e04e40b784df093e41ba053c5f50bf605fc55640858b3216542fa85fb014e032c5508085087a02a40ec80bc815310f405e80ed012502162fd8599010a02a40ec8182815317ec2cc8085015207140c140a9814e17d40658aa1004a166c2cc85950152076a042c0a70bea032c55085990b2a0214054c0ed015102162fd85950b32166c0538f0f010a00940679101231642e47e28e8b045605e40e190da819f17d42ca8599014e032c55080cf01c625f2067c5fb133e029c2fa80cb15420aa401c85990b2a038ca6a80b8819716542cc85f5014e140c15440bd853e3cda053c0110b2a029c2cc8502814f17e42fd80cf154617ec0678317002617ec2ca8145014e0b3c06780252252097c53d40a7828a004c01280bd0bf6033c2cd85990b2a33c49118a7b036a038c07680f1014e05d412e80cb03864b2a0a2c013017a17ec06786250d320b3c0b68a7b01e3029c2ea401382de004a05ec0110bf6033c2cc85950b2e140c7ac8aa4815b0f8c2df8ee704e2436202ccb1102363012014c0250122560a012c289030a02f4012802904f60a1412b82cf14222aa455b836f04de290c02c80ad14b206040d040ad82d2269c7148a6c80b309ec0148025017a0a24137818514220dbc55b8aa9059e051c12b8ab902960e5455d88371072205c3ea80f1015a10ec0878a5903de05147a290231d9e1b64157805903a5068655d851d0c4a364a0cac30b027106160148025059229fa0b5c253024500a6144802882b7015c043414b8a3a20aa096c627059d048e812814120f500a601482850a6a3404091852304f619540b591d2824700a46a28284818f394c1298e6e80c333046a6402980c2031c0144061830a00a6142827b00c20a2432a8523101613442698243059200e4014815b01e6066425c84bb02460c547c781bd03d65072091c199097606dc0fc82bd0c1a4fac66584f104a604b206fd17b1e460a8c8dd406181e600a40ad8061050a134c0ea8199097612e40de82c901be490c18a40df8a4607ac91f4061850a037c26980bd04ae0a2413780610246259c556847f1591048e1648a828053037c0ca828509a20f3cb1681a127f21eac15085610afe0f44014940d05ca49fc06f827b04ae06e409190bf050605040c492651152079c0a58f7f03ae46ca0f3c13b03ae3d2425d8f7883af08141674123850a134409182531d72110479b4123850a1344091828d0282075c25d91a083af3d34220908083730a1426890230372094c7a18441205906e675784411d9506b676482771d89068614284d101be0a2409484d1079e168c3d584d30aaa215c1989034833b4054153919482b7037c14284d1033a49fc17287ab2c5a50340ca85b303423bec6f8829502b506861298eb108823c020cac289154106360ca818d053e0a5c77f419d850a13440798178832b44cc77d82a3228d063677b8253226d056e25d913e81bf0a14268815b01be07540eb927f02f33c0c89e829f2299056e14284d300c2134411d80f301e23ccc8dd829f051a461c8d084bb047e1622096c081033212ec0758141201e0a7c80e40eba0e20a7c82f40df8d0e031e13780c680c30b245428289158e037c137806081bf09ec167812d017a0d4406f8acd1056138c50b80e914e5037e06f82850a721dc4343827b0a460cec07580f31b4213442d4893d292605e442b931308c2066206fc12d0d0e009405e827b04ae2ccc5bb8c2704de046c5df898502d2321c5fa80ad815a037a096c025157209bc9518061817a09ec12b812d15de2b840308b40825b2b3c12b839d106a23a4a328a4881bf0a1429b827b0a460d8c075893c818f09ec14280eb072606541c840ad850a09ec0d0815b072100d683a829f20c50096144802504f6095c01a80ad2a4a0632056c14723d900d605e82c9015a282405680bd006a2864063827b059e20ac28e8a0e818f0d7c01240ad84f6095c096827b006a0b2454383290ed20474298814d004a0a1412b8a89059e29f429c823d2a62294446e880110f209bca8792131476299437d837903d20e2c18187a50aba20a201ac2c9006a))) (q (ReplayFast.packedGroup 6 0x16e0688025010603d401c804b281a4e0c7f482390416159406380c3127611340df83ed00b5020e068808306320282041c02501063bcc78c80e301a211ac7948693016634bc4cf8126816700940418ef31e3211ac794869301c6034406580d703ea079c06880e3010600947798f1908d63ca434980cb01ae3ad465d8cb9002622d4247849127f23b7c0ff80d30166066c5b440d7997632e4550829301ad032e235808301c60344012834903ce00947798f191e521a4c65d8cb901a2032c357812f0ba6049e77493f9045a0bc2041c083024e038c187815d01a204ac18b815d01c60c3c093812b004a11ac068834901961abc652816a8197068406593b4825711ac06882230256032c186422384460342093c30f02ba03440418253047e049c111d6771302088a093c0e3004a01dc00280d1097e049c2cc873b018649fa093c0e3004a01dc002846b01a244548e58e710d2611a4061926b024e2a8211fc08301c6034411f816b0633081493f431780ee267c1f8816b0ac20f52041c08301c60094187846b01a244247be91ad062e437c2ef91ab0b3e0c641ea96548633038c0128077000a057406891ab1caa0ee4274942702c6260218bc23f2caa00dc8a243138f8a0292187d19d051a46c2186c1f524fd0c1e5fc820a80ab25c402a42f9820a0aa2068c0d1239e460414b91b085ef2bc40a3839881a3454c0ec80d085e717040a242f19d6a3b7c4cb8f2485db260403f42eb86161632170c1210236284216fd06504d241e216ec081244e094c2c442db80ee065c23442d9a01e094c76142d5849e243c8f190fc82ab10440aa42cb90165a34b168198859343f487f827721f50abe157901c857f3b5476882971db105ee797817b1e150ace881826d21f9023603b808c855f4054136900a855b32a432b860d2ce50aae03880e7033a0fc4155801b0ca615cc8ee42ab8c9e49c46ca427381ce08e20f2c0e704e501a603481e51e0e09a478941e580d20a3414f916683c7089c41a40cb83ce1aa4103897a8047078c01181e48023032c00842a98a060042153d24300210a4e18e8010851f0d2c008428985be004207bc0f700210a161768010817302e400842819eea004213dc9b1002109ce7a9801082a7054c00842719aaa0042137c4c90021030e06180108287050c0084247848e0042132c31f0021096e8c880108223044400842338466004211fc23f0021096646c801084af33ec0084251995e0042126cd150021090e293801084830cec008423d9b16004211dc93f002108e6949801084632c5c0084229a71a0042113c9fb0021087e6d0801084371694008420b9ac60042103cd01002108166b0801083eb356400841f39a7e00420f6d417002107a6978801083cf14d400841d589a600420e9c4d1002106fe29b8010837b135c00841b98a7200420dac5570021068e2aa801083431484008419d9016006c7d8418b80220ed430589b0830b559c3ce417d85ba01e491c91ba82eb154c00841738022009421780d31ac64b742e08413028a4cac269875b07e20b0c697800b1aae33e40ed8fe91a2602c4a91850282df16dc078416d892621520b4c16902da3c8414b8f3082db0a8c14f91b882d34614786825322f1059e0088537075614843528f9d27a635620aec16d0021024e0498882829f0f942104149a4c600420a2c00d0c0904ee2ed88ab10d20aea099c35306e20e64ab1883709c65a02096cc2304a10416217853b02f903ee79b91c1051a4692026c1db03c60134a3c40f181f60ab2072c00d2451031e0638cb881570dbc055815c8197148420e841f0aae03b4280881c817b05047a540ad804a13ea053c23500a5025e2f182b4810b460c49191b280b711440df403d805e021a01ad0db22023f148c680351186087a006c00d010a453200bc01721f900d63468607045a16e4331400d8196070c0ec80850b3616642ca85fb0bf242fc01e80bd014e025c6ad87e5256a016c07885f90bf6166404281d90386032c2cd90bf017a00d4053859701ca00f42ca80971ab61f9495a805b0fda21241389015001a222a02dcf0521b2459402d93630159029e05e8035010a07642cc88cf014e3c14805814120b9029e05e83d9006a02142ca85fb0ac203c4053808f811e04ea053c085038602f446780f1006a166c0ec8599007a42fc06585970bf617e42bf8d5b04021fb4424800d078a137425c8105092e029a082cff11fbe2fbc81040f1817a00d42cd808503b242fc06585950b2e3c7478f8ec704020a9c24b800d031502f60ec85990bf60342034d16f1e3209c48c74035806a166c04290bf019607642cc803d0bf6165404b8d5b0fca4ad42fc806909b9025e05e917280d3128c0e181d9010a16642fd80971e223b9c03480ac812f128c2fd808503b216640e18083015a466201ac5fb0bf24dd42cc85951f3a17e42fd809d0072025c01a409d896a4daa04bc59b010a42fc06581d50b2a0ccc1a280090436019610082ce806b166c04281d90b3200f485f80cb038607542ca85fb0bf2053c0678473121e10dc04b88cf006a45cc032905c812f4384871868d1d1500d6467809d20e63b5404b8034813b0f6408285d701e2027424c814881e301947e491bd25f616e43f9904724ca3e0402a80472751019603282011bf2470a065c1d503b202142cc85fb0bf243f46eb91091bb2) (q (ReplayFast.packedGroup 6 0x5cc15f82ca81bf00d43ac803301fe04940c0821b204606b41414033806604a40ca803503aa06f409f942702ee1d6c06f4195837a07540198129027e509c0bb80350eb6065414f8084832b06540de81d5006604a40bb80350eb63cca0cac1bd03aa00cc094813f284e05dc01a875b031b0a5c042417783e203147d84173806a07540ca413f837a0754007800b2c4e0fc49e685610ad614247d8820b0fde06849308025027e0b6a094c12902cf06f401a875b018d04ae14a812a825300cc01a875b037a07f403e410d82824074151900a806700d43ad81bd03aa00e40258033021a46ec7358f23054645ec0cd885c821b00e406e808510ba066c66582531d11037614f810c810b3c3c1299186806700d43ad81bd03aa03cc437817d018a03b40e68aa1043a22941678033040207fc7c8404b806a06f43ad80c7024e01f201ac035009606f40ea8085055204a40b380dd0e0205cc91b40dd810a00d402580dc825310bc0df89b904750376154814904b6038c1834085837a012c042818c818b01c49e680e704150216076804b029200d203ec2c9055d00d603e817700fa06f4025818d037a075406e8d2f006a0bec042807d025205740d2802500e24f340f8819d0189069627a8c2502362cc20bbc0dd009606f40ea8176810b01f40de81d501ba012c042417785fa0632086c2971e650216159818c80fb06f40ea80dd038e00d606e81bd03aa0cfc0d18035067a59ec0b0810c806b06f406e81bf264a4b7cb468561119e075419f81a500f611a4288842b006a01f406c82730af101f60de80dd119e22ec0ea833f04864c94b468d2f009615842d5802502ee067448780c5176e2f2c5de8aa1091a05fc28d876b0a5e0b547e18e1721b2411c223403580fa06f406e88cf03aa34bc01281dd037a037446781d5067e07242bc968d033a34bc02580ed018a2a841618085087a00d2161c297006a462a03ec1bd01ba233c0ea807c84e71aac13e82ac825306f40ea80dd0252071e8f482c32686161a094c129037a04de83c8297210504a6025905481bb012c0de80dd05be04a43a780dd03aa071c0ae813704e60bec0594273837a012c0e28216826f1d3c0258136838f07540e381bd155205fc54e41c7823a05740de8a0f02fe283209bd13b094a44c2094c04b037a0abc02581bd059104068008ffd04d23ffa07fc181021d037602581bd042e07540ae80e7026e054408080ff034605d402581bd025203741644129834605d402581bd055e037606e94b908e1012e0de81c700960b9493f96490f5604a4065404b838e06f40258273018d04ae0958ed2852b0a54835825320cd0bd60878529200d012e0de81c705ea00947f4804b13121d3c0ba823b03ea479c06985c102ce1a1474f836885eb071c11c424d804a03d20e3c1c703aa06f442e824d0016509c01c819a849b07540de885d03420fc49e6856d0ac2082c3678cf4838f07540de885d038e4f340cb820a838f06f40e3800b24063fa43af41c783aa06f442e8d2f10de4fe445d854d0b9e002c9c19427049a1594ad4808f26861d2c0e3819b06821cf40588d3b05ea0c7a0e3c343067a071a190cec3052e3b2216fc2df20d90c7e294832b14c20424558431d83ce074c0da412b9db209dc76a40cb8256032c80b828d20390c6e0df846c819704ac065825320290c66225962c862f12ec178d677067e21742b0820b2706003c6b442c9859209a414b91a0855f45ec17891ba825f04bc15742bf82c2082a086c10d02720a6447140eb857e03ac151825320b90a56146829520e1031e18c80c7062e0a347994319a376466414a8f22862f09dc06342c9a2f608fe8b68277230d05ae0b58408802f009411f801681a3009416480d08407080c167430f804a18fc94142c9859209a414b9104861b129478842b380e20aca178c26d233101f6012807c85670094161829ba79a1aca149c057030607ae02b84dd0972043c0d18013119e07ac467858683d700942e28145062a00340e181eb247e196414d8794847f08fc134829f1ddd08fe776828d21f508ae0388dd3279901e626e80578122015c0e981bd047e004c204802500f23bd434c8f2280f301e434b86992376104c8cc914d00ba073c01790be80f3009488980250d2a448c20c90f92202070c2c5843d18b2434a017c02f1ab61f9c01e405780ae00948944057821e08fc02b8013004a40cc8e0915f0a5206b41d9807880af024402b8f37206605048434057a2be074c0ae813905a2038c04882e71e6e40cc7e990ed005a015c0ad822b1d2d08fe012959c835b0ba4294816b84be0b3a07dc69b19b5023e07d8f37011e0a7c8e0408f9d36023c0d6816b03ea0aa4025822d1fd24722116c2a9085e06849f5819a835b3a0471285990e7505ae8c5885d02d6023c1f581ad2d1a1eac93f902d028242020d6d27f239105ae0478f091e5a16641e785992cae07d2047cf3704a605ac116808f10ba3a6c0d6408f84a60f6474d84b1011e396c061408f8f560f3c2b0808e845b094c8d542238962030a0d6ce5b033707d4061804b270615942b0894082d7094c8b94045808a5022097c12f04ee0a5c804412fa02e09a4807412b835a3b1a093c41b0105035e8f091a704ee471a068c0250566442a065c29504ee3b1a063d1a104a63c5a059c2e114d9016e02d80d10107011417280ed0499) (ReplayFast.packedGroup 6 0x1360eb8f7704d23dea00bd1c1234a09a48c54015802e006c9c48411002a170403d810700f208a200bc01700364e242088015247e0ccc2e0807b0ede041c18e827102aa013411581ea809b49fc10b80ed0126040200bc01b2712104400a923f065a0cbc2e0807b015207cc08383150c0207640e781c3011e016c93f89af09ba0a4c39490bf05fe233c0328016802b006c9c481070b82051400a82a700ad005600a810700364e2400685c103b20514026841103ce057410f81f300361dbc012865b04b20f9403a8685225a184405b80cd032e038c81f92e500de0c0c94c8787069a01cc08b80bd20a206b4101902680e701cc50483a504fe01fa039caf105ee20d48f9880102b201cc167930f140501be0f380ba809b087c00a810700364e240e1800d0b8207640a2806f00ea4cfc0264075804a479467c406f882206fc10f81f3004a0fa42358461049a01bc342802703ee0e3c18a8787079a3042037c1bf02ba087c0f9801b004a196c9b880751302011c037905080eb15cc208801b1f5a02d4a5c801d092901be03a8073023a05ac108806f16c901d603992ab02d62a22026c411135d005600a81d1024500562e08107028a01340e98015119a4d5200ac1250b82041c0a28411009a074c0ae821f004a006c9c481f30cb600340ed801501ea02dc23280750492065c94c810f0f0e38fc878834d00e60e94955807f81ee056200ac1d301c6044c03f8015035244b200ac01526424d7409a4125882217040838145009a074c0ae81e7004a006c9c4876f031e07dc1b1861103b640fc092824d002a225c822813500fd04967e8904510a20962026c01b27120a9c01285c1020e051400d938900ae057409281d10b3606ec0cf804d05d9049600d93890b82041c0a28057004a048c0ae81f3021e453c03f90f1130206b481e90011d82103c02191348247006c9c4802501da04360af82ce820f00cc301805a81ff2aec50c857715a103de8f9883529c62a22017c02f218503be0098033004a1ad40be840881bf103418b40dd821e057407a8f3300a602840118077000a048c01b81df00a2233469680d9032207a49da40d980a60284011803703be019c06c8215041e0b8c9b0813881b3014c0508023006e058c91840d18346374a065cf57143102b63388b88814f292c51c81e11475006600c85fd0159006600c802501950066053803302a60064012929f014e0c14077865b0c2e057406880d901ba037c0998ab1143229841c18aba81bf2af45688ab308be298a06eca8714a229f422f8a7e81a30a2c18480cba53e095c2ce80f6814f029c2fe8033004a4a7c065859f029d032e01280ef02ba4a7c14080d901ba4bda053c1bf02ba009494f85fd0066081c06580d101da029a068c0d9004a0c3c077865b01a2037406f8ad11576041c50c40df861e0374068802501de196c94f86170026037c09980ff162206bc50740ff820e29fa06fc0250bfa56fc00980eb01be2a22075c51f154d037e1a9830f01ba0344012929f0c2e2af41708a1b04d614c43ee87df23ee21f43c086cb04ea08c206ec033004a17f4adf929f0d9a09bc99083d70745034601280ef0cb64a7c30b801301b229d453b813314c9032e06c8025253e03bc6548e6525ee1cf42ce8230817b3d0405e8eb48147469c8e3828d1e7901ee1b082a680c300cc119404b8066068411e8239047602dc32d8acb273e285201ad19923420a5c8b64033806a1d643a9875b037a075439f80330d0e01840258d2f014605a406580df00f603ac06882530546007c86c40d1831a3c8a03dc0350eb600cc06e86b3009601ec06840dd80c200d43ad81d5037a00cc02580a3067e03ac39f86871a5e1d4c0b480cb08d61d6406f802501b9037e2c2858302f6094c8bb40dd8b5e037406f801f8b5e176c96a801e81bf3b9c14b8ee281bb094c15190fd1f86436445788b08197018401a875b0196461a068c1d5037a012c1f88561006600d43ad93cd0d5603640b9816104fa545415640cb8066075401a875b037a012c05180dd006a1d6c8dd40a381e601c414d4061806a06f43ad80330196031c05181bd006a1d6c01980cb0eb21d4c0ea82f101a2217407f825302ea043403080de821b353c6ba40ff9a5e03fc0df885d1996037a07fccc3193e329c64d8ca3198e06c440340df8342066c45a94270632035e007800b0a5903460de81d5114215849a183f0814706f401a875b0066032c0ea80a3009e509c355816726864f32065c0f303fa1ad2051c0350eb606f40ea80a3019635246a381a310ba04340cd40a3806600d43ad80a3004a1ad2051c1bd284e035c06880a309e232ca068ccb5028235c2051c1bd284e035c005800f2c5a49ac18c80350ea61d6c0ea80a30876034429680c281af00d40ea82ea81a3035c09581410619028e1888034806700d43ac875b037a0754019876f0822126c05180ff066603440a194270b3e4b1408680df06161634913410da84e002c007859f258a0c6406581750a5a22d206fc0350eb203fc092818104361d6c0de812902ba094c0b9858881a300d43ac803301fe028c092818104361d6c0de81d501be043409f812f035a034209fc1f1018a202a086c10d064204a60d680251de90436040829f04a60b640d6802521fd037e01a80330eb203fc05181250eb606f40ea80df010204340cc80eb067e)))) (q (q (ReplayFast.packedGroup 6 0x439485f91130eda45ea013c269009a42e200fc00301ce001c02d807d0066039417993b0800f020c001c05b0072000c2eb80c7000e007c7918ccb052e3c3c01381a3011a503412640279996175c01380c6803f00cc2eb80390546094c8bd8e6b003e00ea013c0330072007e11184dc800f000c2eb80c700b600042b080070546094c8bd88a105b9001e2eb80c70b9e174c2e580391e46332c79c8eeb1e7a0a5c3478f0f000e3cec2c18741003d001e2b0856d0066529c37784dd079e1044153844b27d5000e00080271e6600fc02d80f7004e3ccc0228f2300b6011c78b8ccb007202e402d8033004e3c8c7998145008a011c78b809d009e1a9479c8ebb08e6165431086b7086e1aa477a822f09723cf42da93190c2e49fc7878687199a33240008013049a027c001817f000e3b8402481fb00a9012644b8587023e2902003c04925c1000e117805f057602fc433886510da21a40018007012a49943e488b9101a0304331826304c2046c0ab855b01260d4414881890419013e0138f33008a3c8c02d80471e2e332c01c80d100b6009c799803300c60512023c3d924fe060a022c0271e66016c6658f23007201140c180438b32010a022c05b0066009c7998145199600e4022809d009d00fe2e385c50b863bac78b80a305ae1294045402780b6009c8dd803f269a489a022c1a100661714022809d011a4de201fc05b0066085c03a86870b8a02747358039009e489c0bc81a3011a033c7e68473238610dc0129113038643942dc92d3208e07ec0238f84804f016c0008027007e085c01985c5013a01d414f8e330072013c0a0901302f2068c04680cf08e63f148c6843700a6018e01286b080a71a1c35481c32202436c96985b9208e07ec7bb8047808e02d2027c5c503420aa421786a5020a26e201fc28d00b600e4000859924fe00fc7268043806608ec06182f300de160201fd27f028200cc04e807503424d3401c8d5d008a00fc3548042808b00cc03a81a10d4a010e9e993b4804f0a7c042802700771eac16e402780b600cc26e8e89018e00e41114001a0f2009c000906500d641fa013c0270002419401d908304a609dc76e906d008a41fa01dc0270002010c832402780024194013803b0b32013c836828d20fe4b1476e404f8076009c00090651afe36042e2907f0066223402786a50459013e01d85c5000241940138d811afe212c83f8033013a2234844803f0d52072c04793d32096061c7a7403f83421ac4a13844b01ae06ca01dc027034210e400090651afe3604841825304ee3b74836907f26624d5c115908b211a42242c187410b6a1a3c09d40278002419403582048023018c0784001802200040d0803b077235fc14f82df20fe3b742e28033018a0be40a240118002068421c803b077235fc6c080111dba00c401f841320da013c84485c1037e0aa421780c30b2a479c013810b0d82423484585bb0b1e360c9a282b4809f0174000843902dd00fe102800080230004008803b8002013c01f803a809f0ee40a4403f80ce420a01dc001009e00fc8418585026e35fc6c08439054a219c91e82b500763f9ca9580c2809f04dc8418edd009e00c421c92ad0bc60a92000c04f004a414c000805b01da3d3c029841701f6420a029c04f00020792027c001004a414c76e8031053e0ee4029875122a6073c8258ca10b263d3c0718f9b18be056a021c001037e06d469a8599009e07a2000c00100863b74129829f210649fc83240438002010c0229065026e026c07981d120a6412c03f80ed1e9d01fe21f81ff05760c4c4334043a0da0b7c13b8d352105000603590650086107c20a908320da019c000843f1e9e0094829847501c23e6a021c06b20ca010c209908300fe019e34d806680ff161476e8031058a21b443587c3115a1fdc1698f9b0b5a11ac844404380d6019c0cc8edd20da01748328043046e421c8448601002a01fa04dc09b00cd013e0278750813706fc34386990d26421c84482190b824e24208806106ca04540a281b5211a107c03584131dba4194836803101f101ae20d8edd00d63f9c016840d20da106484185b11cfe41e2035d079081a41b420c9083009e01ac21c840d20da017420c90830b6203c483c406b919a0f5c825859f1c821a548434067804a414a011c03300b602443018022805302443008023044200a4012959d0b421acc3d686170012019c46683c908a61cd4112809b02ea01aca21810680470094011412580660912011c05300460282089c1e703a6081a086c54b1411022e04593508197044c1a98a17024a284204cc10d1422286c0928371027a026406586cb036e281206dca1b01b60322091c245024504963828f348247004c5048a19024a283c09183712435049602d80ad1435048e50b81138066006402d410d828e07b42ba4107826222d207ac0f5019904062a8827a81fb016c07bc03309b90166418805881eb2ae44f4921b1575033653f8a89150a130c50440bd873a482459b40bb8472068487340a982a20592049c34f01260a84a71883523e602a40e98883021e07bc05d80b71cc22a9a05dc081004a03d4a069023053e404a054c36f0126016c13f8aa6812729ec1a78f57153901fe0df91e704260662034c42300d101e6828803721e101d62e2814480e703f4a9592e5008e0522037c033091e1372032c21d0219) (q (ReplayFast.packedGroup 6 0x3434380050c2e05740148a19007607ec0058e3b1576074c0488300807700b40ae80050c2e003400480030052286421c8025059e02c401f883523e659f455d81d3007644247b380a50f8a219c166403b800a185c0068009005a00a401d403f873a00ee12e9437149500a60ae8b37029602f447382cf04ba20fc4e3943714050026016800d00060684009815d00120c7407a803506a63d5c014403582ba2b3450c84c315a100260198003004a024401192330c0600240878d2d01420b3ca6b825f00f1002605880330006009400286170012057404880230c061c4408780a101ba01dc06c96550d364142018c15d142d00b60d08687000600b409280050c8e057418e803102ea00d40c581390166000201ac01b005a051c0ae89e9073228440f18abc8063006c009802502d64472016c0050c8e003400fc01b005a00cc00f402d8036051c0168f5702ba285c251814702ba036a016c4a302ba06e40c581390e620002006c15d001a00b400d8a0f00160b3a016c00d02ba00ec5074011804a001430b80090ee6123c061400d82ba283c006836f00062aa455881d3043e09fc559400d82ba283c1a98003000a185c55489c7106a20dc8f991f70efe138c1d48dc6800b000c009803502ba00b40198057054e074c0d08025081200f40028a0914fe2a142468ce9019a05f45328419001a0402002c035005a00cc009800303a610240038439004a05f420c8413263a1164002816b01c6440477a91071f7e00c4008403d802605745078a7d155200ee6fe8ab0805b00b401e803b155100f6009802d14fa00d4556815d141e002c08882ce805b00ec01640238622008a01dc1a100064ed40718dc88073000c13f8aca806f421400d8146805b00b401a815d006e28540648111003f007c1674037805a000c15483c7079200d408882cf050a00e401b811d156e078c58d4039805a000c15483c7079200d4009815d050a00dc299957d0fbe47cc43e88351636102455b848d0d46012a01bcacb00162af2016c00305520f1c0d0801302ba009450481bf085e4ed40718dc908e61bcc086865b07d24aac054878b005a2a2201ac2a9004a1ad4001840f017500b60d0816d050d00ae32a876f015e144200fc02504be1a1c0fd815d003e002c5068627222e091432a402981b6285a005c5310015007e0ae825f06a2128c012801f027226049538ff9021243c47c983031409007e12f8003004a007c0489050803f097c0128ddb1bba01cc061400b823a02aa002c005000e3c8a002c029000a02048cc802b005a0b448378037003e5a4c00590de805b0204015800520de057400181392642044c81e402b82ba00ac0148005005a4662005c05d0016000a016c0030832074c02e800122f6070c09c803121ca0b44005402b8006074c014800523320174040819902ba000409c802d05a20b9c7c290e50056002a016c003046a074c0774029800a02048cc8029033201a4000800303a605744c08139254e0b4402e8003200244cc01680870f7a1eec91e91ff26a243540dd90bf006a164c08482c08053008c0098003004a00e48a284190a8600a420440398006074c8a24005800a453201ac031000642fc01e85931d31002e85e9350800b0014b49802d0015007e0e780a0801743ac81140058006466402e80870f76020400580050142070c86f400ba56a47fc2df801e800b05048cc90230006017404387bd24ca043c00182a1057a0ae485f88ff0312164c2c891b7083245da001c00700b6002c0018005020500be003824c8007233c001400b800e085c002c00b000a001c063400b80b6037c0014005a7a649fc0fa93d3004a3fa4005800500b6068c01984dd063200e425b8002804f06ac543401180220b342ac8096800f001c048805a803f007c9b440078122000c0178027007609a41dc80350772001a01dc027000600bc01d8127047d00ee001802f00da00e401d82ef008634d201dc003005e009c003c1d9000d009e013812722f5009e0018027005f00cc0d34027a33209b48dd81d92299005e05080690b32016c0128f2b2362467488e805d046e475c01391d3005e014400b402f804a4474795802f00b5009e352822908220684938401f82420ac200bc1e90451001e8a182692279000e00180e7000603b4001801700e2016c9ab8033004a00e400281a3002608ac07e93eb000e1acc35885c50b2a10dc31081c503b2022414e824f0f520bec087807b004d001e001801700b600cc03a801f039a4564003914d052e44f200fc01700b600cc01c800300e2009400281a301fa4fac00f803b0606099c21b80888077000c00b8071004a001401c805b034608ac0e087a9049e00cc03a803b02fa291a01dc025002e016c0d1800300e2001401c822b0382093c3d4800700764984155403b807201c4012800500b6068c07e93eb0c1a004c01983150ac207e4013c0a71491007e00b805b006601d4001802501fa01c40028039034608ac0ee85d3003e1594013925900ca167401d854305e900eeb36812c804f000c01c801700e20094002805b03464fac019807503ba10dc04485d326ae151c14c8267058e0354032401f800600e400b8071004a001402d81a302ea08ac9bc82ab00c9005e07e80070006005c01a81d92285005e003800300fa03b4073801f08e21a940e281d1002e009410e80271f9a) (ReplayFast.packedGroup 5 0x196c12a8a42805300740048007001a00a455d8f572cfa051c8f98835007d00a6003801f803a00140ae801f106a20dc8f991f7212a178200fc9c700110076004801300062a0c1b7801d158e10240e9801f043e2b2490d8aac803f000c009801d0812074c541800906de00e200ec0131506007c52e8029159600741328ac91cb22ab200ec0131506007c52e834f003900a600f8a5d00262a0c0048021156e0e0c556401f803e004c541803300120dbc0108038803f004c541818115920d4c00ec0091eae2ada008c01302ba0084853805902720002003c00303a60f940038016801f00240088002801b06e4002815d0822006c0308171001a04e400782a703f2182c0c2400f800e004c08783150b0d00360038003043e090400d8411037200141da838b002a064c02b818b0b3e0664235802f08c200ac00e800f016900260ae800d142a002416780131412007c12f80252239007e00482cf00260574504800d142a097c0028a0d0c4e283c28d8003004a00cc0e98a17142212340a5839d2252286441b819d003e21c42b1849d03f22812006c01302ba28245078003015a00640918a1703a60262004c01302ba28245078003003628640048a15015a048c0148a1a8013057400d8a19002628242ba8005141a36cc473883f128633cc50388c114050016004800500260574504800d0c8e18d453e802d14fe09140198a8509860adc544827b14c900461be8246801b004c004815d1412000c0188a85001a02b4544837d2a4a091c53f400d8012004c018800d000a000c54180350076074c01e80410b3a004437740418006074c0028025223608248d7869b0d2647348ea860b008100f600982e9021e1964814403b8012004c53e8009002629fc0ae8a09001a2a1c002861729d6123414488dc806b00240098031150a057450481a100062a24a92831d14fd00c6006800900262a1c0028617034200cc11e8a8900622374a758a7c8063004c004815d044e2822006c00900262a1c0068a7d0db6008c528400d8012004c0134009801a00140048641000600640568617005a00f401a86d3007600c201ac035157500ee59b86d311ba252455c402d8226000a006c00500060024056864102ba00340918a0f14362864014c1d30195003600286170006002405680190c8219140a3801302ba0dbc0068acd15622b44261824701e9003670492ba801300240ae8a1506de004c0018aad0052102456381d324362b240068038805300240ae8a1506de001430b81a1000600cc11e8acb0052091c55b4029acfa0e0c3ee8a5d23ee060459b8ac8801b001432080130006094410f81d3081100260018009005a))) (q (ReplayFast.packedGroup 4 0x4c0ae8025048e03d452c807b0bce3faa002c00300020064056800515462b3c557800b001e2ae2005c51b001214cc3b58007029a59f408e848d0fbe1f8c95584f310fa196c21584a907b20c6a003c00300020064056800900262a245429525001e29fa000c0050026002c53d801d00120574001800115120df41238a7f021a09e4a9294c7255625fc3ee8a8514ca196c51d91f7006609141c380d3150e494c44c82ce8003002c0088005002629ec00e800902ba001c53f810d001a14c4543851f0c4629f401380010ef204e446e8e9f10f2236a005c01d001200141b780150016008400b801b154e03ac311882d0046298a00dc00f0015005e00a800b04ca00840078ad08017005400e8009003e005c00582cf003600a41a7802314c100a600e8009002e002c167801b0a62007c00a8029214e03a453a40298012005cb3e87e111e6007400582cf003614c400f815d15a203fc12589d50cb648ac5254017803e0054019824515750056003801f003a00a4004801513420b3c00d8acd15a254940038aba802b00a441a802b002a000c0e981e700122b440a98d2a802b005400181d307ca4acc0738016802b000c0e98005002a0244ae1402b801220d48f9967d11d20074014815d04d62ae42998cad2afa3984a1f946328ca29b408b80b70df6) (q (ReplayFast.packedGroup 1 0xc00080ad00162aa40078ab28017001c004836f00060004056921b00162b441478abc8017001c00480010d0e0464004800706de000c0008019015a) (ReplayFast.packedGroup 0 0x1c0018001015a0024002800b1eae549401b400b800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39518 : (runProg 6 (evenMask 217) (s39518,get4 s39518 0) p39518).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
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
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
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
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [12] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [12] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 51] [12] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h14 h28 h44 h64 h72 h76 h78 h80 h84 h103 h104 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s39518 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3536,(R (R Z7240 u28 28) u104 104),(R u1 Z3 1)⟩,⟨Z1108,(R (R Z5058 u14 14) u78 78),Z1108,Z1108⟩,⟨Z1830,Z5653,Z1830,Z1830⟩,⟨(R u84 Z2673 84),(R Z6512 u28 28),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z141,Z3724,Z7383,Z141⟩,⟨Z1242,(R (R Z5143 u14 14) u78 78),Z1242,Z1242⟩,⟨(R Z2051 u39 39),Z5857,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u103 Z2832 103),Z6656,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4132 u14 14) u78 78),(R (R Z7651 u64 64) u128 128),(R u65 Z447 65)⟩,⟨Z1440,Z5248,Z1440,Z1440⟩,⟨(R u109 Z2319 109),Z6102,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3003,(R Z6834 u28 28),Z3003,Z3003⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4356,(R (R (R Z7753 u44 44) u64 64) u128 128),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1581 93),Z5508,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2523 49),(R (R Z6292 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3183,(R Z7011 u104 104),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3574,(R Z7270 u104 104),(R u65 Z30 65)⟩,⟨Z1146,(R (R Z5090 u14 14) u78 78),Z1146,Z1146⟩,⟨(R Z1865 u104 104),Z5679,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2747,Z6546,Z2747,Z2747⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3771,Z7503,(R (R Z269 u8 8) u14 14)⟩,⟨Z1307,(R (R Z5161 u14 14) u78 78),Z1307,Z1307⟩,⟨(R Z2162 u44 44),Z5974,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R Z2865 u64 64),Z6692,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4155 u14 14) u78 78),Z7674,(R u12 Z522 12)⟩,⟨(R u29 Z1473 29),Z5276,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2357 109),Z6156,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3034,(R Z6861 u104 104),Z3034,Z3034⟩⟩,⟨⟨Z936,Z4416,(R (R Z7786 u64 64) u128 128),Z936⟩,⟨(R u80 Z1638 80),Z5541,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2555 113),Z6404,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R Z3260 u128 128),(R Z7084 u28 28),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3620,Z7311,(R u65 Z63 65)⟩,⟨Z1180,(R (R (R Z5108 u14 14) u78 78) u106 106),Z1180,Z1180⟩,⟨Z1940,(R Z5735 u106 106),Z1940,Z1940⟩,⟨Z2774,Z6582,Z2774,Z2774⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z3823,(R Z7546 u44 44),(R (R Z324 u8 8) u39 39)⟩,⟨Z1351,(R (R Z5184 u14 14) u78 78),Z1351,Z1351⟩,⟨Z2233,Z6014,Z2233,Z2233⟩,⟨(R u113 Z2927 113),(R Z6753 u28 28),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4179 u14 14) u78 78),(R (R Z7698 u28 28) u44 44),(R u12 Z567 12)⟩,⟨(R u93 Z1494 93),Z5311,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6197,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3054,(R Z6910 u44 44),Z3054,Z3054⟩⟩,⟨⟨(R u84 Z1023 84),Z4514,(R (R (R Z7811 u64 64) u104 104) u128 128),(R u84 Z1023 84)⟩,⟨Z1735,Z5575,Z1735,Z1735⟩,⟨(R u113 Z2602 113),Z6440,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3357,(R (R Z7120 u28 28) u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3675,Z7357,(R u1 Z100 1)⟩,⟨(R (R Z1224 u8 8) u20 20),(R (R Z5125 u14 14) u78 78),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R u103 Z2015 103),Z5780,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2802,(R Z6618 u104 104),Z2802,Z2802⟩⟩,⟨⟨(R u72 Z380 72),Z3875,(R Z7607 u104 104),(R u72 Z380 72)⟩,⟨(R Z1385 u28 28),Z5219,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R (R Z2294 u76 76) u106 106),Z6064,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z2973,(R (R Z6805 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨(R u80 Z755 80),Z4232,(R (R (R Z7729 u28 28) u64 64) u128 128),(R u80 Z755 80)⟩,⟨(R u93 Z1531 93),Z5455,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2506 113),Z6238,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3101 u128 128),(R (R Z6970 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u84 Z1039 84),Z4600,(R (R Z7842 u64 64) u128 128),(R u84 Z1039 84)⟩,⟨Z1789,Z5606,Z1789,Z1789⟩,⟨(R Z2653 u20 20),Z6474,(R Z2653 u20 20),(R Z2653 u20 20)⟩,⟨Z3465,(R Z7181 u44 44),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3546,Z7248,(R u1 Z18 1)⟩,⟨Z1117,(R (R Z5062 u14 14) u78 78),Z1117,Z1117⟩,⟨(R Z1839 u44 44),Z5659,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2705,(R Z6524 u28 28),Z2705,Z2705⟩⟩,⟨⟨(R u84 (R u72 Z173 72) 84),Z3738,(R (R Z7394 u64 64) u128 128),(R u84 (R u72 Z173 72) 84)⟩,⟨(R u84 (R u72 Z1246 72) 84),(R (R Z5147 u14 14) u78 78),(R u84 (R u72 Z1246 72) 84),(R u84 (R u72 Z1246 72) 84)⟩,⟨(R (R Z2055 u8 8) u39 39),Z5864,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2841,(R (R Z6670 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z4138 u14 14) u78 78),(R (R Z7660 u44 44) u104 104),(R u12 Z475 12)⟩,⟨Z1446,Z5254,Z1446,Z1446⟩,⟨(R u109 Z2323 109),Z6122,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3009,Z6843,Z3009,Z3009⟩⟩,⟨⟨(R Z907 u20 20),Z4374,Z7761,(R Z907 u20 20)⟩,⟨(R u93 Z1591 93),Z5522,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2527 49),Z6362,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3207 u128 128),(R Z7017 u44 44),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3589,(R Z7275 u44 44),Z35⟩,⟨Z1151,(R (R (R Z5095 u14 14) u78 78) u106 106),Z1151,Z1151⟩,⟨(R Z1870 u104 104),Z5696,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2752,Z6556,Z2752,Z2752⟩⟩,⟨⟨(R u72 Z276 72),Z3794,(R (R Z7511 u64 64) u128 128),(R u72 Z276 72)⟩,⟨(R Z1328 u28 28),(R (R (R Z5172 u14 14) u78 78) u106 106),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R Z2211 u44 44),Z5982,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2879,(R (R Z6706 u64 64) u128 128),Z2879,Z2879⟩⟩,⟨⟨Z551,(R (R (R Z4164 u14 14) u78 78) u106 106),(R (R Z7681 u64 64) u128 128),Z551⟩,⟨(R u29 Z1477 29),Z5284,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2383 45),(R (R Z6168 u64 64) u128 128),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3041,(R Z6865 u44 44),Z3041,Z3041⟩⟩,⟨⟨(R u84 Z967 84),(R Z4442 u106 106),(R (R Z7797 u44 44) u104 104),(R u84 Z967 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5550,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2574,Z6412,Z2574,Z2574⟩,⟨Z3319,Z7089,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3639,Z7318,(R u65 Z67 65)⟩,⟨Z1193,(R (R Z5112 u14 14) u78 78),Z1193,Z1193⟩,⟨Z1948,Z5742,Z1948,Z1948⟩,⟨Z2778,Z6594,Z2778,Z2778⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z3830,Z7559,(R u103 (R u72 Z330 72) 103)⟩,⟨Z1356,(R (R Z5188 u14 14) u78 78),Z1356,Z1356⟩,⟨Z2238,(R (R Z6025 u64 64) u128 128),Z2238,Z2238⟩,⟨Z2942,Z6758,Z2942,Z2942⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R Z4184 u14 14) u78 78),(R (R Z7707 u28 28) u104 104),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R u93 Z1498 93),Z5426,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z6204 u104 104),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3080,(R Z6924 u104 104),Z3080,Z3080⟩⟩,⟨⟨(R u84 Z1027 84),Z4542,(R Z7818 u44 44),(R u84 Z1027 84)⟩,⟨Z1751,Z5582,Z1751,Z1751⟩,⟨(R u113 Z2612 113),(R (R Z6448 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3382,(R Z7147 u104 104),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3691,(R Z7363 u44 44),(R u1 Z104 1)⟩,⟨(R u72 Z1230 72),(R (R Z5129 u14 14) u78 78),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u103 Z2021 103),Z5788,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2817,(R (R (R Z6625 u64 64) u104 104) u128 128),Z2817,Z2817⟩⟩,⟨⟨(R u72 Z385 72),Z3880,(R (R (R Z7617 u44 44) u64 64) u128 128),(R u72 Z385 72)⟩,⟨Z1395,(R Z5228 u106 106),Z1395,Z1395⟩,⟨(R u45 Z2301 45),(R Z6072 u104 104),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2985,(R Z6811 u44 44),Z2985,Z2985⟩⟩,⟨⟨Z776,Z4250,Z7738,Z776⟩,⟨Z1553,Z5460,Z1553,Z1553⟩,⟨(R u113 Z2510 113),Z6254,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6981 u64 64) u128 128),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4651 u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z1798 103),Z5615,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u84 Z2661 84),Z6488,(R u84 Z2661 84),(R u84 Z2661 84)⟩,⟨Z3491,Z7202,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3557,Z7255,(R u65 Z22 65)⟩,⟨Z1131,(R (R Z5067 u14 14) u78 78),Z1131,Z1131⟩,⟨Z1848,Z5666,Z1848,Z1848⟩,⟨(R u113 Z2719 113),Z6533,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u84 (R u72 Z186 72) 84),Z3758,(R Z7490 u28 28),(R u84 (R u72 Z186 72) 84)⟩,⟨Z1278,(R (R Z5152 u14 14) u78 78),Z1278,Z1278⟩,⟨(R u109 Z2122 109),Z5870,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2847,Z6680,Z2847,Z2847⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4143 u14 14) u78 78),(R Z7664 u104 104),(R (R Z509 u76 76) u106 106)⟩,⟨(R u84 Z1454 84),Z5262,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u109 Z2328 109),Z6134,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3023,(R Z6848 u104 104),Z3023,Z3023⟩⟩,⟨⟨(R u84 Z922 84),Z4382,(R Z7770 u104 104),(R u84 Z922 84)⟩,⟨(R u93 Z1595 93),Z5527,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2531 49),Z6378,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R Z3232 u64 64),(R (R Z7030 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3596,Z7285,(R u1 Z39 1)⟩,⟨Z1160,(R (R Z5099 u14 14) u78 78),Z1160,Z1160⟩,⟨(R u109 Z1905 109),Z5704,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2763,Z6564,Z2763,Z2763⟩⟩,⟨⟨(R u72 Z289 72),Z3801,(R Z7517 u28 28),(R u72 Z289 72)⟩,⟨Z1337,(R (R (R Z5176 u14 14) u78 78) u106 106),Z1337,Z1337⟩,⟨Z2217,Z5994,Z2217,Z2217⟩,⟨(R (R Z2890 u104 104) u128 128),(R Z6720 u28 28),(R (R Z2890 u104 104) u128 128),(R (R Z2890 u104 104) u128 128)⟩⟩,⟨⟨Z557,(R (R Z4168 u14 14) u78 78),(R Z7688 u28 28),Z557⟩,⟨(R u93 Z1486 93),Z5299,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2395 45),Z6184,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3045,Z6872,Z3045,Z3045⟩⟩,⟨⟨Z979,Z4470,(R (R (R (R Z7802 u44 44) u64 64) u104 104) u128 128),Z979⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5558,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2578 49),(R Z6420 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3331,Z7093,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3645,(R Z7336 u44 44),(R u65 Z71 65)⟩,⟨Z1198,(R (R Z5116 u14 14) u78 78),Z1198,Z1198⟩,⟨Z1968,Z5749,Z1968,Z1968⟩,⟨Z2782,(R (R Z6600 u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z3859,(R Z7571 u44 44),(R u103 (R u72 Z335 72) 103)⟩,⟨Z1360,(R (R Z5192 u14 14) u78 78),Z1360,Z1360⟩,⟨Z2273,Z6030,Z2273,Z2273⟩,⟨Z2952,Z6769,Z2952,Z2952⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4198,(R (R Z7714 u28 28) u44 44),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1502 29),(R Z5436 u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z6214,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3087,Z6946,Z3087,Z3087⟩⟩,⟨⟨(R u84 Z1031 84),(R Z4564 u106 106),(R Z7825 u44 44),(R u84 Z1031 84)⟩,⟨(R Z1760 u106 106),Z5588,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2616 113),Z6456,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3432,Z7165,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3708,(R Z7371 u104 104),(R u65 Z118 65)⟩,⟨(R u84 Z1234 84),(R (R Z5134 u14 14) u78 78),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R (R u103 Z2026 103) u104 104),Z5815,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u103 Z2821 103),(R Z6632 u44 44),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u80 (R u72 Z393 72) 80),Z3884,(R (R Z7636 u28 28) u44 44),(R u80 (R u72 Z393 72) 80)⟩,⟨Z1403,Z5234,Z1403,Z1403⟩,⟨(R u45 Z2310 45),Z6086,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2994,(R Z6821 u104 104),Z2994,Z2994⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z4316,(R Z7742 u104 104),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u29 Z1557 29),Z5472,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2514 113),(R Z6264 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6987 u28 28),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4666 u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1815,(R Z5636 u106 106),Z1815,Z1815⟩,⟨Z2665,(R Z6496 u28 28),Z2665,Z2665⟩,⟨Z3498,(R Z7219 u104 104),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3566,(R (R Z7264 u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z1142,(R (R Z5071 u14 14) u78 78),Z1142,Z1142⟩,⟨Z1858,Z5671,Z1858,Z1858⟩,⟨Z2737,(R Z6538 u104 104),Z2737,Z2737⟩⟩,⟨⟨(R u65 Z226 65),Z3762,Z7495,(R u65 Z226 65)⟩,⟨(R u93 Z1292 93),(R (R Z5156 u14 14) u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2157 u44 44),Z5958,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2856,Z6684,Z2856,Z2856⟩⟩,⟨⟨(R u12 Z517 12),(R (R Z4150 u14 14) u78 78),(R Z7669 u44 44),(R u12 Z517 12)⟩,⟨(R u29 Z1469 29),Z5272,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2332 45),(R Z6142 u44 44),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3030,(R (R Z6856 u44 44) u104 104),Z3030,Z3030⟩⟩,⟨⟨Z926,(R Z4395 u106 106),(R (R (R Z7775 u64 64) u104 104) u128 128),Z926⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5535 u106 106),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2551 113),Z6394,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3237,(R Z7061 u44 44),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3616,Z7307,(R u1 Z43 1)⟩,⟨Z1170,(R (R Z5103 u14 14) u78 78),Z1170,Z1170⟩,⟨Z1924,Z5716,Z1924,Z1924⟩,⟨Z2770,(R Z6572 u104 104),Z2770,Z2770⟩⟩,⟨⟨Z314,Z3818,(R (R Z7530 u64 64) u128 128),Z314⟩,⟨Z1347,(R (R Z5180 u14 14) u78 78),Z1347,Z1347⟩,⟨Z2223,(R Z6002 u44 44),Z2223,Z2223⟩,⟨(R u49 Z2895 49),(R (R Z6730 u64 64) u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4174 u14 14) u78 78),(R Z7692 u28 28),(R Z561 u76 76)⟩,⟨(R u93 Z1490 93),Z5303,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2411 109),(R Z6189 u28 28),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3049,(R (R Z6880 u64 64) u128 128),Z3049,Z3049⟩⟩,⟨⟨(R u84 Z1018 84),(R Z4487 u106 106),(R Z7806 u104 104),(R u84 Z1018 84)⟩,⟨Z1712,(R Z5569 u106 106),Z1712,Z1712⟩,⟨(R u49 Z2588 49),Z6430,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3341,(R Z7107 u28 28),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3656,(R (R Z7346 u28 28) u44 44),(R u1 Z90 1)⟩,⟨Z1203,(R (R Z5121 u14 14) u78 78),Z1203,Z1203⟩,⟨(R Z1973 u104 104),Z5759,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2786,(R Z6610 u104 104),Z2786,Z2786⟩⟩,⟨⟨Z343,Z3866,(R Z7589 u104 104),Z343⟩,⟨(R Z1381 u28 28),Z5212,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R (R Z2290 u76 76) u106 106),Z6050,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z2962,Z6773,Z2962,Z2962⟩⟩,⟨⟨(R Z745 u16 16),Z4212,(R (R (R Z7722 u28 28) u64 64) u128 128),(R Z745 u16 16)⟩,⟨(R u29 Z1509 29),Z5443,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2490 49),Z6226,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3094,Z6950,Z3094,Z3094⟩⟩,⟨⟨(R u84 Z1035 84),Z4580,(R (R (R Z7832 u44 44) u64 64) u128 128),(R u84 Z1035 84)⟩,⟨Z1765,Z5598,Z1765,Z1765⟩,⟨Z2645,(R Z6464 u104 104),Z2645,Z2645⟩,⟨Z3439,Z7176,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3716,(R (R (R Z7376 u64 64) u104 104) u128 128),(R u65 Z128 65)⟩,⟨(R u84 Z1238 84),(R (R Z5138 u14 14) u78 78),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2041,(R Z5845 u106 106),Z2041,Z2041⟩,⟨Z2828,(R (R (R Z6650 u44 44) u64 64) u128 128),Z2828,Z2828⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4123 u14 14) u78 78),(R (R (R Z7642 u28 28) u64 64) u128 128),(R u1 Z420 1)⟩,⟨Z1409,Z5242,Z1409,Z1409⟩,⟨(R u109 Z2315 109),Z6094,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z2998 u106 106),(R Z6830 u28 28),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4332,(R Z7746 u104 104),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1567 29),Z5498,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2518 113),Z6278,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3179 u64 64),(R Z7001 u104 104),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z1091,Z4692,Z1091,Z1091⟩,⟨Z1822,Z5645,Z1822,Z1822⟩,⟨(R u84 Z2669 84),(R (R Z6504 u28 28) u104 104),(R u84 Z2669 84),(R u84 Z2669 84)⟩,⟨Z3506,(R Z7231 u44 44),Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3538,(R (R Z7241 u28 28) u44 44),(R u1 Z4 1)⟩,⟨Z1111,(R (R Z5059 u14 14) u78 78),Z1111,Z1111⟩,⟨Z1831,Z5654,Z1831,Z1831⟩,⟨(R u84 Z2674 84),(R Z6514 u28 28),(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R u12 Z150 12),Z3733,(R (R Z7387 u64 64) u128 128),(R u12 Z150 12)⟩,⟨(R u72 Z1243 72),(R (R Z5144 u14 14) u78 78),(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R (R Z2052 u8 8) u39 39),Z5858,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u103 Z2833 103),Z6658,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z455,(R (R Z4134 u14 14) u78 78),(R Z7652 u104 104),Z455⟩,⟨(R u84 Z1441 84),Z5249,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2320 109),Z6106,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3004,(R (R (R Z6838 u28 28) u64 64) u128 128),Z3004,Z3004⟩⟩,⟨⟨Z883,Z4358,Z7754,Z883⟩,⟨(R u93 Z1582 93),Z5511,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2524 49),Z6350,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3201,(R Z7012 u104 104),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3575,(R (R (R Z7271 u64 64) u104 104) u128 128),(R u65 Z31 65)⟩,⟨Z1147,(R (R Z5091 u14 14) u78 78),Z1147,Z1147⟩,⟨(R Z1866 u104 104),Z5693,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2748,Z6550,Z2748,Z2748⟩⟩,⟨⟨(R Z270 u8 8),Z3773,(R Z7505 u44 44),(R Z270 u8 8)⟩,⟨Z1315,(R (R Z5162 u14 14) u78 78),Z1315,Z1315⟩,⟨Z2189,Z5976,Z2189,Z2189⟩,⟨(R Z2866 u64 64),Z6694,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z524,(R (R Z4156 u14 14) u78 78),(R (R Z7677 u64 64) u128 128),Z524⟩,⟨(R u29 Z1474 29),Z5279,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2358 109),Z6162,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3035,(R (R (R Z6862 u64 64) u104 104) u128 128),Z3035,Z3035⟩⟩,⟨⟨(R Z957 u20 20),Z4418,Z7789,(R Z957 u20 20)⟩,⟨(R u80 Z1644 80),(R Z5544 u106 106),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2556 113),(R Z6406 u28 28),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R Z3261 u128 128),Z7085,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3632,Z7314,(R u65 Z64 65)⟩,⟨Z1181,(R (R Z5109 u14 14) u78 78),Z1181,Z1181⟩,⟨Z1943,Z5738,Z1943,Z1943⟩,⟨Z2775,Z6586,Z2775,Z2775⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3825,(R (R (R Z7551 u44 44) u64 64) u128 128),(R (R Z325 u8 8) u39 39)⟩,⟨Z1353,(R (R Z5185 u14 14) u78 78),Z1353,Z1353⟩,⟨Z2235,Z6020,Z2235,Z2235⟩,⟨(R u113 Z2928 113),Z6754,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R (R Z4180 u14 14) u78 78),(R (R (R Z7704 u28 28) u64 64) u128 128),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u93 Z1495 93),Z5312,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6198,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R (R (R Z3075 u28 28) u44 44) u64 64),Z6911,(R (R (R Z3075 u28 28) u44 44) u64 64),(R (R (R Z3075 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u84 Z1024 84),Z4516,(R (R (R Z7814 u64 64) u104 104) u128 128),(R u84 Z1024 84)⟩,⟨Z1736,Z5578,Z1736,Z1736⟩,⟨(R u113 Z2603 113),Z6442,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3359,(R Z7129 u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3677,Z7358,(R u1 Z101 1)⟩,⟨(R (R Z1226 u8 8) u20 20),(R (R Z5126 u14 14) u78 78),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R u103 Z2016 103),Z5782,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2810 u39 39),(R Z6620 u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3876,(R Z7608 u104 104),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1389,Z5224,Z1389,Z1389⟩,⟨(R u45 Z2297 45),Z6066,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2976,Z6808,Z2976,Z2976⟩⟩,⟨⟨(R u80 Z756 80),Z4239,(R (R (R Z7731 u28 28) u64 64) u128 128),(R u80 Z756 80)⟩,⟨(R u93 Z1533 93),(R Z5457 u106 106),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2507 113),Z6242,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3102,(R Z6971 u28 28),Z3102,Z3102⟩⟩,⟨⟨(R u84 Z1040 84),Z4606,Z7844,(R u84 Z1040 84)⟩,⟨(R Z1791 u39 39),Z5612,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2654 u20 20),Z6478,(R Z2654 u20 20),(R Z2654 u20 20)⟩,⟨Z3467,Z7182,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3547,(R Z7249 u104 104),(R u65 Z19 65)⟩,⟨Z1119,(R (R Z5063 u14 14) u78 78),Z1119,Z1119⟩,⟨(R Z1843 u44 44),Z5660,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u113 Z2708 113),(R Z6528 u28 28),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u72 Z174 72),Z3739,(R (R Z7396 u64 64) u128 128),(R u72 Z174 72)⟩,⟨(R u72 Z1247 72),(R (R Z5148 u14 14) u78 78),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R Z2056 u8 8),Z5866,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2843,(R (R Z6672 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z4139 u14 14) u78 78),(R Z7661 u104 104),(R (R Z506 u76 76) u78 78)⟩,⟨(R u84 Z1448 84),Z5256,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u109 Z2324 109),(R Z6128 u28 28),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3012,Z6845,Z3012,Z3012⟩⟩,⟨⟨Z908,Z4376,(R (R Z7762 u64 64) u128 128),Z908⟩,⟨(R u93 Z1592 93),Z5523,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2528 49),Z6366,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3208 u128 128),(R (R (R Z7021 u44 44) u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3591,(R (R (R Z7277 u44 44) u64 64) u128 128),(R u1 Z36 1)⟩,⟨Z1154,(R (R Z5096 u14 14) u78 78),Z1154,Z1154⟩,⟨Z1871,Z5700,Z1871,Z1871⟩,⟨Z2754,Z6558,Z2754,Z2754⟩⟩,⟨⟨(R u72 Z277 72),Z3795,(R Z7513 u28 28),(R u72 Z277 72)⟩,⟨(R Z1329 u28 28),(R (R (R Z5173 u14 14) u78 78) u106 106),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R Z2212 u44 44),Z5989,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R Z2887 u104 104) u128 128),(R (R Z6708 u64 64) u128 128),(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨Z554,(R (R Z4165 u14 14) u78 78),(R (R Z7684 u64 64) u128 128),Z554⟩,⟨(R u29 Z1483 29),(R Z5294 u106 106),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2385 45),Z6170,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3042,(R (R (R Z6868 u44 44) u64 64) u128 128),Z3042,Z3042⟩⟩,⟨⟨(R u84 Z968 84),Z4448,(R (R Z7798 u44 44) u104 104),(R u84 Z968 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5552 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2575,Z6414,Z2575,Z2575⟩,⟨Z3320,Z7090,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3641,(R (R Z7319 u64 64) u128 128),(R u65 Z68 65)⟩,⟨Z1195,(R (R Z5113 u14 14) u78 78),Z1195,Z1195⟩,⟨Z1956,Z5746,Z1956,Z1956⟩,⟨Z2779,Z6596,Z2779,Z2779⟩⟩,⟨⟨(R u72 Z332 72),Z3847,(R (R Z7560 u64 64) u128 128),(R u72 Z332 72)⟩,⟨Z1357,(R (R Z5189 u14 14) u78 78),Z1357,Z1357⟩,⟨Z2239,(R (R Z6026 u64 64) u128 128),Z2239,Z2239⟩,⟨Z2946,Z6759,Z2946,Z2946⟩⟩,⟨⟨Z618,(R (R Z4186 u14 14) u78 78),(R (R Z7708 u28 28) u104 104),Z618⟩,⟨(R u93 Z1499 93),Z5430,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6209,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3081,(R Z6925 u44 44),Z3081,Z3081⟩⟩,⟨⟨(R u84 Z1028 84),Z4550,(R Z7819 u44 44),(R u84 Z1028 84)⟩,⟨Z1754,Z5583,Z1754,Z1754⟩,⟨(R u113 Z2613 113),(R Z6450 u28 28),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3384,(R Z7148 u104 104),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3694,Z7364,(R u65 Z115 65)⟩,⟨Z1231,(R (R (R Z5131 u14 14) u78 78) u106 106),Z1231,Z1231⟩,⟨(R u103 Z2022 103),(R Z5796 u106 106),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2818,(R (R (R Z6626 u64 64) u104 104) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R u80 (R u72 Z387 72) 80),Z3881,Z7625,(R u80 (R u72 Z387 72) 80)⟩,⟨Z1396,Z5230,Z1396,Z1396⟩,⟨(R u45 Z2302 45),(R Z6074 u44 44),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2987,(R (R Z6817 u64 64) u128 128),Z2987,Z2987⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4251,Z7739,(R u80 (R u72 Z811 72) 80)⟩,⟨(R u29 Z1554 29),Z5464,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2511 113),Z6258,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6982 u28 28),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u29 Z1056 29),(R Z4660 u106 106),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u103 Z1808 103),Z5616,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2662,(R (R Z6490 u64 64) u128 128),Z2662,Z2662⟩,⟨Z3493,Z7203,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3559,(R (R Z7256 u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z1137,(R (R Z5068 u14 14) u78 78),Z1137,Z1137⟩,⟨Z1852,Z5667,Z1852,Z1852⟩,⟨(R u113 Z2720 113),Z6534,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3759,Z7491,(R u1 Z195 1)⟩,⟨(R u93 Z1281 93),(R (R Z5153 u14 14) u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2128 109),Z5871,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2850,Z6681,Z2850,Z2850⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R (R Z4146 u14 14) u78 78),(R (R (R Z7666 u64 64) u104 104) u128 128),(R (R Z510 u78 78) u106 106)⟩,⟨(R u84 Z1457 84),Z5263,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨Z2329,Z6136,Z2329,Z2329⟩,⟨Z3026,(R Z6849 u44 44),Z3026,Z3026⟩⟩,⟨⟨(R u84 Z923 84),Z4384,(R Z7771 u104 104),(R u84 Z923 84)⟩,⟨Z1606,Z5530,Z1606,Z1606⟩,⟨(R u49 Z2532 49),Z6382,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R Z3233 u64 64),Z7039,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3613,(R (R Z7286 u64 64) u128 128),(R u1 Z40 1)⟩,⟨Z1164,(R (R Z5100 u14 14) u78 78),Z1164,Z1164⟩,⟨(R u109 Z1906 109),Z5707,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2764,(R (R Z6566 u64 64) u128 128),Z2764,Z2764⟩⟩,⟨⟨Z292,Z3803,(R (R (R Z7521 u28 28) u64 64) u128 128),Z292⟩,⟨Z1341,(R (R (R Z5177 u14 14) u78 78) u106 106),Z1341,Z1341⟩,⟨Z2219,(R Z5998 u104 104),Z2219,Z2219⟩,⟨(R (R Z2891 u104 104) u128 128),(R Z6723 u104 104),(R (R Z2891 u104 104) u128 128),(R (R Z2891 u104 104) u128 128)⟩⟩,⟨⟨Z558,(R (R Z4170 u14 14) u78 78),(R (R Z7689 u28 28) u104 104),Z558⟩,⟨(R u93 Z1487 93),Z5300,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2398 45),Z6185,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3046,(R (R Z6873 u64 64) u128 128),Z3046,Z3046⟩⟩,⟨⟨Z988,Z4474,(R Z7803 u104 104),Z988⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5566 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2579 49),(R Z6422 u44 44),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3333,(R (R Z7094 u64 64) u128 128),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z87,Z3649,(R (R Z7342 u64 64) u128 128),Z87⟩,⟨Z1199,(R (R Z5117 u14 14) u78 78),Z1199,Z1199⟩,⟨Z1969,Z5751,Z1969,Z1969⟩,⟨Z2783,(R (R Z6602 u44 44) u104 104),Z2783,Z2783⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z3860,(R (R Z7577 u64 64) u128 128),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1375,Z5208,Z1375,Z1375⟩,⟨Z2274,Z6034,Z2274,Z2274⟩,⟨Z2958,Z6770,Z2958,Z2958⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4200,(R (R (R (R Z7717 u28 28) u44 44) u64 64) u128 128),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1504 29),Z5440,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u80 Z2468 80),Z6218,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3088,Z6947,Z3088,Z3088⟩⟩,⟨⟨(R u84 Z1032 84),Z4574,(R (R (R Z7826 u44 44) u64 64) u128 128),(R u84 Z1032 84)⟩,⟨Z1761,Z5589,Z1761,Z1761⟩,⟨(R u113 Z2617 113),Z6458,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3433,(R (R Z7166 u64 64) u128 128),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3710,(R Z7372 u104 104),(R u65 Z125 65)⟩,⟨(R u72 Z1235 72),(R (R Z5135 u14 14) u78 78),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R (R u103 Z2027 103) u104 104),Z5816,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2822,(R Z6634 u44 44),Z2822,Z2822⟩⟩,⟨⟨(R u80 (R u72 Z396 72) 80),Z3885,(R Z7638 u28 28),(R u80 (R u72 Z396 72) 80)⟩,⟨Z1406,Z5236,Z1406,Z1406⟩,⟨(R u45 Z2312 45),Z6088,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z2995 u106 106),(R Z6822 u44 44),(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4318,(R Z7743 u104 104),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1564 29),Z5480,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2515 113),Z6270,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z6991 u28 28) u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4668 u106 106),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1818,Z5638,Z1818,Z1818⟩,⟨Z2666,(R Z6498 u28 28),Z2666,Z2666⟩,⟨Z3500,(R (R Z7226 u64 64) u128 128),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3569,(R (R Z7265 u44 44) u104 104),(R u65 Z27 65)⟩,⟨Z1143,(R (R Z5072 u14 14) u78 78),Z1143,Z1143⟩,⟨Z1859,Z5674,Z1859,Z1859⟩,⟨Z2738,(R Z6540 u104 104),Z2738,Z2738⟩⟩,⟨⟨(R u65 Z232 65),Z3763,Z7499,(R u65 Z232 65)⟩,⟨(R u93 Z1293 93),(R (R (R Z5158 u14 14) u78 78) u106 106),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2158 u44 44),Z5964,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2859,(R (R Z6686 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z4151 u14 14) u78 78),(R Z7670 u44 44),(R u12 Z518 12)⟩,⟨(R u29 Z1470 29),Z5273,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2334 45),Z6146,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3031,(R Z6857 u104 104),Z3031,Z3031⟩⟩,⟨⟨Z927,Z4406,(R Z7776 u44 44),Z927⟩,⟨(R (R Z1630 u16 16) u64 64),Z5536,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2552 113),(R (R Z6398 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3255,(R (R Z7067 u64 64) u128 128),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3617,Z7308,(R u1 Z44 1)⟩,⟨Z1171,(R (R Z5104 u14 14) u78 78),Z1171,Z1171⟩,⟨Z1930,(R Z5718 u106 106),Z1930,Z1930⟩,⟨Z2771,(R Z6573 u44 44),Z2771,Z2771⟩⟩,⟨⟨(R Z321 u8 8),Z3820,(R Z7532 u44 44),(R Z321 u8 8)⟩,⟨Z1348,(R (R Z5181 u14 14) u78 78),Z1348,Z1348⟩,⟨Z2224,(R Z6004 u44 44),Z2224,Z2224⟩,⟨(R u49 Z2902 49),(R (R Z6747 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4175 u14 14) u78 78),(R Z7695 u28 28),(R Z562 u76 76)⟩,⟨(R u93 Z1491 93),Z5306,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6190 u28 28),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3050,(R (R Z6882 u64 64) u128 128),Z3050,Z3050⟩⟩,⟨⟨(R u84 Z1019 84),Z4490,(R (R (R Z7807 u64 64) u104 104) u128 128),(R u84 Z1019 84)⟩,⟨Z1723,(R Z5570 u106 106),Z1723,Z1723⟩,⟨(R u49 Z2589 49),Z6434,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3351,(R Z7110 u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3660,(R (R (R Z7352 u28 28) u64 64) u128 128),(R u1 Z91 1)⟩,⟨Z1205,(R (R Z5122 u14 14) u78 78),Z1205,Z1205⟩,⟨(R Z1974 u104 104),Z5760,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2787,(R Z6612 u104 104),Z2787,Z2787⟩⟩,⟨⟨(R u103 Z344 103),Z3868,(R (R Z7596 u64 64) u128 128),(R u103 Z344 103)⟩,⟨(R Z1382 u28 28),Z5213,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R (R Z2291 u76 76) u106 106),Z6054,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z2965,Z6774,Z2965,Z2965⟩⟩,⟨⟨(R Z746 u16 16),Z4214,(R Z7723 u28 28),(R Z746 u16 16)⟩,⟨(R u93 Z1527 93),Z5445,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2491 49),Z6228,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3098,(R Z6952 u44 44),Z3098,Z3098⟩⟩,⟨⟨(R u84 Z1036 84),Z4586,Z7833,(R u84 Z1036 84)⟩,⟨Z1773,(R Z5601 u106 106),Z1773,Z1773⟩,⟨(R Z2650 u20 20),(R Z6466 u44 44),(R Z2650 u20 20),(R Z2650 u20 20)⟩,⟨Z3460,(R Z7177 u28 28),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3718,(R Z7377 u44 44),(R u65 Z129 65)⟩,⟨(R u84 (R u72 Z1239 72) 84),(R (R Z5139 u14 14) u78 78),(R u84 (R u72 Z1239 72) 84),(R u84 (R u72 Z1239 72) 84)⟩,⟨Z2042,(R Z5846 u106 106),Z2042,Z2042⟩,⟨(R u103 Z2829 103),(R (R (R Z6651 u44 44) u64 64) u128 128),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4124 u14 14) u78 78),Z7643,(R u65 Z434 65)⟩,⟨Z1410,Z5244,Z1410,Z1410⟩,⟨(R u109 Z2316 109),Z6096,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2999,(R (R Z6831 u28 28) u104 104),Z2999,Z2999⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4334,(R (R (R Z7747 u64 64) u104 104) u128 128),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1568 29),Z5501,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2519 113),Z6280,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3180 u64 64),(R (R Z7008 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z1095,Z4716,Z1095,Z1095⟩,⟨Z1824,Z5646,Z1824,Z1824⟩,⟨(R u84 Z2670 84),(R (R Z6506 u28 28) u44 44),(R u84 Z2670 84),(R u84 Z2670 84)⟩,⟨Z3527,(R (R Z7237 u64 64) u128 128),Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3540,(R Z7243 u28 28),(R u1 Z8 1)⟩,⟨Z1114,(R (R Z5060 u14 14) u78 78),Z1114,Z1114⟩,⟨Z1834,Z5657,Z1834,Z1834⟩,⟨Z2675,(R Z6518 u28 28),Z2675,Z2675⟩⟩,⟨⟨(R u12 Z156 12),Z3735,Z7390,(R u12 Z156 12)⟩,⟨(R u84 (R u72 Z1244 72) 84),(R (R Z5145 u14 14) u78 78),(R u84 (R u72 Z1244 72) 84),(R u84 (R u72 Z1244 72) 84)⟩,⟨(R (R Z2053 u8 8) u39 39),Z5859,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2835,Z6662,Z2835,Z2835⟩⟩,⟨⟨Z459,(R (R Z4135 u14 14) u78 78),Z7654,Z459⟩,⟨Z1443,(R Z5251 u106 106),Z1443,Z1443⟩,⟨(R u109 Z2321 109),Z6114,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3005,(R Z6840 u104 104),Z3005,Z3005⟩⟩,⟨⟨Z901,Z4362,Z7757,Z901⟩,⟨(R u93 Z1583 93),Z5518,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2525 49),Z6354,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3205 u128 128),(R (R (R Z7015 u64 64) u104 104) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3578,(R Z7272 u44 44),(R u65 Z32 65)⟩,⟨Z1148,(R (R Z5092 u14 14) u78 78),Z1148,Z1148⟩,⟨(R Z1867 u104 104),Z5694,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2749,Z6552,Z2749,Z2749⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),Z3774,Z7506,(R (R Z271 u8 8) u14 14)⟩,⟨Z1316,(R (R Z5163 u14 14) u78 78),Z1316,Z1316⟩,⟨Z2209,Z5978,Z2209,Z2209⟩,⟨Z2867,Z6696,Z2867,Z2867⟩⟩,⟨⟨Z531,(R (R (R Z4162 u14 14) u78 78) u106 106),Z7678,Z531⟩,⟨(R u29 Z1475 29),Z5281,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2363 109),Z6164,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3037,(R Z6863 u44 44),Z3037,Z3037⟩⟩,⟨⟨(R Z959 u20 20),Z4420,(R (R Z7790 u64 64) u128 128),(R Z959 u20 20)⟩,⟨(R u80 Z1649 80),Z5547,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2557 113),(R Z6408 u28 28),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3263,Z7086,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3633,Z7316,(R u65 Z65 65)⟩,⟨Z1187,(R (R Z5110 u14 14) u78 78),Z1187,Z1187⟩,⟨Z1945,Z5739,Z1945,Z1945⟩,⟨Z2776,Z6588,Z2776,Z2776⟩⟩,⟨⟨(R u72 Z328 72),Z3826,Z7553,(R u72 Z328 72)⟩,⟨Z1354,(R (R Z5186 u14 14) u78 78),Z1354,Z1354⟩,⟨Z2236,Z6022,Z2236,Z2236⟩,⟨(R u113 Z2933 113),Z6755,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R Z4182 u14 14) u78 78),(R (R (R Z7705 u28 28) u44 44) u104 104),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨(R u93 Z1496 93),Z5419,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2424 109),Z6200,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R (R (R Z3077 u28 28) u44 44) u64 64),(R (R Z6916 u64 64) u128 128),(R (R (R Z3077 u28 28) u44 44) u64 64),(R (R (R Z3077 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u84 Z1025 84),Z4518,(R (R (R Z7816 u64 64) u104 104) u128 128),(R u84 Z1025 84)⟩,⟨Z1737,Z5579,Z1737,Z1737⟩,⟨(R u113 Z2604 113),Z6444,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3373,(R (R Z7136 u64 64) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3689,(R (R Z7361 u64 64) u128 128),(R u1 Z102 1)⟩,⟨(R u84 Z1228 84),(R (R Z5127 u14 14) u78 78),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u103 Z2019 103),Z5784,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2815,(R Z6622 u104 104),Z2815,Z2815⟩⟩,⟨⟨(R u72 Z382 72),Z3878,(R (R (R Z7611 u64 64) u104 104) u128 128),(R u72 Z382 72)⟩,⟨Z1392,Z5225,Z1392,Z1392⟩,⟨(R u45 Z2298 45),Z6068,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2979,Z6809,Z2979,Z2979⟩⟩,⟨⟨(R u80 Z757 80),Z4240,(R Z7733 u104 104),(R u80 Z757 80)⟩,⟨(R u93 Z1535 93),Z5458,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2508 113),Z6244,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3103 u128 128),(R Z6974 u104 104),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u84 Z1041 84),Z4608,Z7846,(R u84 Z1041 84)⟩,⟨(R u103 Z1796 103),Z5613,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2659,Z6480,Z2659,Z2659⟩,⟨Z3488,Z7183,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3551,(R Z7250 u44 44),(R u65 Z20 65)⟩,⟨Z1120,(R (R Z5064 u14 14) u78 78),Z1120,Z1120⟩,⟨Z1846,Z5662,Z1846,Z1846⟩,⟨(R u113 Z2713 113),(R (R (R Z6531 u28 28) u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u84 (R u72 Z179 72) 84),Z3741,(R (R Z7397 u64 64) u128 128),(R u84 (R u72 Z179 72) 84)⟩,⟨Z1254,(R (R (R Z5150 u14 14) u78 78) u106 106),Z1254,Z1254⟩,⟨(R u45 Z2084 45),Z5867,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2844,Z6674,Z2844,Z2844⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R (R Z4140 u14 14) u78 78),(R Z7662 u104 104),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u84 Z1450 84),Z5257,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2325 109),Z6130,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3017,Z6846,Z3017,Z3017⟩⟩,⟨⟨(R u84 Z920 84),Z4378,(R (R Z7765 u64 64) u128 128),(R u84 Z920 84)⟩,⟨(R u93 Z1593 93),(R Z5525 u106 106),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2529 49),Z6368,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3209,Z7022,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3594,Z7278,(R u1 Z37 1)⟩,⟨Z1155,(R (R Z5097 u14 14) u78 78),Z1155,Z1155⟩,⟨(R u45 Z1879 45),Z5701,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2757,Z6560,Z2757,Z2757⟩⟩,⟨⟨(R u72 Z285 72),Z3799,(R (R Z7515 u28 28) u44 44),(R u72 Z285 72)⟩,⟨(R Z1330 u28 28),(R (R (R Z5174 u14 14) u78 78) u106 106),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R Z2213 u44 44),Z5990,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R Z2888 u128 128),(R (R Z6712 u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z555,(R (R Z4166 u14 14) u78 78),(R (R Z7686 u64 64) u128 128),Z555⟩,⟨(R u93 Z1484 93),(R Z5296 u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2386 45),Z6178,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3043,Z6869,Z3043,Z3043⟩⟩,⟨⟨(R u84 Z969 84),Z4458,(R (R Z7799 u44 44) u104 104),(R u84 Z969 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5556,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2576 49),Z6416,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3327,Z7091,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3642,Z7323,(R u65 Z69 65)⟩,⟨Z1196,(R (R Z5114 u14 14) u78 78),Z1196,Z1196⟩,⟨Z1957,Z5747,Z1957,Z1957⟩,⟨Z2780,(R (R Z6598 u64 64) u128 128),Z2780,Z2780⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z3854,(R Z7567 u28 28),(R u103 (R u72 Z333 72) 103)⟩,⟨Z1358,(R (R Z5190 u14 14) u78 78),Z1358,Z1358⟩,⟨Z2240,(R (R Z6027 u64 64) u128 128),Z2240,Z2240⟩,⟨Z2949,Z6762,Z2949,Z2949⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4187 u14 14) u78 78),(R (R (R (R Z7711 u28 28) u64 64) u104 104) u128 128),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1500,Z5432,Z1500,Z1500⟩,⟨(R (R Z2459 u16 16) u64 64),Z6210,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3082,Z6926,Z3082,Z3082⟩⟩,⟨⟨(R u84 Z1029 84),Z4556,(R Z7820 u44 44),(R u84 Z1029 84)⟩,⟨Z1757,Z5586,Z1757,Z1757⟩,⟨(R u113 Z2614 113),(R Z6452 u28 28),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3385,(R (R (R Z7151 u64 64) u104 104) u128 128),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3696,(R (R Z7369 u64 64) u128 128),(R u65 Z116 65)⟩,⟨(R u84 Z1232 84),(R (R Z5132 u14 14) u78 78),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z5800 u106 106),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u103 Z2819 103),(R (R (R Z6628 u64 64) u104 104) u128 128),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3882,(R (R Z7626 u64 64) u128 128),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1400,Z5231,Z1400,Z1400⟩,⟨(R u45 Z2304 45),Z6078,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2990,Z6819,Z2990,Z2990⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4252,(R (R Z7740 u64 64) u128 128),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u29 Z1555 29),Z5469,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2512 113),Z6260,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z6984 u28 28) u104 104),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u29 Z1057 29),(R Z4662 u106 106),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u103 Z1809 103),Z5619,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u84 Z2663 84),(R (R Z6492 u64 64) u128 128),(R u84 Z2663 84),(R u84 Z2663 84)⟩,⟨Z3495,Z7206,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3563,(R Z7257 u104 104),(R u65 Z24 65)⟩,⟨Z1139,(R (R Z5069 u14 14) u78 78),Z1139,Z1139⟩,⟨Z1853,Z5668,Z1853,Z1853⟩,⟨Z2731,Z6536,Z2731,Z2731⟩⟩,⟨⟨(R u1 Z206 1),Z3760,Z7492,(R u1 Z206 1)⟩,⟨(R u93 Z1286 93),(R (R Z5154 u14 14) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2133 u106 106),Z5907,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2852,Z6682,Z2852,Z2852⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R (R Z4147 u14 14) u78 78),(R Z7667 u44 44),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R Z1462 u76 76),Z5264,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u45 Z2330 45),(R Z6138 u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3028,Z6853,Z3028,Z3028⟩⟩,⟨⟨(R u84 Z924 84),Z4386,(R Z7773 u104 104),(R u84 Z924 84)⟩,⟨(R (R Z1627 u16 16) u28 28),Z5531,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u113 Z2549 113),Z6386,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3234 u64 64),(R (R Z7052 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3614,(R (R Z7291 u64 64) u128 128),(R u1 Z41 1)⟩,⟨Z1165,(R (R Z5101 u14 14) u78 78),Z1165,Z1165⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5713,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2768,(R (R Z6568 u64 64) u128 128),Z2768,Z2768⟩⟩,⟨⟨(R Z298 u78 78),Z3811,Z7522,(R Z298 u78 78)⟩,⟨Z1342,(R (R Z5178 u14 14) u78 78),Z1342,Z1342⟩,⟨Z2220,(R Z6000 u104 104),Z2220,Z2220⟩,⟨(R (R Z2892 u104 104) u128 128),(R Z6724 u44 44),(R (R Z2892 u104 104) u128 128),(R (R Z2892 u104 104) u128 128)⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4171 u14 14) u78 78),(R (R Z7690 u28 28) u44 44),(R Z559 u76 76)⟩,⟨(R u93 Z1488 93),Z5301,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2409 109),Z6186,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3047,Z6876,Z3047,Z3047⟩⟩,⟨⟨(R u84 Z1016 84),Z4476,(R Z7804 u104 104),(R u84 Z1016 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5567 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2586 49),(R Z6424 u44 44),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3335,(R Z7099 u104 104),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z88,Z3651,(R Z7343 u28 28),Z88⟩,⟨Z1200,(R (R Z5118 u14 14) u78 78),Z1200,Z1200⟩,⟨(R Z1971 u104 104),Z5752,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2784,(R (R Z6604 u44 44) u104 104),Z2784,Z2784⟩⟩,⟨⟨Z340,Z3861,(R (R Z7580 u28 28) u104 104),Z340⟩,⟨Z1376,Z5210,Z1376,Z1376⟩,⟨Z2276,Z6038,Z2276,Z2276⟩,⟨Z2959,(R Z6771 u104 104),Z2959,Z2959⟩⟩,⟨⟨Z724,Z4206,(R Z7718 u28 28),Z724⟩,⟨(R u29 Z1505 29),Z5441,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u80 Z2474 80),Z6220,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3092,(R Z6948 u28 28),Z3092,Z3092⟩⟩,⟨⟨(R u84 Z1033 84),Z4576,(R Z7827 u44 44),(R u84 Z1033 84)⟩,⟨(R Z1762 u106 106),Z5595,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2626,Z6460,Z2626,Z2626⟩,⟨Z3434,(R (R Z7169 u64 64) u128 128),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3713,(R Z7373 u104 104),(R u65 Z126 65)⟩,⟨Z1236,(R (R Z5136 u14 14) u78 78),Z1236,Z1236⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z5840 u106 106),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u103 Z2823 103),(R Z6638 u44 44),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R (R u72 Z402 72) u104 104),Z3886,(R Z7639 u28 28),(R (R u72 Z402 72) u104 104)⟩,⟨Z1407,Z5237,Z1407,Z1407⟩,⟨(R u109 Z2313 109),Z6090,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z2996 u106 106),(R (R Z6828 u64 64) u128 128),(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4326,(R Z7744 u104 104),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1565 29),Z5494,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2516 113),Z6272,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6994 u44 44),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u93 Z1082 93),Z4679,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1819,Z5640,Z1819,Z1819⟩,⟨(R u84 Z2667 84),(R Z6500 u28 28),(R u84 Z2667 84),(R u84 Z2667 84)⟩,⟨Z3501,(R Z7227 u28 28),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3570,(R Z7266 u104 104),(R u65 Z28 65)⟩,⟨Z1144,(R (R Z5088 u14 14) u78 78),Z1144,Z1144⟩,⟨Z1860,Z5676,Z1860,Z1860⟩,⟨Z2742,(R Z6541 u44 44),Z2742,Z2742⟩⟩,⟨⟨Z244,Z3764,(R Z7501 u28 28),Z244⟩,⟨(R u93 Z1299 93),(R (R Z5159 u14 14) u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2159 u44 44),Z5966,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z2861 u64 64),(R (R Z6688 u64 64) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z4152 u14 14) u78 78),(R (R (R Z7672 u44 44) u64 64) u128 128),(R u12 Z519 12)⟩,⟨(R u29 Z1471 29),Z5274,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2335 45),Z6150,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3032,(R Z6858 u104 104),Z3032,Z3032⟩⟩,⟨⟨Z929,Z4408,(R (R (R Z7781 u44 44) u64 64) u128 128),Z929⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5537,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2553 113),(R (R Z6400 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R Z3258 u128 128),Z7082,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3618,(R Z7309 u28 28),(R u1 Z45 1)⟩,⟨Z1172,(R (R Z5105 u14 14) u78 78),Z1172,Z1172⟩,⟨Z1936,Z5722,Z1936,Z1936⟩,⟨Z2772,(R Z6574 u44 44),Z2772,Z2772⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3821,Z7533,(R (R Z322 u8 8) u39 39)⟩,⟨Z1349,(R (R Z5182 u14 14) u78 78),Z1349,Z1349⟩,⟨Z2225,Z6006,Z2225,Z2225⟩,⟨(R u49 Z2908 49),Z6748,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4176 u14 14) u78 78),(R (R (R Z7696 u28 28) u64 64) u128 128),(R Z563 u76 76)⟩,⟨(R u93 Z1492 93),Z5307,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2420 109),(R Z6191 u28 28),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3051,(R (R Z6883 u64 64) u128 128),Z3051,Z3051⟩⟩,⟨⟨(R u84 Z1020 84),Z4492,(R Z7808 u104 104),(R u84 Z1020 84)⟩,⟨Z1729,Z5573,Z1729,Z1729⟩,⟨(R u49 Z2590 49),Z6436,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3352,(R Z7111 u44 44),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3671,(R Z7354 u104 104),(R u1 Z92 1)⟩,⟨Z1210,(R (R Z5123 u14 14) u78 78),Z1210,Z1210⟩,⟨Z1975,(R Z5770 u106 106),Z1975,Z1975⟩,⟨Z2791,(R Z6614 u104 104),Z2791,Z2791⟩⟩,⟨⟨(R u103 Z345 103),Z3873,(R Z7597 u104 104),(R u103 Z345 103)⟩,⟨(R Z1383 u28 28),Z5217,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z6058 u28 28),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z2967,(R (R Z6778 u64 64) u128 128),Z2967,Z2967⟩⟩,⟨⟨(R Z747 u16 16),Z4216,(R Z7725 u28 28),(R Z747 u16 16)⟩,⟨(R u93 Z1528 93),Z5448,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2497 49),(R (R Z6230 u64 64) u128 128),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R Z3099 u128 128),Z6953,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u84 Z1037 84),Z4588,Z7835,(R u84 Z1037 84)⟩,⟨(R Z1787 u39 39),Z5602,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2651 u20 20),(R Z6468 u44 44),(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3462,Z7178,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3719,(R Z7378 u44 44),(R u65 Z130 65)⟩,⟨(R u84 Z1240 84),(R (R (R Z5141 u14 14) u78 78) u106 106),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2044,(R Z5847 u106 106),Z2044,Z2044⟩,⟨(R u103 Z2830 103),(R (R (R Z6652 u44 44) u64 64) u128 128),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4130 u14 14) u78 78),(R Z7644 u104 104),(R u65 Z441 65)⟩,⟨Z1411,Z5245,Z1411,Z1411⟩,⟨(R u109 Z2317 109),(R (R Z6100 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3000,(R (R Z6832 u28 28) u44 44),Z3000,Z3000⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4336,(R Z7748 u44 44),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1569 29),Z5503,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2521 113),Z6288,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3181 u64 64),(R (R Z7009 u44 44) u104 104),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z1096,Z4722,Z1096,Z1096⟩,⟨Z1825,Z5647,Z1825,Z1825⟩,⟨Z2671,(R (R Z6508 u28 28) u44 44),Z2671,Z2671⟩,⟨Z3528,(R Z7238 u28 28),Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3545,(R (R (R Z7247 u28 28) u64 64) u128 128),(R u1 Z12 1)⟩,⟨Z1116,(R (R Z5061 u14 14) u78 78),Z1116,Z1116⟩,⟨Z1837,Z5658,Z1837,Z1837⟩,⟨(R u49 Z2682 49),(R Z6520 u28 28),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z3737,(R (R Z7391 u64 64) u128 128),(R (R Z164 u8 8) u20 20)⟩,⟨(R u84 Z1245 84),(R (R Z5146 u14 14) u78 78),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R (R Z2054 u8 8) u39 39),Z5860,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨Z2840,Z6666,Z2840,Z2840⟩⟩,⟨⟨(R u12 Z473 12),(R (R Z4136 u14 14) u78 78),(R (R Z7659 u64 64) u128 128),(R u12 Z473 12)⟩,⟨(R u84 Z1444 84),Z5253,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2322 109),Z6118,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3006,(R Z6841 u44 44),Z3006,Z3006⟩⟩,⟨⟨(R Z906 u20 20),Z4364,(R (R Z7758 u64 64) u128 128),(R Z906 u20 20)⟩,⟨(R u93 Z1590 93),Z5521,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2526 49),(R Z6358 u28 28),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3206 u128 128),(R Z7016 u44 44),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3579,(R Z7273 u44 44),(R u65 Z34 65)⟩,⟨Z1149,(R (R Z5093 u14 14) u78 78),Z1149,Z1149⟩,⟨(R Z1869 u104 104),Z5695,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2750,Z6554,Z2750,Z2750⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z3793,Z7508,(R (R Z273 u8 8) u14 14)⟩,⟨Z1327,(R (R Z5164 u14 14) u78 78),Z1327,Z1327⟩,⟨(R Z2210 u44 44),Z5980,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2870,(R (R Z6700 u64 64) u128 128),Z2870,Z2870⟩⟩,⟨⟨Z550,(R (R (R Z4163 u14 14) u78 78) u106 106),Z7680,Z550⟩,⟨(R u29 Z1476 29),Z5282,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2382,(R (R Z6166 u64 64) u128 128),Z2382,Z2382⟩,⟨Z3038,(R Z6864 u44 44),Z3038,Z3038⟩⟩,⟨⟨(R Z960 u20 20),Z4426,(R (R Z7796 u64 64) u128 128),(R Z960 u20 20)⟩,⟨(R Z1654 u128 128),Z5549,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2558 113),Z6410,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3317,(R Z7088 u44 44),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3635,Z7317,(R u65 Z66 65)⟩,⟨Z1190,(R (R Z5111 u14 14) u78 78),Z1190,Z1190⟩,⟨Z1946,Z5740,Z1946,Z1946⟩,⟨Z2777,Z6592,Z2777,Z2777⟩⟩,⟨⟨(R u72 Z329 72),Z3829,(R (R Z7556 u64 64) u128 128),(R u72 Z329 72)⟩,⟨Z1355,(R (R Z5187 u14 14) u78 78),Z1355,Z1355⟩,⟨Z2237,Z6024,Z2237,Z2237⟩,⟨(R u113 Z2934 113),(R Z6756 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R Z4183 u14 14) u78 78),(R (R Z7706 u28 28) u104 104),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R u93 Z1497 93),Z5422,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2435,(R Z6202 u104 104),Z2435,Z2435⟩,⟨(R (R (R Z3078 u28 28) u44 44) u64 64),(R Z6921 u28 28),(R (R (R Z3078 u28 28) u44 44) u64 64),(R (R (R Z3078 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u84 Z1026 84),Z4538,(R (R (R Z7817 u64 64) u104 104) u128 128),(R u84 Z1026 84)⟩,⟨Z1750,Z5581,Z1750,Z1750⟩,⟨(R u113 Z2605 113),(R (R Z6446 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3375,(R Z7137 u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3690,(R Z7362 u104 104),(R u1 Z103 1)⟩,⟨Z1229,(R (R Z5128 u14 14) u78 78),Z1229,Z1229⟩,⟨(R u103 Z2020 103),Z5785,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u103 Z2816 103),(R Z6624 u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3879,(R Z7614 u44 44),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1394,Z5226,Z1394,Z1394⟩,⟨(R u45 Z2300 45),(R Z6070 u104 104),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2983,(R Z6810 u104 104),Z2983,Z2983⟩⟩,⟨⟨(R u80 Z758 80),Z4242,(R Z7734 u44 44),(R u80 Z758 80)⟩,⟨(R Z1552 u78 78),Z5459,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2509 113),Z6246,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3104 u128 128),(R Z6975 u44 44),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z1042,Z4616,Z1042,Z1042⟩,⟨(R u103 Z1797 103),Z5614,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2660,Z6484,Z2660,Z2660⟩,⟨Z3489,(R (R Z7187 u64 64) u128 128),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3555,Z7251,(R u65 Z21 65)⟩,⟨Z1128,(R (R (R Z5066 u14 14) u78 78) u106 106),Z1128,Z1128⟩,⟨Z1847,Z5663,Z1847,Z1847⟩,⟨(R u113 Z2714 113),(R (R (R Z6532 u28 28) u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u72 Z180 72),Z3756,Z7489,(R u72 Z180 72)⟩,⟨(R u29 Z1255 29),(R (R Z5151 u14 14) u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2121 109),Z5869,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2846,Z6676,Z2846,Z2846⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),(R (R Z4142 u14 14) u78 78),(R Z7663 u104 104),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨Z1452,Z5258,Z1452,Z1452⟩,⟨(R u109 Z2326 109),Z6132,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3018,(R (R Z6847 u64 64) u128 128),Z3018,Z3018⟩⟩,⟨⟨(R u84 Z921 84),Z4380,(R (R Z7769 u44 44) u104 104),(R u84 Z921 84)⟩,⟨(R u93 Z1594 93),Z5526,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2530 49),(R Z6374 u44 44),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3211,Z7029,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3595,(R (R Z7282 u64 64) u128 128),(R u1 Z38 1)⟩,⟨Z1158,(R (R Z5098 u14 14) u78 78),Z1158,Z1158⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5702,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2762,Z6562,Z2762,Z2762⟩⟩,⟨⟨(R u72 Z286 72),Z3800,(R Z7516 u28 28),(R u72 Z286 72)⟩,⟨(R Z1333 u28 28),(R (R (R Z5175 u14 14) u78 78) u106 106),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R Z2214 u44 44),Z5993,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z2889 u104 104),Z6714,(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨Z556,(R (R Z4167 u14 14) u78 78),(R (R Z7687 u64 64) u128 128),Z556⟩,⟨(R u93 Z1485 93),Z5298,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2394 45),Z6182,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3044,Z6871,Z3044,Z3044⟩⟩,⟨⟨(R u84 Z971 84),Z4462,(R (R Z7800 u44 44) u104 104),(R u84 Z971 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5557,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2577 49),(R Z6418 u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3328,Z7092,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3644,(R Z7332 u28 28),(R u65 Z70 65)⟩,⟨Z1197,(R (R Z5115 u14 14) u78 78),Z1197,Z1197⟩,⟨Z1967,Z5748,Z1967,Z1967⟩,⟨Z2781,(R (R Z6599 u64 64) u128 128),Z2781,Z2781⟩⟩,⟨⟨(R u72 Z334 72),Z3855,(R Z7570 u104 104),(R u72 Z334 72)⟩,⟨Z1359,(R (R Z5191 u14 14) u78 78),Z1359,Z1359⟩,⟨Z2241,(R (R Z6028 u64 64) u128 128),Z2241,Z2241⟩,⟨Z2950,Z6766,Z2950,Z2950⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4188 u14 14) u78 78),(R (R Z7713 u28 28) u44 44),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1501 29),Z5433,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z6212,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3086,(R (R Z6931 u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨(R u84 Z1030 84),(R Z4563 u106 106),(R (R (R Z7822 u44 44) u64 64) u128 128),(R u84 Z1030 84)⟩,⟨(R Z1759 u106 106),Z5587,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2615 113),Z6454,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3390,(R (R (R Z7157 u44 44) u64 64) u128 128),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3707,(R (R Z7370 u44 44) u104 104),(R u65 Z117 65)⟩,⟨(R u84 (R u72 Z1233 72) 84),(R (R Z5133 u14 14) u78 78),(R u84 (R u72 Z1233 72) 84),(R u84 (R u72 Z1233 72) 84)⟩,⟨(R (R u103 Z2025 103) u104 104),Z5813,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2820,(R Z6630 u44 44),Z2820,Z2820⟩⟩,⟨⟨(R u72 Z391 72),Z3883,(R (R Z7629 u64 64) u128 128),(R u72 Z391 72)⟩,⟨Z1402,Z5232,Z1402,Z1402⟩,⟨(R u45 Z2305 45),Z6082,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z2993 u106 106),Z6820,(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4314,(R (R Z7741 u44 44) u104 104),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u29 Z1556 29),Z5471,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2513 113),(R Z6262 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6986 u28 28),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4663 u106 106),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z1810 103),(R Z5633 u106 106),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u84 Z2664 84),(R Z6494 u28 28),(R u84 Z2664 84),(R u84 Z2664 84)⟩,⟨Z3496,Z7217,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3564,Z7259,(R u65 Z25 65)⟩,⟨Z1140,(R (R Z5070 u14 14) u78 78),Z1140,Z1140⟩,⟨Z1854,Z5670,Z1854,Z1854⟩,⟨Z2734,(R Z6537 u104 104),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z221 65),Z3761,(R Z7494 u44 44),(R u65 Z221 65)⟩,⟨(R u93 Z1287 93),(R (R Z5155 u14 14) u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2156,Z5954,Z2156,Z2156⟩,⟨Z2853,Z6683,Z2853,Z2853⟩⟩,⟨⟨Z512,(R (R Z4148 u14 14) u78 78),(R Z7668 u44 44),Z512⟩,⟨(R u29 Z1468 29),Z5271,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2331 45),(R Z6140 u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3029,(R (R Z6855 u64 64) u128 128),Z3029,Z3029⟩⟩,⟨⟨(R u84 Z925 84),Z4388,(R Z7774 u104 104),(R u84 Z925 84)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5533,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u113 Z2550 113),Z6390,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R Z3235 u64 64),Z7054,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3615,(R (R Z7292 u64 64) u128 128),(R u1 Z42 1)⟩,⟨Z1167,(R (R Z5102 u14 14) u78 78),Z1167,Z1167⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5714,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2769,(R Z6570 u104 104),Z2769,Z2769⟩⟩,⟨⟨Z300,Z3813,Z7525,Z300⟩,⟨Z1346,(R (R Z5179 u14 14) u78 78),Z1346,Z1346⟩,⟨Z2222,(R Z6001 u44 44),Z2222,Z2222⟩,⟨Z2893,Z6725,Z2893,Z2893⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4172 u14 14) u78 78),(R Z7691 u28 28),(R Z560 u76 76)⟩,⟨(R u93 Z1489 93),Z5302,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6187,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3048,(R (R Z6877 u64 64) u128 128),Z3048,Z3048⟩⟩,⟨⟨(R u84 Z1017 84),Z4477,(R Z7805 u104 104),(R u84 Z1017 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5568 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2587 49),Z6426,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3339,(R (R Z7106 u64 64) u128 128),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3652,(R (R Z7345 u28 28) u104 104),(R u1 Z89 1)⟩,⟨Z1201,(R (R (R Z5120 u14 14) u78 78) u106 106),Z1201,Z1201⟩,⟨(R Z1972 u104 104),Z5757,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2785,(R Z6606 u104 104),Z2785,Z2785⟩⟩,⟨⟨(R u103 Z342 103),Z3864,(R (R Z7581 u28 28) u44 44),(R u103 Z342 103)⟩,⟨Z1380,Z5211,Z1380,Z1380⟩,⟨Z2285,Z6046,Z2285,Z2285⟩,⟨Z2961,(R Z6772 u44 44),Z2961,Z2961⟩⟩,⟨⟨Z741,Z4210,(R Z7719 u28 28),Z741⟩,⟨(R u29 Z1507 29),Z5442,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2482 u104 104) u128 128),Z6222,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3093,Z6949,Z3093,Z3093⟩⟩,⟨⟨(R u84 Z1034 84),Z4578,(R (R (R Z7829 u44 44) u64 64) u128 128),(R u84 Z1034 84)⟩,⟨(R Z1763 u106 106),Z5597,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2628,(R Z6462 u104 104),Z2628,Z2628⟩,⟨Z3437,Z7175,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3715,(R Z7374 u104 104),(R u65 Z127 65)⟩,⟨(R u72 Z1237 72),(R (R Z5137 u14 14) u78 78),(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u103 Z2029 103),(R Z5844 u106 106),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u103 Z2827 103),(R Z6644 u44 44),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z406,(R (R Z4122 u14 14) u78 78),(R Z7641 u28 28),Z406⟩,⟨Z1408,(R Z5240 u106 106),Z1408,Z1408⟩,⟨(R u109 Z2314 109),Z6092,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z2997 u106 106),(R Z6829 u28 28),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4330,(R Z7745 u104 104),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1566 29),Z5496,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2517 113),Z6274,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3158,(R (R Z7000 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u93 Z1083 93),Z4691,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1821,Z5644,Z1821,Z1821⟩,⟨Z2668,(R (R Z6502 u28 28) u104 104),Z2668,Z2668⟩,⟨Z3505,Z7228,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3572,(R Z7267 u104 104),(R u65 Z29 65)⟩,⟨Z1145,(R (R Z5089 u14 14) u78 78),Z1145,Z1145⟩,⟨Z1864,Z5678,Z1864,Z1864⟩,⟨Z2743,(R Z6542 u44 44),Z2743,Z2743⟩⟩,⟨⟨Z247,Z3767,Z7502,Z247⟩,⟨Z1304,(R (R Z5160 u14 14) u78 78),Z1304,Z1304⟩,⟨(R Z2160 u44 44),Z5968,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R Z2864 u64 64),Z6690,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u12 Z520 12),(R (R Z4154 u14 14) u78 78),Z7673,(R u12 Z520 12)⟩,⟨(R u29 Z1472 29),Z5275,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2337 45),Z6154,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3033,(R Z6860 u104 104),Z3033,Z3033⟩⟩,⟨⟨Z934,Z4410,Z7785,Z934⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5540,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2554 113),Z6402,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R Z3259 u128 128),Z7083,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3619,Z7310,(R u65 Z62 65)⟩,⟨Z1173,(R (R Z5106 u14 14) u78 78),Z1173,Z1173⟩,⟨Z1937,Z5723,Z1937,Z1937⟩,⟨Z2773,Z6578,Z2773,Z2773⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3822,(R (R (R Z7545 u64 64) u104 104) u128 128),(R (R Z323 u8 8) u39 39)⟩,⟨Z1350,(R (R Z5183 u14 14) u78 78),Z1350,Z1350⟩,⟨Z2230,Z6010,Z2230,Z2230⟩,⟨(R u113 Z2921 113),Z6751,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z564,(R (R Z4178 u14 14) u78 78),(R (R Z7697 u28 28) u104 104),Z564⟩,⟨(R u93 Z1493 93),Z5309,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2421 109),Z6194,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3052,Z6887,Z3052,Z3052⟩⟩,⟨⟨(R u84 Z1021 84),Z4502,(R Z7810 u104 104),(R u84 Z1021 84)⟩,⟨Z1730,Z5574,Z1730,Z1730⟩,⟨(R u49 Z2591 49),Z6438,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3353,(R (R Z7117 u64 64) u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3672,Z7356,(R u1 Z99 1)⟩,⟨Z1216,(R (R Z5124 u14 14) u78 78),Z1216,Z1216⟩,⟨(R Z1976 u104 104),Z5775,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2796,(R Z6616 u104 104),Z2796,Z2796⟩⟩,⟨⟨(R u103 Z346 103),Z3874,(R (R Z7605 u44 44) u104 104),(R u103 Z346 103)⟩,⟨(R Z1384 u28 28),Z5218,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R Z2293 u76 76),Z6062,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z2970,(R Z6799 u44 44),Z2970,Z2970⟩⟩,⟨⟨(R Z748 u16 16),Z4220,(R (R (R Z7726 u28 28) u64 64) u128 128),(R Z748 u16 16)⟩,⟨(R u93 Z1530 93),Z5449,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2505 49),(R (R Z6232 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3100 u128 128),(R (R Z6958 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u84 Z1038 84),(R Z4596 u106 106),(R (R Z7836 u64 64) u128 128),(R u84 Z1038 84)⟩,⟨(R Z1788 u39 39),Z5603,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2652 u20 20),Z6470,(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨Z3463,(R Z7180 u104 104),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z139,Z3722,(R (R (R Z7382 u44 44) u64 64) u128 128),Z139⟩,⟨(R u72 Z1241 72),(R (R Z5142 u14 14) u78 78),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z2047,(R Z5848 u106 106),Z2047,Z2047⟩,⟨Z2831,Z6654,Z2831,Z2831⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4131 u14 14) u78 78),Z7646,(R u65 Z446 65)⟩,⟨Z1412,Z5247,Z1412,Z1412⟩,⟨(R u109 Z2318 109),Z6101,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3002,(R Z6833 u28 28),Z3002,Z3002⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4354,(R Z7749 u44 44),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1580 93),Z5505,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2522,(R (R Z6290 u64 64) u128 128),Z2522,Z2522⟩,⟨(R Z3182 u64 64),(R Z7010 u104 104),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z1107,Z4726,Z1107,Z1107⟩,⟨Z1828,Z5652,Z1828,Z1828⟩,⟨(R u84 Z2672 84),(R Z6510 u28 28),(R u84 Z2672 84),(R u84 Z2672 84)⟩,⟨Z3531,(R Z7239 u28 28),Z3531,Z3531⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39518 ok39518)
