import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s39813 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326217) (lf 140751448047696) (lf 57349)) (node (lf 119307280490633) (lf 756690508969115664) (lf 119307280490633) (lf 119307280490633)) (node (lf 1564843) (lf 7896026213243641315372) (lf 1564843) (lf 1564843)) (node (lf 2056403) (lf 14496235547) (lf 2056403) (lf 2056403))) (node (node (lf 1188959098322862084) (lf 3473723) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 125905424130181) (lf 7895909108658213191704) (lf 125905424130181) (lf 125905424130181)) (node (lf 1613893) (lf 117660629778496) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 138004547862576) (lf 1876069) (lf 1876069))) (node (node (lf 2080514063) (lf 3309929) (lf 2080514063) (lf 2080514063)) (node (lf 7449403407) (lf 918826693429919772) (lf 7449403407) (lf 7449403407)) (node (lf 8707800064226900869260) (lf 698140415009931276) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523735147) (lf 1130538760896692312) (lf 8523735147) (lf 8523735147))) (node (node (lf 117110136316053) (lf 864780749256523806) (lf 117110136316053) (lf 117110136316053)) (node (lf 93696104730989123407855654) (lf 7527136360068471586846) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9003002018649834291348) (lf 738675560972320788) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577896633) (lf 82473304375316) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 1597587) (lf 3490073) (lf 1098968476816900132) (lf 1597587)) (node (lf 1269899) (lf 9371657637358869921808) (lf 1269899) (lf 1269899)) (node (lf 11658630518499183001628) (lf 117659287601196) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 6510338079) (lf 17181925504) (lf 6510338079) (lf 6510338079))) (node (node (lf 92919001391241) (lf 3162439) (lf 92919001391241) (lf 92919001391241)) (node (lf 127004935774343) (lf 1008898685709058072) (lf 127004935774343) (lf 127004935774343)) (node (lf 15503909063) (lf 139652339056726) (lf 15503909063) (lf 15503909063)) (node (lf 15369543845) (lf 1130537659237564472) (lf 15369543845) (lf 15369543845))) (node (node (lf 44531361898509) (lf 3219847) (lf 44531361898509) (lf 44531361898509)) (node (lf 3691405331) (lf 9371756723147742019612) (lf 3691405331) (lf 3691405331)) (node (lf 12322920488879407022094) (lf 972862741059141644) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 7986913395) (lf 1153059509691744372) (lf 7986913395) (lf 7986913395))) (node (node (lf 47830836371475) (lf 112163273637964) (lf 47830836371475) (lf 47830836371475)) (node (lf 9076653868811560468630) (lf 810742502201393196) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441649815) (lf 1130533258775068692) (lf 119311441649815) (lf 119311441649815)) (node (lf 1007723) (lf 118757322850326) (lf 1007723) (lf 1007723)))) (node (node (node (lf 13221568645) (lf 3227941) (lf 140746079141936) (lf 13221568645)) (node (lf 34636696838159) (lf 94567664025616) (lf 34636696838159) (lf 34636696838159)) (node (lf 516127) (lf 9371864822732938641460) (lf 516127) (lf 516127)) (node (lf 1585320401457315920) (lf 1130504672680280102) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 42333143965709) (lf 3375445) (lf 42333143965709) (lf 42333143965709)) (node (lf 1400875) (lf 8264961083723387158552) (lf 1400875) (lf 1400875)) (node (lf 118760544960648) (lf 1130481580922486792) (lf 118760544960648) (lf 118760544960648)) (node (lf 15503777959) (lf 1107993270875504708) (lf 15503777959) (lf 15503777959))) (node (node (lf 114908697059465) (lf 92369916657680) (lf 114908697059465) (lf 114908697059465)) (node (lf 93091568025198314593337380) (lf 8265096193911231774748) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7718215763) (lf 675618017685717006) (lf 7718215763) (lf 7718215763)) (node (lf 16443662517) (lf 639588116121894924) (lf 16443662517) (lf 16443662517))) (node (node (lf 118208171532423) (lf 12080930868) (lf 118208171532423) (lf 118208171532423)) (node (lf 12416639129) (lf 1008906383364194358) (lf 12416639129) (lf 12416639129)) (node (lf 1549287205854937112) (lf 1130512368188047382) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 2105473) (lf 130852890460196) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2617434119) (lf 3522863) (lf 2617434119) (lf 2617434119)) (node (lf 417827) (lf 105562780467216) (lf 417827) (lf 417827)) (node (lf 11806492703664705568816) (lf 116560447045686) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 942183) (lf 1130537658029604902) (lf 942183) (lf 942183))) (node (node (lf 112710479126669) (lf 3539291) (lf 112710479126669) (lf 112710479126669)) (node (lf 103915460010125) (lf 9371909843336049639448) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388872717) (lf 1130512367248523272) (lf 44535388872717) (lf 44535388872717)) (node (lf 59930162339885) (lf 1107994368239648838) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 15944596496403) (lf 878307490654584856) (lf 15944596496403) (lf 15944596496403)) (node (lf 9002857885867424759972) (lf 7084324430306089467934) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544182333624451366932) (lf 1130517865209397262) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16577880279) (lf 9445408583757311688718) (lf 16577880279) (lf 16577880279))) (node (node (lf 31337759285257) (lf 14362001475) (lf 31337759285257) (lf 31337759285257)) (node (lf 1007677) (lf 1008923975550238806) (lf 1007677) (lf 1007677)) (node (lf 1007711) (lf 1269808) (lf 1007711) (lf 1007711)) (node (lf 3187075) (lf 12348883000) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138821) (lf 3195149) (lf 16509747304) (lf 1138821)) (node (lf 972878684850667668) (lf 7526974222785304559632) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 2056371) (lf 7822284272944942678060) (lf 2056371) (lf 2056371)) (node (lf 9224371956932425629850) (lf 1269864) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 84122371432583) (lf 3350935) (lf 84122371432583) (lf 84122371432583)) (node (lf 125906229436549) (lf 6346391613663047041048) (lf 125906229436549) (lf 125906229436549)) (node (lf 11953940565910645915652) (lf 139650862661696) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047258149) (lf 135250333057072) (lf 7047258149) (lf 7047258149))) (node (node (lf 253967) (lf 3244397) (lf 253967) (lf 253967)) (node (lf 11142328850567661961230) (lf 7084324429206577840156) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 5436432455) (lf 747682759690207244) (lf 5436432455) (lf 5436432455)) (node (lf 17114718439) (lf 130852286480488) (lf 17114718439) (lf 17114718439))) (node (node (lf 117110136283269) (lf 963877533244899358) (lf 117110136283269) (lf 117110136283269)) (node (lf 93696104730988573316399126) (lf 105563719991326) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 65426915254343) (lf 828747553519894548) (lf 65426915254343) (lf 65426915254343)) (node (lf 17248985305) (lf 101165002326036) (lf 17248985305) (lf 17248985305)))) (node (node (node (lf 1409359877) (lf 3440925) (lf 8781532974780047196196) (lf 1409359877)) (node (lf 1279055281468424212) (lf 864783497096069136) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 12685058221) (lf 139649520484396) (lf 12685058221) (lf 12685058221)) (node (lf 1040479) (lf 882795697320525860) (lf 1040479) (lf 1040479))) (node (node (lf 6198790635083801870468) (lf 3342663) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1035920284480454790) (lf 7084324427007554584600) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14027382981) (lf 137998775836694) (lf 14027382981) (lf 14027382981)) (node (lf 7986815079) (lf 1130512371275055172) (lf 7986815079) (lf 7986815079))) (node (node (lf 26939175837705) (lf 3408255) (lf 26939175837705) (lf 26939175837705)) (node (lf 12148170899) (lf 100066027552796) (lf 12148170899) (lf 12148170899)) (node (lf 5436448785) (lf 1062934733606715404) (lf 5436448785) (lf 5436448785)) (node (lf 16577880275) (lf 9127198728) (lf 16577880275) (lf 16577880275))) (node (node (lf 100615582834835) (lf 1376291) (lf 100615582834835) (lf 100615582834835)) (node (lf 35737953558553) (lf 954857690277511212) (lf 35737953558553) (lf 35737953558553)) (node (lf 9076798002144061571270) (lf 1130538756333289492) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2089087) (lf 134150485868566) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11074183301) (lf 3162407) (lf 11074183301) (lf 11074183301)) (node (lf 10551960982613777399830) (lf 7527082309176361648144) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575583) (lf 117659824472116) (lf 12953575583) (lf 12953575583)) (node (lf 123710025179345) (lf 1130512369261789222) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 80999653353768227677749252) (lf 3359063) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1053936882281627786) (lf 7822284261949826400280) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 7181279307) (lf 10402988040) (lf 7181279307) (lf 7181279307)) (node (lf 197919140266084) (lf 1130517868967493702) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 936828446616682632) (lf 878296495001272336) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 99517816152213) (lf 9371909845535072895004) (lf 99517816152213) (lf 99517816152213)) (node (lf 14295916691) (lf 738675560569667598) (lf 14295916691) (lf 14295916691)) (node (lf 16443416757) (lf 9395634188) (lf 16443416757) (lf 16443416757))) (node (node (lf 7895918115861830975622) (lf 954863182198366262) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101716973658265) (lf 954868685393788992) (lf 101716973658265) (lf 101716973658265)) (node (lf 119311441764505) (lf 1130533258909286422) (lf 119311441764505) (lf 119311441764505)) (node (lf 1729453183866765376) (lf 130853024677926) (lf 1729453183866765376) (lf 1729453183866765376)))) (node (node (node (lf 10134560903) (lf 3424565) (lf 10134560903) (lf 10134560903)) (node (lf 1466531) (lf 112159850332176) (lf 1466531) (lf 1466531)) (node (lf 1153027620231151800) (lf 123157516910646) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 106994141370981130044981282) (lf 138001057775664) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 112711552835717) (lf 3440993) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062952877763674276) (lf 6346391615862070296604) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12248998395249496195084) (lf 1062934733338279944) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1639370194860736556) (lf 114359612014672) (lf 1639370194860736556) (lf 1639370194860736556))) (node (node (lf 46732801187861) (lf 13087473688) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857885867424645268) (lf 9371720695450234617886) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704470319301) (lf 137998239596558) (lf 134704470319301) (lf 134704470319301)) (node (lf 17114783927) (lf 107761669537806) (lf 17114783927) (lf 17114783927))) (node (node (lf 10330428896601853558792) (lf 15033172035) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1007679) (lf 1144037461929738336) (lf 1007679) (lf 1007679)) (node (lf 614427) (lf 16845832248) (lf 614427) (lf 614427)) (node (lf 3285391) (lf 118760409858116) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138823) (lf 3457297) (lf 135256305746036) (lf 1138823)) (node (lf 1269787) (lf 9371648630159615164432) (lf 1269787) (lf 1269787)) (node (lf 9224227824150015983770) (lf 9371810775139363586092) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14832804045) (lf 15973179502) (lf 14832804045) (lf 14832804045))) (node (node (lf 10268778631) (lf 3473729) (lf 10268778631) (lf 10268778631)) (node (lf 8412526037914533249156) (lf 7895918115857467949080) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15369674949) (lf 9371909871923351961676) (lf 15369674949) (lf 15369674949)) (node (lf 7852564549) (lf 1130511270958104632) (lf 7852564549) (lf 7852564549))) (node (node (lf 711647915559436422) (lf 3195253) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 3288702993) (lf 8264916049926136627228) (lf 3288702993) (lf 3288702993)) (node (lf 7449747471) (lf 828747552983023628) (lf 7449747471) (lf 7449747471)) (node (lf 17248936145) (lf 140754333728872) (lf 17248936145) (lf 17248936145))) (node (node (lf 7822230218758660702340) (lf 13087522846) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135802102669463) (lf 7896161313535881281566) (lf 135802102669463) (lf 135802102669463)) (node (lf 47834326425623) (lf 891797948303196180) (lf 47834326425623) (lf 47834326425623)) (node (lf 140753999134936) (lf 135249863294996) (lf 140753999134936) (lf 140753999134936)))) (node (node (node (lf 2483134469) (lf 3359007) (lf 101162049536048) (lf 2483134469)) (node (lf 121508719730837) (lf 1008898685172187152) (lf 121508719730837) (lf 121508719730837)) (node (lf 1564735) (lf 9371765743541136310324) (lf 1564735) (lf 1564735)) (node (lf 17114603743) (lf 90170356203556) (lf 17114603743) (lf 17114603743))) (node (node (lf 13624254603) (lf 3490125) (lf 13624254603) (lf 13624254603)) (node (lf 92919941079177) (lf 9371720692151699734552) (lf 92919941079177) (lf 92919941079177)) (node (lf 14027382921) (lf 138001057775643) (lf 14027382921) (lf 14027382921)) (node (lf 7986798663) (lf 107762542248004) (lf 7986798663) (lf 7986798663))) (node (node (lf 10035244958226898321416) (lf 3539327) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 8929043885775664726162) (lf 7896071240443822080028) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14027432081) (lf 1098963530625744908) (lf 14027432081) (lf 14027432081)) (node (lf 2007157) (lf 140746616209416) (lf 2007157) (lf 2007157))) (node (node (lf 118208171548823) (lf 139649252048931) (lf 118208171548823) (lf 118208171548823)) (node (lf 101717107974313) (lf 819754099502661684) (lf 101717107974313) (lf 101717107974313)) (node (lf 9076798002144061472918) (lf 747682760361295894) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 115457138711704186634616894) (lf 9445561710542689075222) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1105927) (lf 3391789) (lf 1105927) (lf 1105927)) (node (lf 855771350710796430) (lf 7084369458605781860368) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 17114325151) (lf 7527136373262611120182) (lf 17114325151) (lf 17114325151)) (node (lf 1153045214564942032) (lf 1130522264866586662) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 112709673787531) (lf 3490135) (lf 112709673787531) (lf 112709673787531)) (node (lf 33538393350181) (lf 9371810764144247308312) (lf 33538393350181) (lf 33538393350181)) (node (lf 13758980235) (lf 1130494775062216712) (lf 13758980235) (lf 13758980235)) (node (lf 7449976939) (lf 108859906392134) (lf 7449976939) (lf 7449976939))) (node (node (lf 82814444134824463330082835) (lf 954842291477438480) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 103916265447573) (lf 810740302507048990) (lf 103916265447573) (lf 103916265447573)) (node (lf 1744981) (lf 828740400520060942) (lf 1744981) (lf 1744981)) (node (lf 69826975260759) (lf 135249326424076) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 7896026205551422750854) (lf 1008911876090257472) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953526441) (lf 1144019869743693888) (lf 12953526441) (lf 12953526441)) (node (lf 15101272277) (lf 1130537656955863062) (lf 15101272277) (lf 15101272277)) (node (lf 17249067233) (lf 13959299120) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 11208351879) (lf 3424567) (lf 11208351879) (lf 11208351879)) (node (lf 10773348927599370608674) (lf 117657408552976) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 565315) (lf 8265060184905422045248) (lf 565315) (lf 565315)) (node (lf 1876163) (lf 138001997414448) (lf 1876163) (lf 1876163))) (node (node (lf 7527046280383705464964) (lf 3539297) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1062952877763625100) (lf 7526983236581629083676) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 121510062301381) (lf 1130537656016338952) (lf 121510062301381) (lf 121510062301381)) (node (lf 130307900154029) (lf 1130537660848177232) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 99516339626131) (lf 878296495806578716) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424767508531) (lf 7896017198347805163550) (lf 65424767508531) (lf 65424767508531)) (node (lf 134704738771093) (lf 1130534357884059662) (lf 134704738771093) (lf 134704738771093)) (node (lf 140204310421719) (lf 9530310670) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10330573028832560971784) (lf 17047249022) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 352283) (lf 7527082324569524437036) (lf 352283) (lf 352283)) (node (lf 1810635) (lf 16845930564) (lf 1810635) (lf 1810635)) (node (lf 3449251) (lf 130855172161606) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204363) (lf 3391763) (lf 828752495148138532) (lf 1204363)) (node (lf 221195) (lf 7084261372214724771856) (lf 221195) (lf 221195)) (node (lf 4362575901) (lf 9371864818334892130348) (lf 4362575901) (lf 4362575901)) (node (lf 1826911) (lf 16510050422) (lf 1826911) (lf 1826911))) (node (node (lf 9731907717) (lf 3195205) (lf 9731907717) (lf 9731907717)) (node (lf 6912663591) (lf 864783497632940056) (lf 6912663591) (lf 6912663591)) (node (lf 8412670172895966150788) (lf 9371909876321398472788) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676933) (lf 1130522266074546232) (lf 15906676933) (lf 15906676933))) (node (node (lf 86871016292486) (lf 3162487) (lf 86871016292486) (lf 86871016292486)) (node (lf 1466419) (lf 7527082315773431414812) (lf 1466419) (lf 1466419)) (node (lf 7449665551) (lf 891797947766325260) (lf 7449665551) (lf 7449665551)) (node (lf 15973843152) (lf 1153059509154873452) (lf 15973843152) (lf 15973843152))) (node (node (lf 30238247673875) (lf 107214464679988) (lf 30238247673875) (lf 30238247673875)) (node (lf 9076653869361651925158) (lf 9371909846634584522782) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215151174) (lf 972862741596012564) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140753998905528) (lf 10066722838) (lf 140753998905528) (lf 140753998905528)))) (node (node (node (lf 4630814725) (lf 3490079) (lf 1107986671322202160) (lf 4630814725)) (node (lf 990895282651873428) (lf 7084324422609508073488) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8523358271) (lf 105565196386356) (lf 8523358271) (lf 8523358271)) (node (lf 17114587295) (lf 1098968479434702884) (lf 17114587295) (lf 17114587295))) (node (node (lf 1155085) (lf 3440975) (lf 1155085) (lf 1155085)) (node (lf 92919873962120) (lf 98966247473176) (lf 92919873962120) (lf 92919873962120)) (node (lf 14564237449) (lf 138005084799003) (lf 14564237449) (lf 14564237449)) (node (lf 16040911047) (lf 1071964473856475204) (lf 16040911047) (lf 16040911047))) (node (node (lf 10035389090457605750792) (lf 878285499884830736) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 31339638464533) (lf 7822338307344378200092) (lf 31339638464533) (lf 31339638464533)) (node (lf 1712273) (lf 1153059502712422412) (lf 1712273) (lf 1712273)) (node (lf 1675403390463148084) (lf 882780300735184904) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 100615985488019) (lf 918828892922937388) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115288719513) (lf 12080971828) (lf 106115288719513) (lf 106115288719513)) (node (lf 48934106603545) (lf 1130504671606538262) (lf 48934106603545) (lf 48934106603545)) (node (lf 9445881521099734106302) (lf 114360215797796) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 4764803079) (lf 3408175) (lf 4764803079) (lf 4764803079)) (node (lf 8191210140077751713934) (lf 9371765723749927010320) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11806208975238779568176) (lf 105565330604086) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 876645) (lf 1130533259983028262) (lf 876645) (lf 876645))) (node (node (lf 86321394720901) (lf 3391835) (lf 86321394720901) (lf 86321394720901)) (node (lf 59926403915789) (lf 9371864807339775852568) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535388921925) (lf 1130504670667014152) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040943787) (lf 1071965573368102982) (lf 16040943787) (lf 16040943787))) (node (node (lf 12013723795) (lf 13087408144) (lf 12013723795) (lf 12013723795)) (node (lf 103915996881045) (lf 11275583518) (lf 103915996881045) (lf 103915996881045)) (node (lf 48933972254741) (lf 1130511268139532302) (lf 48933972254741) (lf 48933972254741)) (node (lf 69826975162423) (lf 82472901722126) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 48929945346069) (lf 13690830915) (lf 48929945346069) (lf 48929945346069)) (node (lf 516157) (lf 963886879764824148) (lf 516157) (lf 516157)) (node (lf 1843417) (lf 11006861348) (lf 1843417) (lf 1843417)) (node (lf 2105537) (lf 15972810800) (lf 2105537) (lf 2105537)))) (node (node (node (lf 13356032135) (lf 3178809) (lf 13356032135) (lf 13356032135)) (node (lf 95119098552453) (lf 6641530511643681980440) (lf 95119098552453) (lf 95119098552453)) (node (lf 1614019) (lf 8265096213702441074752) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 138003205521456) (lf 1990891) (lf 1990891))) (node (node (lf 1171471) (lf 3178857) (lf 1171471) (lf 1171471)) (node (lf 7449485351) (lf 9371657643955939688476) (lf 7449485351) (lf 7449485351)) (node (lf 121509793800333) (lf 698136016963354636) (lf 121509793800333) (lf 121509793800333)) (node (lf 130307497500845) (lf 1130533263338471512) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 99516339658901) (lf 13087506460) (lf 99516339658901) (lf 99516339658901)) (node (lf 65424633258023) (lf 7084369466302363254814) (lf 65424633258023) (lf 65424633258023)) (node (lf 8117540287063797563540) (lf 1153059502846640142) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 140204310192311) (lf 828740400520232974) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 101715094462601) (lf 7084234350616960499728) (lf 101715094462601) (lf 101715094462601)) (node (lf 1548459) (lf 9371756731943835041836) (lf 1548459) (lf 1548459)) (node (lf 1827019) (lf 16845946950) (lf 1827019) (lf 1827019)) (node (lf 3383707) (lf 13959495760) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 90119) (lf 3358987) (lf 135254426697816) (lf 90119)) (node (lf 119309428007061) (lf 6346382602065745772560) (lf 119309428007061) (lf 119309428007061)) (node (lf 1564827) (lf 100067101294636) (lf 1564827) (lf 1564827)) (node (lf 1728667) (lf 14496784472) (lf 1728667) (lf 1728667))) (node (node (lf 1188963496369373188) (lf 3506491) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 99517413499013) (lf 8264843990133075312664) (lf 99517413499013) (lf 99517413499013)) (node (lf 46734412128261) (lf 9371909865326282195008) (lf 46734412128261) (lf 46734412128261)) (node (lf 7315726437) (lf 130852286480432) (lf 7315726437) (lf 7315726437))) (node (node (lf 139279) (lf 3342697) (lf 139279) (lf 139279)) (node (lf 11142112670088564097038) (lf 11275567132) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 8707854109071898132620) (lf 1130485979237498892) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523735143) (lf 1153059507812696152) (lf 8523735143) (lf 8523735143))) (node (node (lf 99516339626117) (lf 878307491057238046) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104730989123407855638) (lf 7822284265248361283614) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761367) (lf 747682760227078164) (lf 1761367) (lf 1761367)) (node (lf 17249001689) (lf 90169885884436) (lf 17249001689) (lf 17249001689)))) (node (node (node (lf 7158066364012550996100) (lf 3522841) (lf 1107975676205858852) (lf 7158066364012550996100)) (node (lf 1286173) (lf 774711504548495376) (lf 1286173) (lf 1286173)) (node (lf 12953559221) (lf 9371909854331165917228) (lf 12953559221) (lf 12953559221)) (node (lf 778327) (lf 747687708499165220) (lf 778327) (lf 778327))) (node (node (lf 10268844169) (lf 3211591) (lf 10268844169) (lf 10268844169)) (node (lf 127005875298439) (lf 11275534360) (lf 127005875298439) (lf 127005875298439)) (node (lf 14430036103) (lf 139653010145376) (lf 14430036103) (lf 14430036103)) (node (lf 1099008066820014244) (lf 1130538758749208632) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 26939175854089) (lf 3416479) (lf 26939175854089) (lf 26939175854089)) (node (lf 7717969971) (lf 7084369465202851627036) (lf 7717969971) (lf 7717969971)) (node (lf 12322920488879004368910) (lf 1130522263121756172) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 16577896691) (lf 76974940848136) (lf 16577896691) (lf 16577896691))) (node (node (lf 47832446984211) (lf 117659019165731) (lf 47832446984211) (lf 47832446984211)) (node (lf 1515577) (lf 819749701456150572) (lf 1515577) (lf 1515577)) (node (lf 135804250415255) (lf 1071941933398343700) (lf 135804250415255) (lf 135804250415255)) (node (lf 2089211) (lf 10067181590) (lf 2089211) (lf 2089211)))) (node (node (node (lf 10000375941) (lf 3260709) (lf 891820485338775620) (lf 10000375941)) (node (lf 52228882882575) (lf 9371720687753653223440) (lf 52228882882575) (lf 52228882882575)) (node (lf 1040447) (lf 7896161325630509187124) (lf 1040447) (lf 1040447)) (node (lf 1585337444088922200) (lf 882796796832153638) (lf 1585337444088922200) (lf 1585337444088922200))) (node (node (lf 42334217707533) (lf 3391829) (lf 42334217707533) (lf 42334217707533)) (node (lf 368683) (lf 100065759117336) (lf 368683) (lf 368683)) (node (lf 118761216065672) (lf 698139315229851656) (lf 118761216065672) (lf 118761216065672)) (node (lf 1108016365720617126) (lf 1130538759554515012) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 114908697043081) (lf 107213659176976) (lf 114908697043081) (lf 114908697043081)) (node (lf 93091568025198314593337364) (lf 116558702215196) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7718232147) (lf 1130485979371716622) (lf 7718232147) (lf 7718232147)) (node (lf 134706483601589) (lf 81373255860236) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 118209782210711) (lf 12080144436) (lf 118209782210711) (lf 118209782210711)) (node (lf 106115288703145) (lf 12215189558) (lf 106115288703145) (lf 106115288703145)) (node (lf 1549291054346960920) (lf 1130517865746268182) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 70927023611969) (lf 135250937036836) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 4764917767) (lf 3244337) (lf 4764917767) (lf 4764917767)) (node (lf 1351843) (lf 9371810759746200797200) (lf 1351843) (lf 1351843)) (node (lf 11806492703664571351088) (lf 9371900852629469298742) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 843843) (lf 1107976778201088038) (lf 843843) (lf 843843))) (node (node (lf 112711552868493) (lf 3318163) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304812884133) (lf 123155503644696) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928820162573) (lf 1130517864806744072) (lf 59928820162573) (lf 59928820162573)) (node (lf 1639370194860933196) (lf 1130538759688732742) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 29139004497941) (lf 10200834072) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857885867424759956) (lf 7822194193255813709854) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12544308436063486623764) (lf 972862741193359374) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16577880247) (lf 90169483231246) (lf 16577880247) (lf 16577880247))) (node (node (lf 48929945329673) (lf 14362894422) (lf 48929945329673) (lf 48929945329673)) (node (lf 516147) (lf 14362673238) (lf 516147) (lf 516147)) (node (lf 778267) (lf 1007664) (lf 778267) (lf 778267)) (node (lf 3195139) (lf 135252279214136) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204357) (lf 3244301) (lf 17180917864) (lf 1204357)) (node (lf 7969822186296669536392) (lf 7822122127965194256400) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1400987) (lf 7896071249239915102252) (lf 1400987) (lf 1400987)) (node (lf 15101305045) (lf 2056296) (lf 15101305045) (lf 15101305045))) (node (node (lf 92918464454791) (lf 3375425) (lf 92918464454791) (lf 92918464454791)) (node (lf 6641602578041397330052) (lf 7084261376612771282968) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14295867589) (lf 116561923440716) (lf 14295867589) (lf 14295867589)) (node (lf 7852630117) (lf 138005219033136) (lf 7852630117) (lf 7852630117))) (node (node (lf 87420906365067) (lf 3309933) (lf 87420906365067) (lf 87420906365067)) (node (lf 11142328850567661928462) (lf 7527046286976412385308) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 7449747531) (lf 1130494775330652172) (lf 7449747531) (lf 7449747531)) (node (lf 139654017663206) (lf 138004682096744) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 6641530511650192507012) (lf 1008893184392585246) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 105015777091751) (lf 9371810767442782191646) (lf 105015777091751) (lf 105015777091751)) (node (lf 48934106488855) (lf 1130504671472320532) (lf 48934106488855) (lf 48934106488855)) (node (lf 17248985273) (lf 114359142055956) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 2483101701) (lf 3473693) (lf 1071946878650482724) (lf 2483101701)) (node (lf 1279055281468424204) (lf 918826692624613392) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 12685058205) (lf 7527091336166825705524) (lf 12685058205) (lf 12685058205)) (node (lf 778271) (lf 891802896575283236) (lf 778271) (lf 778271))) (node (node (lf 1006739467) (lf 3375437) (lf 1006739467) (lf 1006739467)) (node (lf 8486322021408760414342) (lf 7527046284777389129752) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14564253893) (lf 2056219) (lf 14564253893) (lf 14564253893)) (node (lf 7047274567) (lf 936856485035114564) (lf 7047274567) (lf 7047274567))) (node (node (lf 44531361882121) (lf 3441023) (lf 44531361882121) (lf 44531361882121)) (node (lf 16308936883) (lf 9371765730346996776988) (lf 16308936883) (lf 16308936883)) (node (lf 6510223377) (lf 1130533258238197772) (lf 6510223377) (lf 6510223377)) (node (lf 16577880243) (lf 114358336749576) (lf 16577880243) (lf 16577880243))) (node (node (lf 118207768879251) (lf 1376419) (lf 118207768879251) (lf 118207768879251)) (node (lf 35737953542169) (lf 963864889532268588) (lf 35737953542169) (lf 35737953542169)) (node (lf 8191327264458147414166) (lf 10067337238) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 70927023792239) (lf 135249997512726) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 13221666949) (lf 3309863) (lf 13221666949) (lf 13221666949)) (node (lf 10551960982613777399822) (lf 7822230214356251344912) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17114341567) (lf 9371909858729212428340) (lf 17114341567) (lf 17114341567)) (node (lf 141302345441489) (lf 936839992360697894) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 81000834017446539126980612) (lf 3408215) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 7896071238244798824472) (lf 1417261) (lf 1417261)) (node (lf 5167996939) (lf 16845438984) (lf 5167996939) (lf 5167996939)) (node (lf 197919140266084) (lf 972886381565771846) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 114358941237388) (lf 864780748316999696) (lf 114358941237388) (lf 114358941237388)) (node (lf 134702322573477) (lf 123155772080156) (lf 134702322573477) (lf 134702322573477)) (node (lf 16309215443) (lf 747682759824424974) (lf 16309215443) (lf 16309215443)) (node (lf 134705544077493) (lf 101164465455116) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 7896026205551489900690) (lf 12215148598) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12416622761) (lf 963875884648546368) (lf 12416622761) (lf 12416622761)) (node (lf 1777879) (lf 1071941933532561430) (lf 1777879) (lf 1777879)) (node (lf 2105599) (lf 135251071254566) (lf 2105599) (lf 2105599)))) (node (node (node (lf 11208302727) (lf 3522869) (lf 11208302727) (lf 11208302727)) (node (lf 1351717) (lf 9371864802941729341456) (lf 1351717) (lf 1351717)) (node (lf 140750441922748) (lf 139650191573046) (lf 140750441922748) (lf 140750441922748)) (node (lf 1892581) (lf 107762541953072) (lf 1892581) (lf 1892581))) (node (node (lf 112711552966797) (lf 3473761) (lf 112711552966797) (lf 112711552966797)) (node (lf 1062944631225090188) (lf 6641539521041959993372) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12249124497688531386380) (lf 1130533257969762312) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1639370194458083372) (lf 138002668781648) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 86321931657363) (lf 92369916755996) (lf 86321931657363) (lf 86321931657363)) (node (lf 1499191) (lf 6715425577628246376478) (lf 1499191) (lf 1499191)) (node (lf 121510599237781) (lf 1062934733740933134) (lf 121510599237781) (lf 121510599237781)) (node (lf 16577781975) (lf 108861181181966) (lf 16577781975) (lf 16577781975))) (node (node (lf 10330573028832560988180) (lf 15033983072) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 417835) (lf 17047027838) (lf 417835) (lf 417835)) (node (lf 12765696389844098957338) (lf 13153894427) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 3293443) (lf 135253084520516) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204359) (lf 3490065) (lf 140753863966836) (lf 1204359)) (node (lf 237595) (lf 756691608480759824) (lf 237595) (lf 237595)) (node (lf 1548349) (lf 7822338316140471222316) (lf 1548349) (lf 1548349)) (node (lf 14832803997) (lf 16846274670) (lf 14832803997) (lf 14832803997))) (node (node (lf 11342520455) (lf 3506497) (lf 11342520455) (lf 11342520455)) (node (lf 8412526040113556504708) (lf 86871619387416) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14295801989) (lf 123158993305676) (lf 14295801989) (lf 14295801989)) (node (lf 7852564517) (lf 891813891691561016) (lf 7852564517) (lf 7852564517))) (node (node (lf 79174434898054) (lf 3228021) (lf 79174434898054) (lf 79174434898054)) (node (lf 4362477585) (lf 94568469331996) (lf 4362477585) (lf 4362477585)) (node (lf 7449698375) (lf 1130504670935449612) (lf 7449698375) (lf 7449698375)) (node (lf 17248919761) (lf 1071986464089030764) (lf 17248919761) (lf 17248919761))) (node (node (lf 7822230220957683957892) (lf 1144021518340046878) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135801968418967) (lf 116558836432926) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426781003799) (lf 1130512368053829652) (lf 65426781003799) (lf 65426781003799)) (node (lf 140753999134904) (lf 140747421515796) (lf 140753999134904) (lf 140753999134904)))) (node (node (node (lf 4630618117) (lf 3408159) (lf 1062950674377408560) (lf 4630618117)) (node (lf 121508719730829) (lf 11275468816) (lf 121508719730829) (lf 121508719730829)) (node (lf 4362592311) (lf 7527136372163099492404) (lf 4362592311) (lf 4362592311)) (node (lf 15101321375) (lf 1062939682415673380) (lf 15101321375) (lf 15101321375))) (node (node (lf 11476787339) (lf 3539277) (lf 11476787339) (lf 11476787339)) (node (lf 101716168319113) (lf 7084360455804573614104) (lf 101716168319113) (lf 101716168319113)) (node (lf 14564253833) (lf 107762542403652) (lf 14564253833) (lf 14564253833)) (node (lf 7986798631) (lf 138001863475268) (lf 7986798631) (lf 7986798631))) (node (node (lf 10035389073414974177288) (lf 3211649) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1482805) (lf 8265006121918684200988) (lf 1482805) (lf 1482805)) (node (lf 15101206733) (lf 1130537656284774412) (lf 15101206733) (lf 15101206733)) (node (lf 64329148440629) (lf 828737101985349640) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 100615582834823) (lf 810742501865848876) (lf 100615582834823) (lf 100615582834823)) (node (lf 101717107974297) (lf 918833291304992820) (lf 101717107974297) (lf 101717107974297)) (node (lf 9076798001593970114710) (lf 1130494776001740822) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 115457138711704186097745982) (lf 7674737329858134196246) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 1006706695) (lf 3457325) (lf 1006706695) (lf 1006706695)) (node (lf 999886538786652302) (lf 7527091316375616405520) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1144019871287656606) (lf 7822284278442500816950) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1153045214564909264) (lf 91269867831334) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 95118293049483) (lf 3539287) (lf 95118293049483) (lf 95118293049483)) (node (lf 26941055082509) (lf 7822338305145354944536) (lf 26941055082509) (lf 26941055082509)) (node (lf 15772246155) (lf 85221278351368) (lf 15772246155) (lf 15772246155)) (node (lf 109412288176133265261412394) (lf 138001997692998) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 10134659219) (lf 963877532305375248) (lf 10134659219) (lf 10134659219)) (node (lf 101716973625493) (lf 819747501761806366) (lf 101716973625493) (lf 101716973625493)) (node (lf 48933972369477) (lf 828740405016592398) (lf 48933972369477) (lf 48933972369477)) (node (lf 69826975260727) (lf 140746884644876) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1253401) (lf 12886237248) (lf 1253401) (lf 1253401)) (node (lf 12953526425) (lf 954875282463555660) (lf 12953526425) (lf 12953526425)) (node (lf 1777877) (lf 1130538756467507222) (lf 1777877) (lf 1777877)) (node (lf 17249067201) (lf 14496235568) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 13355835527) (lf 3473719) (lf 13355835527) (lf 13355835527)) (node (lf 10773348923200854310916) (lf 123154966773776) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 581699) (lf 112163071557696) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 114359611818032) (lf 1925351) (lf 1925351))) (node (node (lf 7527046286980976582794) (lf 3162467) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3288686631) (lf 7822131141761518780444) (lf 3288686631) (lf 3288686631)) (node (lf 130306155323589) (lf 1107970729612066824) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906676941) (lf 1130538760359821392) (lf 15906676941) (lf 15906676941))) (node (node (lf 117108525670547) (lf 918841536836894748) (lf 117108525670547) (lf 117108525670547)) (node (lf 31339772698647) (lf 8264952079822667284510) (lf 31339772698647) (lf 31339772698647)) (node (lf 134705007206597) (lf 1098963530759962638) (lf 134705007206597) (lf 134705007206597)) (node (lf 140204310421687) (lf 129751902421006) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 84122774184073) (lf 5829855753602429288464) (lf 84122774184073) (lf 84122774184073)) (node (lf 94905178124558540946620442) (lf 7822230229749414133804) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056413) (lf 13288128539) (lf 2056413) (lf 2056413)) (node (lf 3482023) (lf 135253218738246) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335435) (lf 3375385) (lf 882795691481890852) (lf 1335435)) (node (lf 1286299) (lf 7526983229984559317008) (lf 1286299) (lf 1286299)) (node (lf 4094074925) (lf 7896161321232462676012) (lf 4094074925) (lf 4094074925)) (node (lf 6510338135) (lf 16509788278) (lf 6510338135) (lf 6510338135))) (node (node (lf 92919001325701) (lf 3227973) (lf 92919001325701) (lf 92919001325701)) (node (lf 10847144912192639614982) (lf 918826693161484312) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1630279) (lf 123159530176596) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 138001058168888) (lf 15906676901) (lf 15906676901))) (node (node (lf 1187857) (lf 3252619) (lf 1187857) (lf 1187857)) (node (lf 3691421747) (lf 7822230220953321111580) (lf 3691421747) (lf 3691421747)) (node (lf 12322920488879407054918) (lf 1130512367516958732) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 140753462198480) (lf 1130537662861443182) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 30238650343447) (lf 107214598897718) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651925142) (lf 123155906297886) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103366625961301253300994070) (lf 1130522263658627092) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140753864687800) (lf 101165136543766) (lf 140753864687800) (lf 140753864687800)))) (node (node (node (lf 9463472261) (lf 3522847) (lf 972886377069330480) (lf 9463472261)) (node (lf 990895282651873420) (lf 7527046280379342618640) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 516151) (lf 9371810779537410097204) (lf 516151) (lf 516151)) (node (lf 1843297) (lf 1107975678689460260) (lf 1843297) (lf 1843297))) (node (node (lf 42333143932939) (lf 3457359) (lf 42333143932939) (lf 42333143932939)) (node (lf 828755251310133384) (lf 9371756720948718764056) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14564335753) (lf 138005219033115) (lf 14564335753) (lf 14564335753)) (node (lf 16040911015) (lf 1130534361507938372) (lf 16040911015) (lf 16040911015))) (node (node (lf 10035389090457605734408) (lf 878287698908119056) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 64325255864341) (lf 8265060165114212745244) (lf 64325255864341) (lf 64325255864341)) (node (lf 15101206673) (lf 698139315632504846) (lf 15101206673) (lf 15101206673)) (node (lf 13724904574675183108148) (lf 891787499989942280) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 118208171532435) (lf 918841537910636588) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953526455) (lf 1144013272673927220) (lf 12953526455) (lf 12953526455)) (node (lf 53332287348761) (lf 882790749182656534) (lf 53332287348761) (lf 53332287348761)) (node (lf 9445881521099733975230) (lf 118758262374436) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1543626759) (lf 3440943) (lf 1543626759) (lf 1543626759)) (node (lf 303139) (lf 7527136352371890192400) (lf 303139) (lf 303139)) (node (lf 96718788228421268288241712) (lf 9371810780636921724982) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 942181) (lf 1071947981182058534) (lf 942181) (lf 942181))) (node (node (lf 95117487743109) (lf 3440987) (lf 95117487743109) (lf 95117487743109)) (node (lf 90671650296583557193433100) (lf 8265096191712208519192) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 59928551710789) (lf 882790748243132424) (lf 59928551710789) (lf 59928551710789)) (node (lf 9224444023324234301610) (lf 1130534361642156102) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 14161207443) (lf 107213659242520) (lf 14161207443) (lf 14161207443)) (node (lf 134702859460773) (lf 1144006674933071902) (lf 134702859460773) (lf 134702859460773)) (node (lf 64327403610133) (lf 891797947900542990) (lf 64327403610133) (lf 64327403610133)) (node (lf 69826975031351) (lf 675618012652552206) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 31337759301641) (lf 13691805772) (lf 31337759301641) (lf 31337759301641)) (node (lf 499763) (lf 1008922876038611028) (lf 499763) (lf 499763)) (node (lf 15101272217) (lf 11141341222) (lf 15101272217) (lf 15101272217)) (node (lf 17248821441) (lf 16509747248) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 7305658333200028598407) (lf 3277113) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 125905692598437) (lf 6715317487938654404632) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630403) (lf 116561118134336) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 10402725936) (lf 1925283) (lf 1925283))) (node (node (lf 1140973579) (lf 3211625) (lf 1140973579) (lf 1140973579)) (node (lf 7449485327) (lf 774711505353801756) (lf 7449485327) (lf 7449485327)) (node (lf 130305886822541) (lf 1130481581190922252) (lf 130305886822541) (lf 130305886822541)) (node (lf 1067481769849749676) (lf 1071975468972752984) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 117108525703317) (lf 107213659291678) (lf 117108525703317) (lf 117108525703317)) (node (lf 34638307581975) (lf 7527091324072197799966) (lf 34638307581975) (lf 34638307581975)) (node (lf 9003002018649834406036) (lf 698140415546802196) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9372058511608756486326) (lf 1062927584633159694) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 119307280507017) (lf 83572547584016) (lf 119307280507017) (lf 119307280507017)) (node (lf 1548443) (lf 7084369473998944649260) (lf 1548443) (lf 1548443)) (node (lf 2056415) (lf 13959299099) (lf 2056415) (lf 2056415)) (node (lf 3178761) (lf 129756331606096) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3457291) (lf 140751984918616) (lf 77978150488493595035746308)) (node (lf 828746454143238280) (lf 6641530507245635469328) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 2056383) (lf 9371765739143089799212) (lf 2056383) (lf 2056383)) (node (lf 2056395) (lf 14496522328) (lf 2056395) (lf 2056395))) (node (node (lf 1188963496839159814) (lf 3522875) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 125906229502117) (lf 85772107743256) (lf 125906229502117) (lf 125906229502117)) (node (lf 11953940565911115702338) (lf 123158187999296) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7852597349) (lf 134150821412912) (lf 7852597349) (lf 7852597349))) (node (node (lf 2080497675) (lf 3391851) (lf 2080497675) (lf 2080497675)) (node (lf 11142328850567661961254) (lf 1144006674798854172) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 8707854107422429315212) (lf 10403020812) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1040495) (lf 129752774836328) (lf 1040495) (lf 1040495))) (node (node (lf 117108525670533) (lf 918821190502998046) (lf 117108525670533) (lf 117108525670533)) (node (lf 93696104703966975552176150) (lf 7896071241543333707806) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 48934106587207) (lf 1130494775867523092) (lf 48934106587207) (lf 48934106587207)) (node (lf 17249001657) (lf 91269397528596) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 1089541) (lf 3375389) (lf 1153011673150652452) (lf 1089541)) (node (lf 10478020865789331144716) (lf 810740301567524880) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953559213) (lf 123156845821996) (lf 12953559213) (lf 12953559213)) (node (lf 8523604055) (lf 90170355744804) (lf 8523604055) (lf 8523604055))) (node (node (lf 11342585993) (lf 3260743) (lf 11342585993) (lf 11342585993)) (node (lf 819747502366670982) (lf 1144006674530418712) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 15503777927) (lf 85221681618958) (lf 15503777927) (lf 15503777927)) (node (lf 1892455) (lf 1153059505665212472) (lf 1892455) (lf 1892455))) (node (node (lf 44531361898505) (lf 3359103) (lf 44531361898505) (lf 44531361898505)) (node (lf 92487031301390908245950482) (lf 7527091322972686172188) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1712209) (lf 85221547245580) (lf 1712209) (lf 1712209)) (node (lf 16443662547) (lf 78074452492296) (lf 16443662547) (lf 16443662547))) (node (node (lf 47832447049751) (lf 117660831776854) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737953558581) (lf 864785697729937452) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804116164759) (lf 1130534358286712852) (lf 135804116164759) (lf 135804116164759)) (node (lf 2056435) (lf 129752439291926) (lf 2056435) (lf 2056435)))) (node (node (node (lf 11074117765) (lf 3309861) (lf 972885278631592004) (lf 11074117765)) (node (lf 10551816850382935736334) (lf 6715425569931664982032) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8523341855) (lf 8265096207105371308084) (lf 8523341855) (lf 8523341855)) (node (lf 1585337444088922192) (lf 1130511269750145062) (lf 1585337444088922192) (lf 1585337444088922192))) (node (node (lf 24740957888517) (lf 3424597) (lf 24740957888517) (lf 24740957888517)) (node (lf 11611234443) (lf 9371765728147973521432) (lf 11611234443) (lf 11611234443)) (node (lf 118761216049288) (lf 1130484879457419272) (lf 118761216049288) (lf 118761216049288)) (node (lf 197919140266084) (lf 1153059506470518852) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 79724123619464) (lf 774708755769425936) (lf 79724123619464) (lf 79724123619464)) (node (lf 101716973740197) (lf 9371900838335818137628) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430150867) (lf 10403037198) (lf 14430150867) (lf 14430150867)) (node (lf 16443547861) (lf 82472767504396) (lf 16443547861) (lf 16443547861))) (node (node (lf 118209782145159) (lf 13087703092) (lf 118209782145159) (lf 118209782145159)) (node (lf 106115288703129) (lf 1144014372185554998) (lf 106115288703129) (lf 106115288703129)) (node (lf 14564384981) (lf 1130522263792844822) (lf 14564384981) (lf 14564384981)) (node (lf 211114890608736) (lf 140748495257636) (lf 211114890608736) (lf 211114890608736)))) (node (node (node (lf 4765048839) (lf 3277107) (lf 4765048839) (lf 4765048839)) (node (lf 1368227) (lf 7822338300747308433424) (lf 1368227) (lf 1368227)) (node (lf 106115624304824) (lf 117659958689846) (lf 106115624304824) (lf 106115624304824)) (node (lf 942187) (lf 1130538757541249062) (lf 942187) (lf 942187))) (node (node (lf 95118293049477) (lf 3375457) (lf 95118293049477) (lf 95118293049477)) (node (lf 130303739076749) (lf 139648178307096) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551661581) (lf 1130522262853320712) (lf 59928551661581) (lf 59928551661581)) (node (lf 1639370194860933164) (lf 1153059506604736582) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 46731190542357) (lf 10939990040) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002839869819446395028) (lf 7895981169550786134046) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12544308434414017740820) (lf 1130522263255973902) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17114783975) (lf 9529851918) (lf 17114783975) (lf 17114783975))) (node (node (lf 48932092846101) (lf 15033172003) (lf 48932092846101) (lf 48932092846101)) (node (lf 516139) (lf 1144031964371599446) (lf 516139) (lf 516139)) (node (lf 680011) (lf 2056240) (lf 680011) (lf 680011)) (node (lf 3219847) (lf 108864805060676) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335429) (lf 3375377) (lf 135255768875116) (lf 1335429)) (node (lf 972878684850667656) (lf 8264843985735028801552) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 2056363) (lf 8265006130714777223212) (lf 2056363) (lf 2056363)) (node (lf 15101305037) (lf 15838961772) (lf 15101305037) (lf 15101305037))) (node (node (lf 9731907719) (lf 3408193) (lf 9731907719) (lf 9731907719)) (node (lf 8412526040113757855906) (lf 7526983234382605828120) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15369609413) (lf 9371900864724097204300) (lf 15369609413) (lf 15369609413)) (node (lf 7315693637) (lf 140754333728816) (lf 7315693637) (lf 7315693637))) (node (node (lf 87420906365063) (lf 3285391) (lf 87420906365063) (lf 87420906365063)) (node (lf 11142328850567259275278) (lf 7822194192156302082076) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 7449747527) (lf 85221546786828) (lf 7449747527) (lf 7449747527)) (node (lf 17248936173) (lf 138005084799080) (lf 17248936173) (lf 17248936173))) (node (node (lf 7822122132367603810436) (lf 10940039198) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 101717107859607) (lf 112160789856286) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426915254295) (lf 882790749048438804) (lf 65426915254295) (lf 65426915254295)) (node (lf 16443449529) (lf 118757188632596) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 4630585349) (lf 3490077) (lf 9076870031144286797860) (lf 4630585349)) (node (lf 103914386137229) (lf 954855489643642896) (lf 103914386137229) (lf 103914386137229)) (node (lf 12684992669) (lf 8264961099116549947444) (lf 12684992669) (lf 12684992669)) (node (lf 8523603999) (lf 1130512369127571492) (lf 8523603999) (lf 8523603999))) (node (node (lf 80396297311661228071944203) (lf 3391821) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1035927981061849222) (lf 7895981166252251250712) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13356277897) (lf 137999849668635) (lf 13356277897) (lf 13356277897)) (node (lf 7047274535) (lf 972885282054144068) (lf 7047274535) (lf 7047274535))) (node (node (lf 44533509398541) (lf 3473791) (lf 44533509398541) (lf 44533509398541)) (node (lf 12282388627) (lf 7527136358968959959068) (lf 12282388627) (lf 12282388627)) (node (lf 53331750395921) (lf 1071941932861472780) (lf 53331750395921) (lf 53331750395921)) (node (lf 16309182643) (lf 130851011411976) (lf 16309182643) (lf 16309182643))) (node (node (lf 87421443301511) (lf 1376323) (lf 87421443301511) (lf 87421443301511)) (node (lf 1405154423445291032) (lf 1008900885806055468) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 9076798002144061571222) (lf 16845553686) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 70927023726687) (lf 140747555733526) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 13221798021) (lf 3326247) (lf 13221798021) (lf 13221798021)) (node (lf 86441664369572064459407374) (lf 98965710602256) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12819292319) (lf 123157382692916) (lf 12819292319) (lf 12819292319)) (node (lf 9445746397716005191888) (lf 1130517866820010022) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 86321394720907) (lf 3424599) (lf 86321394720907) (lf 86321394720907)) (node (lf 26941055131685) (lf 8265006119719660945432) (lf 26941055131685) (lf 26941055131685)) (node (lf 614411) (lf 738675560167014408) (lf 614411) (lf 614411)) (node (lf 24160051302) (lf 1130522267014070342) (lf 24160051302) (lf 24160051302))) (node (node (lf 114358941237384) (lf 878307490117713936) (lf 114358941237384) (lf 114358941237384)) (node (lf 134702322573461) (lf 9371954881531346681884) (lf 134702322573461) (lf 134702322573461)) (node (lf 14430134419) (lf 1130494775464869902) (lf 14430134419) (lf 14430134419)) (node (lf 1103514964915290292) (lf 114358605185036) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 7896026202252887867526) (lf 12214362166) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416622745) (lf 1008911880922333248) (lf 12416622745) (lf 12416622745)) (node (lf 14564384921) (lf 1130534358420930582) (lf 14564384921) (lf 14564384921)) (node (lf 17249067233) (lf 12348489776) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 13355786375) (lf 3359031) (lf 13355786375) (lf 13355786375)) (node (lf 29140078338053) (lf 116557896908816) (lf 29140078338053) (lf 29140078338053)) (node (lf 140750441922744) (lf 7822338327135587500096) (lf 140750441922744) (lf 140750441922744)) (node (lf 1925349) (lf 138001863180336) (lf 1925349) (lf 1925349))) (node (node (lf 6346382602072256233604) (lf 3490145) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1062952877763674252) (lf 6715326497336932417564) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 114912724082829) (lf 1130534357481406472) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726093) (lf 1071971070926241872) (lf 15906726093) (lf 15906726093))) (node (node (lf 99516071190675) (lf 107213659275292) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339772796967) (lf 7084360459103108497438) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704738771141) (lf 1130533258372415502) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577781943) (lf 114358739402766) (lf 16577781943) (lf 16577781943))) (node (node (lf 84628054252196339615170568) (lf 17046986878) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 417819) (lf 6715425585324827770924) (lf 417819) (lf 417819)) (node (lf 1827037) (lf 13154607172) (lf 1827037) (lf 1827037)) (node (lf 3318163) (lf 140750642741316) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335431) (lf 3522833) (lf 7305658340891777351716) (lf 1335431)) (node (lf 253979) (lf 6346391609265000529936) (lf 253979) (lf 253979)) (node (lf 4362575925) (lf 8265060173910305767468) (lf 4362575925) (lf 4362575925)) (node (lf 14832738461) (lf 16846323828) (lf 14832738461) (lf 14832738461))) (node (node (lf 84122371432581) (lf 3522881) (lf 84122371432581) (lf 84122371432581)) (node (lf 1368103) (lf 9371657641756916432920) (lf 1368103) (lf 1368103)) (node (lf 125908377247941) (lf 139651667968076) (lf 125908377247941) (lf 125908377247941)) (node (lf 6778560549) (lf 1130512370469748792) (lf 6778560549) (lf 6778560549))) (node (node (lf 86871083442314) (lf 3277173) (lf 86871083442314) (lf 86871083442314)) (node (lf 35737416605713) (lf 9371720694350722990108) (lf 35737416605713) (lf 35737416605713)) (node (lf 5033746447) (lf 882790748511567884) (lf 5033746447) (lf 5033746447)) (node (lf 140753462198480) (lf 1130534364192292972) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 7822230220957885309060) (lf 94569275613228) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 135801968320663) (lf 9371900839435329765406) (lf 135801968320663) (lf 135801968320663)) (node (lf 65427317907527) (lf 936833944576983060) (lf 65427317907527) (lf 65427317907527)) (node (lf 1153056760913395896) (lf 738671705970737172) (lf 1153056760913395896) (lf 1153056760913395896)))) (node (node (node (lf 2483200005) (lf 3440927) (lf 1071957873766367280) (lf 2483200005)) (node (lf 846763051944411276) (lf 1144006673993547792) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 532543) (lf 7896071253637961613364) (lf 532543) (lf 532543)) (node (lf 17114587351) (lf 1062939680268189732) (lf 17114587351) (lf 17114587351))) (node (node (lf 13624270987) (lf 3359055) (lf 13624270987) (lf 13624270987)) (node (lf 828755251310133384) (lf 7527082313574408159256) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14564335813) (lf 129752774959212) (lf 14564335813) (lf 14564335813)) (node (lf 6912794663) (lf 1062957274601717828) (lf 6912794663) (lf 6912794663))) (node (node (lf 82209907429028706310520840) (lf 3244417) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 31339638579237) (lf 105563585773596) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027432081) (lf 1107970729880502284) (lf 14027432081) (lf 14027432081)) (node (lf 1675403390463279188) (lf 972852292208689160) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 118207768879239) (lf 864785697394393132) (lf 118207768879239) (lf 118207768879239)) (node (lf 12416639157) (lf 954862088324022324) (lf 12416639157) (lf 12416639157)) (node (lf 1777753) (lf 85222217875478) (lf 1777753) (lf 1777753)) (node (lf 115457101795695841518534718) (lf 11006246948) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1543577607) (lf 3506477) (lf 1543577607) (lf 1543577607)) (node (lf 999903581552459926) (lf 7822239221555506102288) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1581121) (lf 7896071254737473241142) (lf 1581121) (lf 1581121)) (node (lf 1153045214430691536) (lf 137999850209318) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 112710479093899) (lf 3277145) (lf 112710479093899) (lf 112710479093899)) (node (lf 59926672416805) (lf 7896125281440327368728) (lf 59926672416805) (lf 59926672416805)) (node (lf 1053954476615417994) (lf 137997836484616) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040960235) (lf 1062958374113345606) (lf 16040960235) (lf 16040960235))) (node (node (lf 12013707411) (lf 10939924496) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025317) (lf 918826693564137502) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327135158341) (lf 1130504671069667342) (lf 64327135158341) (lf 64327135158341)) (node (lf 65428660084791) (lf 828739301008605196) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 13745439023113) (lf 12885450816) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416524441) (lf 13691584588) (lf 12416524441) (lf 12416524441)) (node (lf 14564368537) (lf 1153003976569872406) (lf 14564368537) (lf 14564368537)) (node (lf 141304358772929) (lf 852016) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 11208417415) (lf 3506487) (lf 11208417415) (lf 11208417415)) (node (lf 10773348927598900822020) (lf 139647641436176) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 614467) (lf 9371864829330008408128) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 138002668585008) (lf 1990887) (lf 1990887))) (node (node (lf 7527046286980775231620) (lf 3195235) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449485355) (lf 7895918118056491204636) (lf 7449485355) (lf 7449485355)) (node (lf 114912724033677) (lf 1130538755527983112) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906676909) (lf 1153059507275825232) (lf 15906676909) (lf 15906676909))) (node (node (lf 117110136283283) (lf 10940022812) (lf 117110136283283) (lf 117110136283283)) (node (lf 65424767508519) (lf 98966650126366) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704470204565) (lf 1107970730014720014) (lf 134704470204565) (lf 134704470204565)) (node (lf 140204310323415) (lf 135249460641806) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 101715094462613) (lf 756688309945827344) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564861) (lf 7896017206044386557996) (lf 1564861) (lf 1564861)) (node (lf 1810587) (lf 13288824902) (lf 1810587) (lf 1810587)) (node (lf 3514795) (lf 140750776959046) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597579) (lf 3408153) (lf 891802890870849572) (lf 1597579)) (node (lf 1302683) (lf 7822131135164449013776) (lf 1302683) (lf 1302683)) (node (lf 4094074909) (lf 116559775957036) (lf 4094074909) (lf 4094074909)) (node (lf 794719) (lf 16846340214) (lf 794719) (lf 794719))) (node (node (lf 10268778629) (lf 3293509) (lf 10268778629) (lf 10268778629)) (node (lf 100616656707719) (lf 954855490180513816) (lf 100616656707719) (lf 100616656707719)) (node (lf 5839052807) (lf 139652204838996) (lf 5839052807) (lf 5839052807)) (node (lf 16443547845) (lf 1130533261190987832) (lf 16443547845) (lf 16443547845))) (node (node (lf 9346855575561) (lf 3449251) (lf 9346855575561) (lf 9346855575561)) (node (lf 3557187603) (lf 8264952078723155656732) (lf 3557187603) (lf 3557187603)) (node (lf 12322848423588385046542) (lf 936833944040112140) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 17181819088) (lf 1130538762373087342) (lf 17181819088) (lf 17181819088))) (node (node (lf 47830836387863) (lf 107215269986368) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076626847213796245654) (lf 9371954882630858309662) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038939215151126) (lf 85222084116500) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056315) (lf 108861718052886) (lf 2056315) (lf 2056315)))) (node (node (node (lf 10000343173) (lf 3178789) (lf 1153030364848504880) (lf 10000343173)) (node (lf 8117414155484147122316) (lf 7822194185559232315408) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4228309023) (lf 7822338320538517733428) (lf 4228309023) (lf 4228309023)) (node (lf 70925010280529) (lf 91269867372582) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 42332338626565) (lf 3490127) (lf 42332338626565) (lf 42332338626565)) (node (lf 101166412513416) (lf 7527091320773662916632) (lf 101166412513416) (lf 101166412513416)) (node (lf 118761216065732) (lf 698134917183275016) (lf 118761216065732) (lf 118761216065732)) (node (lf 16577781959) (lf 1098986071620747332) (lf 16577781959) (lf 16577781959))) (node (node (lf 79724190736521) (lf 734173610343907344) (lf 79724190736521) (lf 79724190736521)) (node (lf 64324987297813) (lf 112160655638556) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728595) (lf 1130484879860072462) (lf 1728595) (lf 1728595)) (node (lf 1675403389523623988) (lf 972852293282758664) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 118209782145171) (lf 11544059948) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107875993) (lf 864791195288076342) (lf 101717107875993) (lf 101717107875993)) (node (lf 53332287332377) (lf 1130511268676403222) (lf 53332287332377) (lf 53332287332377)) (node (lf 9445881521099197104318) (lf 11006705700) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 2617368583) (lf 3457327) (lf 2617368583) (lf 2617368583)) (node (lf 319523) (lf 7822284257551779889168) (lf 319523) (lf 319523)) (node (lf 11806492703664705601592) (lf 112162400469046) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 827459) (lf 1130534359494672422) (lf 827459) (lf 827459))) (node (node (lf 112709673787525) (lf 3473755) (lf 112709673787525) (lf 112709673787525)) (node (lf 90673421238059478307651596) (lf 116558433779736) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 42336231399437) (lf 1130511267736879112) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941613) (lf 1098987171132375110) (lf 1941613) (lf 1941613))) (node (node (lf 7748434236364146507923) (lf 878301993096364056) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322458773) (lf 6641602572536254922782) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327135043605) (lf 1130512367651176462) (lf 64327135043605) (lf 64327135043605)) (node (lf 13798700558169410289718) (lf 6789077437138304417806) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 48929945346057) (lf 14227767363) (lf 48929945346057) (lf 48929945346057)) (node (lf 499755) (lf 14228455508) (lf 499755) (lf 499755)) (node (lf 15101272217) (lf 16845684774) (lf 15101272217) (lf 15101272217)) (node (lf 17248821441) (lf 17180917808) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1122313) (lf 3359035) (lf 1122313) (lf 1122313)) (node (lf 99517145063557) (lf 7084252369413516525592) (lf 99517145063557) (lf 99517145063557)) (node (lf 1663171) (lf 9371900858127027437632) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 16845176880) (lf 1990819) (lf 1990819))) (node (node (lf 1140973575) (lf 3228009) (lf 1140973575) (lf 1140973575)) (node (lf 2886000655) (lf 810740302372831260) (lf 2886000655) (lf 2886000655)) (node (lf 8707854109071898132676) (lf 698139315498287116) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1957999) (lf 1130534362850115672) (lf 1957999) (lf 1957999))) (node (node (lf 99516071190661) (lf 774708756708950046) (lf 99516071190661) (lf 99516071190661)) (node (lf 65424633159703) (lf 7822239229252087496734) (lf 65424633159703) (lf 65424633159703)) (node (lf 9002984002601856041108) (lf 1130485979774369812) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17249001717) (lf 7969822180245194080270) (lf 17249001717) (lf 17249001717))) (node (node (lf 119309428007063) (lf 9371630615761105649680) (lf 119309428007063) (lf 119309428007063)) (node (lf 2056381) (lf 7527091331768779194412) (lf 2056381) (lf 2056381)) (node (lf 1826971) (lf 13959913552) (lf 1826971) (lf 1826971)) (node (lf 3211529) (lf 130855843250256) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 1106053) (lf 3490059) (lf 15972810856) (lf 1106053)) (node (lf 972861642219094152) (lf 7084252365015470014480) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1466539) (lf 7527136367765052981292) (lf 1466539) (lf 1466539)) (node (lf 1663131) (lf 16846094424) (lf 1663131) (lf 1663131))) (node (node (lf 1188963496839159812) (lf 3277117) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 125905692565637) (lf 9371648634557661675544) (lf 125905692565637) (lf 125905692565637)) (node (lf 11953940561512599404548) (lf 9371954901322555981888) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7047258181) (lf 138005084799024) (lf 7047258181) (lf 7047258181))) (node (node (lf 2080497671) (lf 3195245) (lf 2080497671) (lf 2080497671)) (node (lf 11142328842870677880846) (lf 6641602571436743295004) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 8707854109071898083468) (lf 738675560435449868) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114718443) (lf 138004547862632) (lf 17114718443) (lf 17114718443))) (node (node (lf 117110136348821) (lf 954849988058832926) (lf 117110136348821) (lf 117110136348821)) (node (lf 93696104730989123407757334) (lf 8265006123018195828766) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48934106587159) (lf 85222083657748) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577667257) (lf 9932505108) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 872488965) (lf 3391773) (lf 8781478931584518651940) (lf 872488965)) (node (lf 1279038238836817932) (lf 819747500822282256) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12953559197) (lf 9371954890327439704108) (lf 12953559197) (lf 12953559197)) (node (lf 6376054815) (lf 828752501791981604) (lf 6376054815) (lf 6376054815))) (node (node (lf 11342651529) (lf 3293511) (lf 11342651529) (lf 11342651529)) (node (lf 1035927981128999074) (lf 6641602569237720039448) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1035945575395639430) (lf 137998641618964) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449944167) (lf 891820488761327684) (lf 7449944167) (lf 7449944167))) (node (node (lf 44533509398543) (lf 3383707) (lf 44533509398543) (lf 44533509398543)) (node (lf 12282405043) (lf 7896026204447548293148) (lf 12282405043) (lf 12282405043)) (node (lf 6510223437) (lf 137998105378828) (lf 6510223437) (lf 6510223437)) (node (lf 16443662515) (lf 81372987424776) (lf 16443662515) (lf 16443662515))) (node (node (lf 87421443301523) (lf 123156577386531) (lf 87421443301523) (lf 87421443301523)) (node (lf 31339772813337) (lf 918828893258481708) (lf 31339772813337) (lf 31339772813337)) (node (lf 135804116066455) (lf 1130537656821645332) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056427) (lf 130851950936086) (lf 2056427) (lf 2056427)))) (node (node (node (lf 13221601413) (lf 3326245) (lf 972886378143219782) (lf 13221601413)) (node (lf 10551960965571011592206) (lf 7084360451406527102992) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953575607) (lf 116560312827956) (lf 12953575607) (lf 12953575607)) (node (lf 1585337444088873040) (lf 891803996086911014) (lf 1585337444088873040) (lf 1585337444088873040))) (node (node (lf 42334217805837) (lf 3539285) (lf 42334217805837) (lf 42334217805837)) (node (lf 15772000427) (lf 7527136356769936703512) (lf 15772000427) (lf 15772000427)) (node (lf 630859) (lf 1130485978969063432) (lf 630859) (lf 630859)) (node (lf 197919140266084) (lf 936857584546742342) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 936828446616682632) (lf 774698305241579536) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 101716973740181) (lf 117658213859356) (lf 101716973740181) (lf 101716973740181)) (node (lf 16309199059) (lf 16845488142) (lf 16309199059) (lf 16309199059)) (node (lf 16443547829) (lf 90169349013516) (lf 16443547829) (lf 16443547829))) (node (node (lf 6715326495144419672198) (lf 864791194952532022) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953526453) (lf 918839888374759488) (lf 12953526453) (lf 12953526453)) (node (lf 14564384981) (lf 137998776467478) (lf 14564384981) (lf 14564384981)) (node (lf 211114890608704) (lf 11140464678) (lf 211114890608704) (lf 211114890608704)))) (node (node (node (lf 9597689991) (lf 3391797) (lf 9597689991) (lf 9597689991)) (node (lf 1400995) (lf 8265060158517142978576) (lf 1400995) (lf 1400995)) (node (lf 1153027620231151800) (lf 9371909859828724056118) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 942147) (lf 1153059504457252902) (lf 942147) (lf 942147))) (node (node (lf 112710479093893) (lf 3408225) (lf 112710479093893) (lf 112710479093893)) (node (lf 846771849111306380) (lf 756691609286066204) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12249124497688531386436) (lf 137997836943368) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 13429720636300764741676) (lf 1130522267685158992) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 46732801155093) (lf 10201096216) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857884217955877012) (lf 94568603549726) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311307530389) (lf 85221681463310) (lf 119311307530389) (lf 119311307530389)) (node (lf 17114783959) (lf 101164599672846) (lf 17114783959) (lf 17114783959))) (node (node (lf 48932092846089) (lf 15033720928) (lf 48932092846089) (lf 48932092846089)) (node (lf 516123) (lf 15033761888) (lf 516123) (lf 516123)) (node (lf 1007691) (lf 12349300792) (lf 1007691) (lf 1007691)) (node (lf 3260675) (lf 114362363281476) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1597573) (lf 3408145) (lf 135255903092846) (lf 1597573)) (node (lf 972878684850651272) (lf 85771570872336) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 2056347) (lf 105564659515436) (lf 2056347) (lf 2056347)) (node (lf 15101304989) (lf 16846258284) (lf 15101304989) (lf 15101304989))) (node (node (lf 92919001325703) (lf 3440961) (lf 92919001325703) (lf 92919001325703)) (node (lf 8412490009117514285188) (lf 7822131139562495524888) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13758931077) (lf 117661435084876) (lf 13758931077) (lf 13758931077)) (node (lf 7315693605) (lf 882806692436803640) (lf 7315693605) (lf 7315693605))) (node (node (lf 711647915559436422) (lf 3482023) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 4362477613) (lf 7895981168451274506268) (lf 4362477613) (lf 4362477613)) (node (lf 5436399631) (lf 137998104920076) (lf 5436399631) (lf 5436399631)) (node (lf 16040960209) (lf 138005219033192) (lf 16040960209) (lf 16040960209))) (node (node (lf 7822230220957885309074) (lf 10603749406) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 135802102669479) (lf 9371864810638310735902) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426781003847) (lf 1130511268542185492) (lf 65426781003847) (lf 65426781003847)) (node (lf 17248755897) (lf 9932963860) (lf 17248755897) (lf 17248755897)))) (node (node (node (lf 1409392645) (lf 3522845) (lf 936849882931986480) (lf 1409392645)) (node (lf 121506572181645) (lf 963862688898400272) (lf 121506572181645) (lf 121506572181645)) (node (lf 864795044384964764) (lf 100067638165556) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15101321431) (lf 972867689868099620) (lf 15101321431) (lf 15101321431))) (node (node (lf 9597722763) (lf 3457357) (lf 9597722763) (lf 9597722763)) (node (lf 101716168335525) (lf 94568200896536) (lf 101716168335525) (lf 101716168335525)) (node (lf 14564335815) (lf 10402881584) (lf 14564335815) (lf 14564335815)) (node (lf 7449927751) (lf 1130522266879852612) (lf 7449927751) (lf 7449927751))) (node (node (lf 44533509398537) (lf 3506559) (lf 44533509398537) (lf 44533509398537)) (node (lf 16308953267) (lf 7822284264148849655836) (lf 16308953267) (lf 16308953267)) (node (lf 1712333) (lf 1130534357749841932) (lf 1712333) (lf 1712333)) (node (lf 9224480056519836713138) (lf 135249057988616) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 100615985504407) (lf 1597608) (lf 100615985504407) (lf 100615985504407)) (node (lf 106115288719541) (lf 11544100908) (lf 106115288719541) (lf 106115288719541)) (node (lf 9076770979996205891734) (lf 738675561106538518) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 115457138711704186634747998) (lf 738672805482364950) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 7231862348606289805445) (lf 3375405) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 105014031999119) (lf 9371756716550672252944) (lf 105014031999119) (lf 105014031999119)) (node (lf 17114325175) (lf 139650057355316) (lf 17114325175) (lf 17114325175)) (node (lf 1153045214564942040) (lf 972868789379727398) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 95117487743115) (lf 3473751) (lf 95117487743115) (lf 95117487743115)) (node (lf 26941055131661) (lf 105563317338136) (lf 26941055131661) (lf 26941055131661)) (node (lf 15772262603) (lf 747682759421771784) (lf 15772262603) (lf 15772262603)) (node (lf 24160051300) (lf 108862053875782) (lf 24160051300) (lf 24160051300))) (node (node (lf 114358941221000) (lf 918841536031588368) (lf 114358941221000) (lf 114358941221000)) (node (lf 103916265447589) (lf 139648446742556) (lf 103916265447589) (lf 103916265447589)) (node (lf 8929188018558074372242) (lf 85221681004558) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2023543) (lf 129751768203276) (lf 2023543) (lf 2023543))) (node (node (lf 7896026205551489900678) (lf 963877535526600768) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 106115288604825) (lf 12886278208) (lf 106115288604825) (lf 106115288604825)) (node (lf 14564384921) (lf 1098963531296833558) (lf 14564384921) (lf 14564384921)) (node (lf 17249067201) (lf 13288128560) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 10134610055) (lf 3408183) (lf 10134610055) (lf 10134610055)) (node (lf 55528894341157) (lf 9371900831738748370960) (lf 55528894341157) (lf 55528894341157)) (node (lf 140750441906360) (lf 7896125303430559924288) (lf 140750441906360) (lf 140750441906360)) (node (lf 1990885) (lf 108862053597232) (lf 1990885) (lf 1990885))) (node (node (lf 7526974222789667537028) (lf 3514795) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8707709974640019669132) (lf 7084261378811794538524) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 112713566560397) (lf 1098963530357309448) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726061) (lf 1130534362313244752) (lf 15906726061) (lf 15906726061))) (node (node (lf 117108257235091) (lf 774708756574732316) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339772796951) (lf 7527082316872943042590) (lf 31339772796951) (lf 31339772796951)) (node (lf 119311307415701) (lf 1071941932995690510) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577650871) (lf 118756785979406) (lf 16577650871) (lf 16577650871))) (node (node (lf 10330573028832560988168) (lf 17046683715) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1007667) (lf 7084360466799689891884) (lf 1007667) (lf 1007667)) (node (lf 1810643) (lf 13154345028) (lf 1810643) (lf 1810643)) (node (lf 3350935) (lf 118760544075846) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597575) (lf 3358995) (lf 8781397866791225835556) (lf 1597575)) (node (lf 221203) (lf 6641539514444890226704) (lf 221203) (lf 221203)) (node (lf 4362575917) (lf 112161729380396) (lf 4362575917) (lf 4362575917)) (node (lf 1008927826794610844) (lf 16509747227) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 92918464454789) (lf 3547567) (lf 92918464454789) (lf 92918464454789)) (node (lf 3691307015) (lf 774711505085366296) (lf 3691307015) (lf 3691307015)) (node (lf 117111747289221) (lf 117661971955796) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443613413) (lf 1130517868027969592) (lf 16443613413) (lf 16443613413))) (node (node (lf 86871083442310) (lf 3309941) (lf 86871083442310) (lf 86871083442310)) (node (lf 1369129474381414416) (lf 7084360458003596869660) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 7449862215) (lf 1130511268005314572) (lf 7449862215) (lf 7449862215)) (node (lf 17181819116) (lf 1130537662727225452) (lf 17181819116) (lf 17181819116))) (node (node (lf 1237015) (lf 107213927809068) (lf 1237015) (lf 1237015)) (node (lf 7010591510958326464662) (lf 117658348077086) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426780905495) (lf 1130517865612050452) (lf 65426780905495) (lf 65426780905495)) (node (lf 135256306548920) (lf 90170020102166) (lf 135256306548920) (lf 135256306548920)))) (node (node (node (lf 4630683653) (lf 3473695) (lf 1098979471933243440) (lf 4630683653)) (node (lf 990878240020267148) (lf 6641602564839673528336) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362592287) (lf 8265006135112823734324) (lf 4362592287) (lf 4362592287)) (node (lf 14967038111) (lf 1071946881670430756) (lf 14967038111) (lf 14967038111))) (node (node (lf 7453250302387237781643) (lf 3408207) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101166412513444) (lf 8264952076524132401176) (lf 101166412513444) (lf 101166412513444)) (node (lf 14027366537) (lf 130852286586990) (lf 14027366537) (lf 14027366537)) (node (lf 16577847527) (lf 1130533261996294212) (lf 16577847527) (lf 16577847527))) (node (node (lf 10035389090457605750796) (lf 3342721) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 31339638579221) (lf 9371810766343270563868) (lf 31339638579221) (lf 31339638579221)) (node (lf 1843409) (lf 1130538755796418572) (lf 1843409) (lf 1843409)) (node (lf 1675403390463279156) (lf 1152996279987863560) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 118209782161559) (lf 878307491996762156) (lf 118209782161559) (lf 118209782161559)) (node (lf 106115288719529) (lf 1008905283852566580) (lf 106115288719529) (lf 106115288719529)) (node (lf 53332287348821) (lf 82471626866710) (lf 53332287348821) (lf 53332287348821)) (node (lf 9445881521099734106334) (lf 108862657576996) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 2617319431) (lf 3359023) (lf 2617319431) (lf 2617319431)) (node (lf 999903581552459918) (lf 100065222246416) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 70922862534705) (lf 8265006136212335362102) (lf 70922862534705) (lf 70922862534705)) (node (lf 843877) (lf 1062940781927301158) (lf 843877) (lf 843877))) (node (node (lf 112711552835723) (lf 3359067) (lf 112711552835723) (lf 112711552835723)) (node (lf 59926672416781) (lf 112160387203096) (lf 59926672416781) (lf 59926672416781)) (node (lf 1679437) (lf 828747552714588168) (lf 1679437) (lf 1679437)) (node (lf 16040943819) (lf 1130533262130511942) (lf 16040943819) (lf 16040943819))) (node (node (lf 14161191059) (lf 9664225296) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025301) (lf 1008898686111711262) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327403610181) (lf 882790748645785614) (lf 64327403610181) (lf 64327403610181)) (node (lf 69826975162455) (lf 81373390077966) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 31337759301653) (lf 13087801408) (lf 31337759301653) (lf 31337759301653)) (node (lf 7084382990303170461848) (lf 1144026466813460556) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 14564368537) (lf 11007123492) (lf 14564368537) (lf 14564368537)) (node (lf 2105569) (lf 15838576688) (lf 2105569) (lf 2105569)))) (node (node (node (lf 13355901063) (lf 3522871) (lf 13355901063) (lf 13355901063)) (node (lf 99517413531813) (lf 5829873772398985314328) (lf 99517413531813) (lf 99517413531813)) (node (lf 680003) (lf 7896161332227578953792) (lf 680003) (lf 680003)) (node (lf 1892515) (lf 118757658394672) (lf 1892515) (lf 1892515))) (node (node (lf 7527046286980976582788) (lf 3309923) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 3288653839) (lf 86871887822876) (lf 3288653839) (lf 3288653839)) (node (lf 130306155323533) (lf 1153059502443986952) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906480301) (lf 138003205652568) (lf 15906480301) (lf 15906480301))) (node (node (lf 86321931657349) (lf 10469531676) (lf 86321931657349) (lf 86321931657349)) (node (lf 30239992635415) (lf 9371756724247253647390) (lf 30239992635415) (lf 30239992635415)) (node (lf 9003002018649834406084) (lf 1130538755930636302) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140204310323383) (lf 140747018862606) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 119307280507029) (lf 6346364587667236257808) (lf 119307280507029) (lf 119307280507029)) (node (lf 1548467) (lf 98967589650476) (lf 1548467) (lf 1548467)) (node (lf 1827027) (lf 13288562758) (lf 1827027) (lf 1827027)) (node (lf 3547567) (lf 118761215164496) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335443) (lf 3424537) (lf 972867685371478052) (lf 1335443)) (node (lf 1269907) (lf 86871082516496) (lf 1269907) (lf 1269907)) (node (lf 4094009373) (lf 9371900847131911159852) (lf 4094009373) (lf 4094009373)) (node (lf 8523620447) (lf 17180917883) (lf 8523620447) (lf 8523620447))) (node (node (lf 11342520453) (lf 3342661) (lf 11342520453) (lf 11342520453)) (node (lf 127005875314855) (lf 963862689435271192) (lf 127005875314855) (lf 127005875314855)) (node (lf 12027736550504384708614) (lf 123159664394326) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16443547813) (lf 1130534360702631992) (lf 16443547813) (lf 16443547813))) (node (node (lf 26939175854093) (lf 3187075) (lf 26939175854093) (lf 26939175854093)) (node (lf 7717953587) (lf 98966515908636) (lf 7717953587) (lf 7717953587)) (node (lf 12322920488879407054862) (lf 1130517865075179532) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 17181802704) (lf 1153059509289091182) (lf 17181802704) (lf 17181802704))) (node (node (lf 47832447000599) (lf 112161461657676) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651826838) (lf 139648580960286) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038389123694614) (lf 137998642249748) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1040507) (lf 114359276273686) (lf 1040507) (lf 1040507)))) (node (node (node (lf 11074084997) (lf 3195173) (lf 118754235842608) (lf 11074084997)) (node (lf 1302559) (lf 8264916043329066860560) (lf 1302559) (lf 1302559)) (node (lf 8523341879) (lf 112162266251316) (lf 8523341879) (lf 8523341879)) (node (lf 12987084341976450662480) (lf 137999849750566) (lf 12987084341976450662480) (lf 12987084341976450662480))) (node (node (lf 24740957921293) (lf 3539279) (lf 24740957921293) (lf 24740957921293)) (node (lf 101166412497032) (lf 7822239225953552613400) (lf 101166412497032) (lf 101166412497032)) (node (lf 114362498449544) (lf 1130480481410842632) (lf 114362498449544) (lf 114362498449544)) (node (lf 16577781927) (lf 1130537660042870852) (lf 16577781927) (lf 16577781927))) (node (node (lf 114908697059469) (lf 878288798419763216) (lf 114908697059469) (lf 114908697059469)) (node (lf 93089501971846011145191444) (lf 9371864809538799108124) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5839167571) (lf 698140415144149006) (lf 5839167571) (lf 5839167571)) (node (lf 16443662549) (lf 78074720927756) (lf 16443662549) (lf 16443662549))) (node (node (lf 100615985488007) (lf 11543273516) (lf 100615985488007) (lf 100615985488007)) (node (lf 12416639145) (lf 918834390816620598) (lf 12416639145) (lf 12416639145)) (node (lf 1549291054346977364) (lf 891797948437413910) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 9408965512754617893054) (lf 129753378816036) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4764852231) (lf 3506479) (lf 4764852231) (lf 4764852231)) (node (lf 352291) (lf 8265006115321614434320) (lf 352291) (lf 352291)) (node (lf 11806492703664705601584) (lf 7896161326730020814902) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 876647) (lf 1098969578946330662) (lf 876647) (lf 876647))) (node (node (lf 95118293082253) (lf 3490139) (lf 95118293082253) (lf 95118293082253)) (node (lf 130303739125925) (lf 117657945423896) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928820162629) (lf 891797947497889800) (lf 59928820162629) (lf 59928820162629)) (node (lf 59930564993069) (lf 1130537660177088582) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 1220629) (lf 864780748853870616) (lf 1220629) (lf 1220629)) (node (lf 6936804533563976614036) (lf 6715389548831227346974) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12544308436063486623812) (lf 936833944174329870) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 17114783987) (lf 7969669057857863204878) (lf 17114783987) (lf 17114783987))) (node (node (lf 48932092846103) (lf 14228676692) (lf 48932092846103) (lf 48932092846103)) (node (lf 499739) (lf 1144030864859971668) (lf 499739) (lf 499739)) (node (lf 1777817) (lf 393243) (lf 1777817) (lf 1777817)) (node (lf 3162371) (lf 118759604551736) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9739988966106397196292) (lf 3391803) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 125906229469349) (lf 7526974227183351070744) (lf 125906229469349) (lf 125906229469349)) (node (lf 1728707) (lf 8265105220901695832128) (lf 1728707) (lf 1728707)) (node (lf 8929278100447367282850) (lf 129752774836272) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 2080514063) (lf 3260777) (lf 2080514063) (lf 2080514063)) (node (lf 4228177935) (lf 864783497901375516) (lf 4228177935) (lf 4228177935)) (node (lf 8117504253868195217548) (lf 1130484879725854732) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523735147) (lf 1130537661385048152) (lf 8523735147) (lf 8523735147))) (node (node (lf 117108257235077) (lf 878296495940796446) (lf 117108257235077) (lf 117108257235077)) (node (lf 93694038668630720082395158) (lf 100066161770526) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9003002017000365523092) (lf 10403086356) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577896665) (lf 972855591817641998) (lf 16577896665) (lf 16577896665))) (node (node (lf 101715094446217) (lf 5829873768000938803216) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564851) (lf 7822239236948668891180) (lf 1564851) (lf 1564851)) (node (lf 1728715) (lf 16846028880) (lf 1728715) (lf 1728715)) (node (lf 3293449) (lf 135253889826896) (lf 3293449) (lf 3293449)))))))
set_option maxRecDepth 524288 in
private def p39813 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46ce33c870aa36344d447c45b188e21a442ab84888b5f16bc2fb85b0a35f17248d6c5450b5946ae391869d0cfd46a62ac848886d30df41b449039112240c36351a78d62165c24f47ffa30e01644808083073f238c3ff439d873a0ffc1cf51a5807604f48b7512f84b644ba1b4c25d06d144f612e8375053644f436651a38e161f2c3dd51a18016001c0e3519f800e07221b4c6ad00c20a6a1b2c36907ee0d9285dc079217546760d886370b59466e61c9199882a105c5fb519797ce1f0c5f541cf8be617b422787ba8397073c00981caa32b1da42b95193a0263f1419e8f92a323098c022828aa31f10dc31091129fbf463c7c68fdf03ae3e828c7d18f1f12077c7c0518f83ca07647cd518d82a6062a8c5c5370bb245ea8c4c01901aa423a429c90f10a5461e35586caa30b0b0c18451838d420a4a8c0c39507220ada8bfc0af01d90ab622682aca2fb054c0e4517b8fae194a83dc3090f3e41ea8bcc889120509ce12d803105b209ca8bbc1530321211e365825b05b200c4423517587a245ce3ec846ca2e319ac336870b0e3145be05780f0a2db4284208872b0661426e10e909b0c1145ae0b9915ea2d309948b3c6bf055919561e8846c8ca719542f68652910b24c41f988971109459631b85a8a2c70e0c4958871923a21c28b0c4790d3a1264309857508c1457e3098460a2bb0ba417882c501dd08ee10d823aa2b70f442325159815e03ba8abc221043603ba8aac5470e5d454e48888a2a2a323ec488c9211221453e0578110a29b0d1c0c5514b84ce0b14011514986ea0a6a8a3c0150cfd45162398065093d450e4218915921a24528a0c2650d7619fa89fc081107f20fc48dc9210ff9218e48d8862a27b420c47c513b9142247c3fd48c5923a231289cc67f0f4a1ca4304445b886a116a89bc41908b9121e2388486a26b247c450513384b609ca392c7a50e4944c62388687090d1c963928608a25f0ce4344803504e944b634386ca90f30eb4424891f10f144ae059810ea253054c0c65127898e13a2892c1b10c6e096207bc63908a21ef2079c0f3001203da891c52d026d42162269084a227444c32151218c22122c27f511f8f4618d43bc87baa23b085421e819b0491446e10a84410212092a88cc52f0e3d445e22587a30ebe1f3c3dd51158c8a444e22f911191da23bc4494255843a0952887c6310f461f54886c44b0f791f962ce81958fe220d20c7c18f00160652237c263007e1a7c1aa82b3052111b623783f508d91f8e00287e50fc5442e36b84d4894f01dc25351098f461d7c3dd85f70e5d441e32287b31f9f2494472481f923a207a253c47b0b4e1af4253411780b204a408b8fcea20b1a241394f998e0a2a9208bc12900aa3e64094811b00ae014c0288f651f8e4324360847b022e070c253510387821e622b9c44f0f7115a62b485730c11440635386cca1ff0cbc20850fd8c22140a87dc7490f2d43e6193839891ab012c0c847e9923e23e22e0c7e911aa170287bc15303991efe3d187be90f7243443d50f588f2098c0268022a1e7151430450f18aa2170248bd0ef0d951fb63f689169adf35c46b78608a1df43ac47d50ed91c62272875c921107d43a60a990e780920d740c84847920609cc3f7c7ef108d02de11080b6a1cb243446a50e3a156353a870c34b0d3e1c9c3a650d384f2008a3fbc83b0c8a1fdc4784831a1a620c286fc51d20ff1fcc41b48bba0fe22ea86ec7a3055a1aec35f87bea1b71afc15550d984ca0ab286bc153038d4176307905ca1ab10b411c48b5916a434e49388e4a1a306140b9802282ff05bc0bf80228473184c11c50cf8c2215e2866c47b094d432e23d86c1094d42de10d90b6a193099436082aca18f109c23550c58f9a1f3c64250c39136202e48d880aa183177c82750b5843642d285fc9271169242648d890890d71fdc4354935923624d285ec921113142ee36082aa9193249c46450b99026239a3f9c7f31175214649188508ff31fe445a852091a323bc46847f18fe2233285bc615216b109c11d50b3913a238c422505f8c2a417a858c869123a20a23dcc7a30f7142be36590ad9132248447d50ab843a088408850a9879e1192853c3c520cd42961ed8382a147039c11d50a184ce09a4208508b8866422a84fc7f3102204da413c88d1027248c41347f58fea204a84ec27708520b9a84dc15b04a942661a1888d10cf248c43350978a7e167284ac0e905060bba849c42b212305e4230508f847608dc2158190a11b0c241f58382a1170c6c1c15089877a0832843c181041d421610e81af04a9420e48f8848a10303fc7b24115822a004408b48f39262116c44ac7f7112921863fb88608fc31f844798668a0f741ec3d9507f921e24b283ec30920f724b442ec90f10b941e603e82bc90af249c42b507782a6008a83ac0e905d9095e10e8256a0e715142bd5071911641be4938830a0db24bc41cc8ef107124964938924a0d70fdc1cc50698786419e2118464a0cb10a4174506388be418649289271115417e10d80eb20bb10b411d505b886a1064109830f08be02fc449822b20b31fd44165057842602fc1159055826e209c491880e88c718743224239843605ec11c4461843608e21ecc46307b21182829c213083208a2828c2150c4210dc124504f814e083a826c4cf09f9412e1d4843308c1412636d840b0c11) (ReplayFast.packedGroup 6 0x54c178917ca18711341cd456b91f642f429491308acf15ac2b348498d0e2122816c06323d540ae1dc846480bb01747b15029888e119a813c6431032239a80ec6bf0551405e197915480bb487c02e4fb78aea126202ec05d1f6d405626c887e80bb017403590ca9f7b1124235405d80ba3d8a7cac7490aed017690f805c81971a34055803305ae032c861848680bb3ee402e901500da405a2dfc5770321017602e90270966407202ec05d1f72407403684ad0b6a3ef42df8f9480bb3ee480e806d095a0172813c2f7203d407617b901ca047137c8985021889e104280dc81320a53ebe1fc823a909342bc84545c38d72433202ec05d0a2240ac86686bd0d7240b48149149204d16fe02d86ad05ee407c80d8687225a212414d88ff204643943c090210aae1e14812863d0b86067c2df4f9585ee407c80d86ad00ba1a1c902829b06d60bdc7d791cb1f2948b685e922b91f61b32914c451244f18e412b50178a22433435c9016a44b2404366502b8a22433435c902aa44742f447d912ca4430dac0e6508b8066422a90fc50f1f7148763488488a437067c24f521987ea0e8290bc42708c148562248250a36346c43665203865205728fec615046d46ae30891a78af245362ff84fea2931a1c47b46cf87820e72366c6cf0cae1b32893c63904b1441626880b69c5b38ac7168608a1bb44b4343803711f642f424444f989f24712851d06b08cd423e1678337100d422e2709130a0af1e6c3918798a0931a143674927819a008a491c7db08d924863078236923f1aec154491d8d0e461a487c21b211d243620f9056920b1ab436648f78d5a480a477c21d23f921e602b887891db01948a448e384ca4372470c7a72091237e23c91aa91bb11cc8d348db82aa453246cc25b2209235e29391268453084c1144245842a0912125c215049522f630a90a284e3096c138427584b609d2115c213045508961098224844f084c113448588e2121244bc3a52115093610a824c849308541244247842a091a24fc473093d1ed63cf87b48f631e7c3d847af8f3e1eba3d9c79f0f6521de44b88769077225c41d482f912e20ba411c8971045205644b881490cb23bc432480591de2012458c8ef11d922be47788bc911323bc458482191de2082400c88910011fae47187ea914f238c45347e7921e1f9a456c90f115d2046487881090d3247443446d392461b4a40cc9231031201e49188069007248c4014887924622b243fc92710fd05464938150815b249c056486d924e21b2210c90d08410c9648683249013248440447df923e1f7a369c9050da519a647b86688bd723842f5488391b617aa440c8dd0bd521fe46b85ea90cb237c2f5481991b217aa210c88708410fce44183f2902f22041f9480790fe0fca192c8650649054640b8150900720640a840ad900602b2402c80701591f9e40280ac800b1f9c00247df8fbe00123f5c7eb00090d4610d8350a38b01948e242ad84ca0ab28c1c263230545563d2915484e71a3c1395125843a4492885c47d2215446e315911aa21b1e8c886505d843641720aec21f02b91cbe3d2872e8593099c16447b78f461eda3ddc7a30f751ef63d187bc8553099415442a784ca0a9a26ac47d09a908d610d8234846f086c11b423d843608f2149c26305250a461318290851b098c146428f84c60a3a152c2650549126623c84988db71e9c36d433184d20cc22a7c47f0a9d0a2e131828a84a708741294259843a0962128c21d04a1436e03a90daa23f113c88f40f78f4603da864c0792191484e0d3802285e3042c011429b8d5a0974426829a85d70bac1fc82f0a42301b4866520d8bd60fcc90688dea41f00dc8d448498d5221341b447e98d5621243f49186905b20b41f9920d91de220a450c3330321212612e84731092228414d849f06d6160c0e6520b839a482600c8112a40f1a143625205806e44b485691a8a20f187c88348cd8bd623342ce5203909a0212900c0a923ff002408950db84ca0e5486d51fd84ca0ab412851fb84ca0e3c35f82a6a31318548c451f991ce230e49188c2a35311c434391a8a3ef209c22c51eb88e647aa89ec6ad227947d603b90caa3e701e4865448988e212228f8c25d053547be08e8080a2cf01d4132839522cd42ee13290baa3db00a40f18082a3d7162c24f48cd919a247446d50bb871a42ea8f4c0b10c11479e03990cca3cb1a1c8f1c6a70d9147860948080a3bf1a148c351dda15a461a481c903100145e68bc88008acf159c30449079242241a8edc6ed0e3521e61ba88790109476616b868d09ca1b9a8ebc019023147563e891d38c62194243ec92710fa0fca8e8c44b0fa611aa8a4c58b08e61ad48a483732389473e13290ba8b031dbc1ce457d8afa17bc2c0491980ca24628a4c4f9093d0d463098236868f0d441a384109233470427c808584ba0212373c6d10dcd212e1ab818e89f3212c45344ef89f213bc3044899924222642d848f58ebe19fa44ec05923811fb649088f50cd10aae13282aa8d671cd43f6889c810f247c48c40858d664522000c0850002021a8e6c471005a12228e5c1f521ed472640988329237246c44c51c7805a16c28e2c25d0d6a0a6a8e1c0432251470623986b10b12127a8dfc8f90d9146f622891bb8c720952426c9031099212e471884aa37317e427e51b78d061b2a8dac6b70ef6)) (q (ReplayFast.packedGroup 6 0x240485e839f0912020c2a881d303c2063467e53d99a5a343417c8d08a7af0b5468353d58442087400088170236044467c53d38a7242aa9e8c19d048d17062c485c123814f3e063822aa79b06041e4820aa7970ae41318023050219fa9e4c6ed0de619fa96dc527018e08ac96d9340a78f18dc3b781c30b594f16438888ea7871e9c36b8608a783184c05a80af0c120ff411d448f8a5e123c26253bf8376070401153bd8c3e1e7c1098818a7770d749c553b18586040c9d853b9889a18dc0e182549907186c30f8c82a76f11340d78250a76b18dc0d88252919f14743f988cea76718dc0d88254a7630c449d7c4430e0a41ea9d6c44d037e09429d5d3972172190a9d4c52b0c3a4e9e9cb93a5a17219129d1c647026e205640a88f0a743128425e539f81ce08f29cec5ff0bf216b29cdc24b273320c43215397883e02fc11553958c3e18845c55393853a0e729c8c53f0b72158a9c7d28f0c114e0e20b830f27054e36050814ea7171a7c14953898ece1e629c3c7670c6a1eea9c2c17b06a14d962159364a7070b0c16e536b8ef24daa9c0c17b0af14dfe0da820ca6fb183c849537b92561ec29bcc10926ef1c14184537581c208da9b9c7d70c9d41f6382907d0f690a9e35f82a6a6e315340ae535187a64d429b7c423078b0f14234536d80e20a929b5c1b707354da6222862d0f654d9e318864ea6cb05e411a53638d360a3a96ec30925ba147a9b0c15726bf1ca42a7535d871a01d486b51d38faa474a9add35506114d661e38468851b1a6c14653578ed21eea9aac83910bd4d4e2138592a3ab14cc30691d4a6a3109c234534f90ae0c229a6c0e1216d4d2e38287b4a69310fc3d853478c621f34327434187d60b341a053458d3e1e5a9a1c0a107aa0afa9a0c4c709d54cfe2ee8652a67b1fac334533b8dea1bbc33f533988721ec2815c44720554cde3ec92e4a66b22c4293863ea6674b642ce533184ee0ca41af532f898e21fa996c49b0b514cae06d932a8a77177429d532b819e008a994c27705694c9e1938362a64b17e42815323890213fa990c29d072d14ee3eb853aa63f038c0a7531d830215ea98dc87110694c6649287b2a62f15240ae48c7905e231a98ac62b04914c4e17682e726231a6c148530f84ee0d82986c5450b554c2e06f8234a6131f64980492387a6248a29dc53b0ca54c1e263851ea60b06041b15303811e0afa980c3d308d94bfe0338118a5fb1f6423552fb8dee038c17652f985ee0dfa97bd07f0a3d4bd622383bb08c922163cf875b063622122c9c447077611a2126c1090c561e7c382851f116e22fc3f98819107624b412685930f694bce31484c725d94bc638287b2a5df058c11452ed8f6622ec28f52eb86ce4ba620382e8a5cf061c23052e5878e11b2444c889125d2196432892e910b22143da52e38c1e485a970c75b0f614b7e18d887c8c17106c0638169044917462e8860b0c9d4b7643088bea5b722b441552d991a224ba96bc4d50c114b5624084e6a5a7037c11d481d90262072833c447075e419a968c3bb08d94b3e024828aa59b065c3a7839aa597183c85a5123818603fc188824b2246496e4088836a277015c35a80832276127a92cc69524b548ce08489f2902f014c091807e8fcf078492c883f000113360a981f7008648ca1bdc25b08e61ff43fd90eb210644d489991c5093e0b44166837b06ee068c40b87e3099a1f9a83bc06f20ed4b260978000a58f054c87a52c5a4b604a489f52c382aa0cc2960c29301d6063a95fc6d90821475e03890ca83a301bc8eb81d0a57b00ac094913f25254aee31b8254822f020c08b8000a5730c2442e8816a56f1ab490f52b581020e7c4809186a56700a48f6891b235148762ae921ca56300b43ff52af92021b22956c05704ba00b43f184cd0a3e22063f98880a55701c448f52a98d5a1b2a953c6ad22590bfe344802b0d5a014c3fe87fb21d6420c46c827505ee47c418d841b05fa0bfc43e884f05b94a96022828ea547168486648a18d2a2282950c63704ad4a7e0a680f2a53b1c9c198529b80ea0e34155529980921a7c1ae8290a52f232c2cc5295804e4a2a949c68924b54a46350804d09314a3e058910aa51b4894000528ba44a0202944c6ab00564a1e3449276a50b0b2420846d98db20b22941c02d010548961cf9224a5031a24353891724b549fe34491e2a4fb240c8f7c02700a647ba93dc15306a6064293cc2af217549de4818080a4eb0e7c4809100a4e7079c00052718d0e1224243853f24df13ac4568880a4db0d4c148526b8d2a121a934c4cf0db5499e193839aa4cb01bc08952638ab24912930c6c10551497e8578486a4bb019c09e80af0225496e01882d32265496601b833904e9495e01a8274a4ab01841b991f0a4a7231444152518d3e0a42927d0ef0d9948d691a88faa49b17b42d6524b83560572924c5590911491e3569220a48b1a5489990b30911490e48b88d8a4831a84148523f884a119491ec40105d948ee350828ea47340b42c585c18b8222920fcc06903f202a291bc689122d48d68758274a46715c40c8523182f248be215861508c1488601c86890d9223ec85e90eb090e44cc26b82cb2349487e34486ca914300e424482750aa222828f5c86f0705141e02b91ec8a0314042f88506a2fb420c08991c5003248828a4c6f70e31432e35d90d885e3) (q (ReplayFast.packedGroup 6 0x42f487584890b6249642a88cef199a0d5c024819292e31a1c10f821b174e1b2c90288fb120242f4875839f12e232f4661803324b212242d88ccd0aa233bc024835d03252e9e91586ad0d56087c11090bd21d6483c3668901073e25c465e8cdf199e330c92c8265199a01244ddc47b004525c601681e7022e4f524a3c6d52281211e10f821d0b42072240bc6870d1239ac0268e2490171aa436546af83ce020a33bc6730df50586737850d1ce502ee6888272815737840558e0c80ff01540ea807e815719dc1fd840b05da181c2fa8603015602ec16b81610d5e010401e85050af2026440b8cd310163aac4b8812d1475202e2588eb110163a9a40bc2d709ca304c51d8817023e04b469d93e11b29205e2ac8e0290171a3c35588468d5f02ac664416187f6102c17686770156332405d80411bda17d430380410a0a0b5c27284bb174e025c51d812d1bf902ee0128cbd008200fc01e8d151376341c67e8d2511b2211487690232352347425d8d20815734143578677004a0fec20582ed025202ec40b80ab019619f46b340cb80b21a0c95a40ab80b211cc09482d7004a02ac4a380cb1d6201340258e311b3a096c139883d108221143ef880b073e03240b0807e819704a406549478d061aac93e4817804a251c09482d71d9e38cc3fe8d290096364433e8d5b05ee205c72381d503c21aec86c8dbf071a3a4a694c6070bea14146948ea69c671a0c303821f0bfa17d43018221217a43ac1398e2d21ea3a9c6b5c4e5090d251e09486070bea12a4282894727a60b5c6ab8d2989ca14e451d49478252032c75884e3a44a47ba05dc12905ae01f433b802507f6102c17686070bea140c4a384e312e23ba40268fb904b64a4c41e8845073e19f40a48d5f00a602ec40b49478c0e17d4281812905ae01f41fd840b05da251a688c845073e045a4a3c14f147502ee012821b1476280c4a384e312e202ec02587df02c23652674c48712360202065c4e50195334e669804d00823332669ccdb007e38a265ac38d234125f610f821d03a607840ea8e271b5e25ce1c681c692df18849cd490ba2f20202357ce1105f6088410e81191a8919ee8ec890b21da121a33bc3fb08160bb4303821f0bea088433b897d04c609ac87a867b12e6008c282896f0d5e0b5c68893d88d5f11ec6948f131d6a3b5435782f91cad1abe3578033056233a4782812900b24f8a4b7ce0d07f6102c17685f50c0e088410f897d21ea14144b9867712dd25f633b83fb08160bb44be8cb51376087c110821d19a625bc7898e3305f20bec0188e571ad60994087802302364f7a4b7c221043a046410f822113720994011847912dd334e110821d1a5a0bec08c8cf8937726ec9eb8d28996b25f433b8607043e17d4110850508f2008c132867d137126ee16982d71c6526e64db82fb05ee396a4dbc6070bfa17d43018d4b05f235ba4bec67707f6102c1768607043e17d4110821d1cfe343474189b70a0a11e401182651c7a0c0408c8d4e8cef0fec20582ed0c0e087c2fa8221043a19dc73f8d0d12e6389416c89b70a0a11e4011897d023204246a749b79c4a0b6410f82211372138c2728e731cd611e4011826527d125ce6868e7f07f6102c1768607043e086c2fa822104c643d433d80230a0a39ac23d84e50d1a00cc73789bb12e602fc4a78487014a227c669880127b919ee10f82210cf519de65a83fb08160bb49ed867705ae19f44bfcd0905ee33e233ec221043a046233dc28f04c619c4011467787f6102c17693db196a19dc2fa86070a0a19f44dc89710a4a03e437e821f0806088410e867b27ce098c011867112fe265c149862b098e41a428f89b7117e10dc41d824aa7cf087c11093e700460ae44cb53cb886e11724dcc21f044226e44dd802292e325c427184df1a2925c668e84e51d5519ee9f0867a8cfb087c110821d12de008c4be867d137125be10e89bb12fe19f60848d5709ca33e233dc21f0436088433e8023137625c44cb80a50cf6252233ec21b12de26e433e89948cef0fec20582ed27b6181c10f821b0bea088423c90f5004625bc9f485031372265433b867d814a251433dc5290182347233bc9950cf619dc33e821f04424f2a9f4c4b727cf0ae44ca53e1828242aa65ac3fb08160bb49ed821f044234a465a802304c638cc169899527c23ad41318d2907f6102c17686070bea4f9c4dc8503096e0ae29f3c21b12de19ec33b867d043e08840608945014a4f2a9f0c3fb08160bb41318e331a520b4c4ca821b12de181c2fa84810a0a26e40608945255f029415c4cb587f6102c17693db1a521bf47828e5708f63b5403286b508f23ad40198cb504221a1c95790ed114e1224243908b093e137429f8623103222dc17b851ea55f1ad495753db8c0e087c2fa822104ca008c23c847b0ce214149ed8d291d6a3b5401993e11c660a3c1588ce91e0a04a49f2c0590d564f8e3439276a7c311e475a803304360b4c4dd897101824f7e782894908f63b5446c8997108a02941cf8ce927bb016404053db8bea181c23c850508f6344416a868f13764f7468a8d1900724f6c69253dd88f200c42728eb105aa11ec23c8ea70d1e4f6e35592429a2319c423d84790436344416b89bb12e2139427180c11d5614e44a44d11843e086c68a8d191a0e1a3414782af0562344465e8d25005a016435586c911f6) (ReplayFast.packedGroup 6 0x35ce04c805101564a2a6b3c4d7226134466b38ee91c1934163878e0c936f026403e807900e626dc15c8f13013201e44db807300a238343878d051ca6388c71e92bd1a11341604c80511a0a3a0c7848e37257a34b2682c2f91a0926de04c807300f23834688870f095226dc7418e3d1a0b0c046a749b7936e34141cf890105ee352e7298e5b23ca390a688c09901563a1403980791a2201e403989b9002a383436a869b002e1ae433f807300ee01e40288e891a9634fc67c86ad004e02043fd839f210624041b486c91aea1a143918d729d1301e417b8dda9a0b47bc6824e85813201cc03c8077002a383471e8d4f1cf634346da8e730d5a0c048f78e830ffa1fec1cf86d50d7242f4841890121160da47358e8911be481c7424f138292253a782ce4b1df70bdc6af4ee98a32143c784870f1dd13ac63878e729c5f0ed41e681ca9b5f011475848a58d3211e471782650c0e087c2fe85f50c0608840258e03004638b403a86ab1b5e07742c5902d114a4394878849909e6130a76ac1b704113ad60f980a89d631a6c172828e9d5b13dc8ab4e7f827a026272bc21b044202648ab86f701d9090e003803b013109061208243241938ce0f187fe9c63011c27a91569c4f102c1fd821b044203bc079804505d1380e10f822104ca01e40114de78d2a00e489f91329b9f076c0004d9d8ba6130a6ccc6ad250d3626316824a9aff01cc33e4d35a7c63aaa698ced91b96396c49d8efa9a53446c690d07108b9341e0a78114934314e408a499f80f249824bfc88d08b125ae4298890929f02ac519494da2f246da4a4c4dd10fd250e472864092831d9c2d4493b83ba162c89d40ab81323784682811f025235140338cc8813324ec05580991bc2341408f8942927702ac04c84b71282029404f8de10816087c1fd82211276008c13182e7129e251249dc099015612c425b8941014e02946f0840b07f6086c49c893b1a0a37b47048df50d0e2534173896b018e25224a6c3fb08060ac41598ddb08ca379c032894d07520a6a4b5cdd71a4237b24a1d3e11a89250604c80ab1bc2102c1fd894304c60b9c4ca894105a64f84132897e9283086c4b582631a0e031c05f899f0a6225024a1c0ab128600f40128e09013237844d08d051bda35fc949884521da46a425d8e02934300fc6eb4943843e08840118099134214e44a149a1813202ac10e897b043625b429789a127c203040808cf89a4b1384690c03305a61a5468ad1332166121a679d2372525336e353884899af0f040db876f0735253e6798d048133335c0558099095a37d204ccde1015637f44a783fb08160b9c66b86070bea13fc66d80991a0934466b382f71ca5340671182f71a9133f617b8e2299af19f46fe8a018a1e351204cc12d0436335c04f8099140228ac0638a2299af04b410f82210046375c1698cd7014a2512679c2d31bad33be355884899bf143c6ab494f9bfa088410f90f50c0e17d427f80ab1bc23414110821f04c600fc01190f51bda04b4270894f014a268266dc47b1be9335e10f8221132a265c0114ccd9b32079c6c440ab81563822661c3b506c532f602493ba92e7160c4b8490b9df64794756484b80a612bc6b140ab9bc2332442580ab044208744858973197a330c6668cd7174e3ee428781191a91335e30385fd0bea180c71692bd2502015c02980551db2391c6ad8dbf2556432c669c38d057d333e7538ba71c51333610f822121ea12fa661ccc901563784425890b197a087c1108cc3199a38bc87a84c4999b4af4029867d1ac5330e48580ab1bc233244258cbd12e64894013811723de02040e98055108e19f469f4cbd92e6348465e8cc31a0e00ac91293d50102074c02a8ccc998732f423d821f0442098c34d90f500463454012804919fa330c9ea807f03a633364238d0099871ff41cf90bd120248748f2912d1a6234b435486ad0daa34d46848723228132f610f82211a3232f4355805921ea345401693e292e704bc0948d1c921733246f08973121604a4682490b81561c3c6f086070bfa17d4301890b197a330c71692811db1330e0138059174e020493a8e36997b341c68c8ba780b24a22485c0ab0e1e087c11090f5174e34546968d19005a479402c890a974f088410f90f5197a3ae476c86ab174d32f6110821f21ea1a9c6f68ba7804e44b4480839f1377020402c8df492e7212c2578e029097378410f8221109625cc65e8cdb21ea26ec66649739bc225cc68a86cd0252009c47d890121d60e7c9498117010238a40f381dd00b2015c7478dbb1d4e49e472149739bc2087c10d822121ea25cc683868900561b3447d890121d60e7c13a93d50666074c0ee81e31a0233f4025918c92e726ec0948221043e43d49128027043e087408b808103a6079c0ee80571c4e36bc4b98e229377493c949484b909637824b8c059093d212e9128ba712e248b401686870902483c24485b10aa2379c6698129022e02040e989bb00ae086c72f884b1b0526ee66981290102016408b81dd03a6087c110826519860abc6678d91009e26ea667c21b043a333a669c21b19fa34c41ab818f03a607d404180551a01330e10d821d0252045c04081d303ba01646618ccfa6ba063c1ab8dce9987364485d8d7a974f25c465e8cd7174e1a9435486ad19e6333c1c790d8974f00cc343821f04361b2c90288fb1986)))) (q (q (ReplayFast.packedGroup 6 0x3cc1658ca50ffa0e7c875890111b247948968d810d5248744524ca58102014c6a249bb843a227c85e880111f60204000912d00a601540e986a91a7e35d41ca91a0936f059c13a48a59c6e38ec71c883f8daa1c8c34b9140824b087408d812f024a453c6a748178fce001c40b811b025e0494871481783461f9c02180070fde058440b80810002015c02a81d31b0636c442381e31c9d205e0d187e7008a010c023800d0fde05841cf8901102e20fc02b8d98907f0e7c48087fd217a11ec7068e431a96360c36a86b9243a44b472f86a90d2e398c391867e902f38a49538e228fcf1fbc0b0847b0346383410f82211c061f9c26b84fb114a205c41f80810ffa42f465791311c52390c13182f7004601cc67c483f843e088402880570046098c711481783461fbc3f388a502c211ec701883f102d2296706821b0442046c09780ed194a42cc657483f9c1a13ec26b87fd073e42f44809131256e390a3f3c16108f6380c3f781a30436088407a91570596046c3f388d9108a0e7c40bc08100ae376a3f3d15702363834110821b01ea0b9423d8e031c4a388c02b86ad01020e7c48082f7225a1f9a3f7c16108f6068c03e8e0d04360884012802d005600a44db8e0309c613ec07a82e51c460bdc3f3cd7f19f1138e7148d8d0d3636bc172829306a60af20b0c1a300fa38340b084e30fce0094016802b00521fbc292881709f637b240bc21b044203d41728e291b021a6424c856f09851fbe03e8e0d043608846868d1901ea0b947dc8e291b0212d44528cfc8fcf383410d82210fce205c41f811b01de3ab40768cb705960b9444f87ef1f7120fe40b87e71c1a20fc02c80810ffa42f44dd8cb789ae44c468649bb80b202043fe90eb1c1a086c11080f505960b9446c870f1f7120fe706821b04423b1c27b8ead027e03d46ad82cb05ca014c7158081107e236240bc7e7025e205c3fe89ba902f04bc7068607043617f42fa8603044242f487588171bda44c426b80f505960b9446c93e51c59205e097852500fa3834303821b0bfa17d430182210d3213ec24c80f5098615b416582e511b238b471c80590d561a1493b47e79c1a001c0238043008a32dc3f384d701ba205c85e91311d4e34347148ccf825e2e9a65bc0450086001c16580db102e43ac46c8dd6902f205c10f821d0ffa228c04080830246074c6fa86ab093e160c85581c91a76075469f48178442087402c8053021e356a3f3c0450086011c10d821d01e6046c40b87fd0102000402c805700aa074c7538d911c56391c6df86870fce32d47494817999e42f434393e51b2238ac3f3921d241e3a4c76e878d1d95138e706821b044239bc02c84e3136e02043fe839f217a43ac4808ca5195e03d440b9186995f135c27d91311cd5329670682cb05ca236471249b78436088465b44e380b2383410d82210236138c012802d01de13ec73544e38236383410d822109c603bc07684d709f60b2c1728e6b2262389444f87ef8fde2362271c11b0d5632bc05c82110436011c02288171cd6389427180f30596236441e8845226a43b424f8487098e188c294927089c7011c73586ab1c1a13dc739856b225905860d18e0d09c6046c4db8e6f1d0601640b08025194905867418ead02c132963558caf01723834108821b008e01147358e250a1a39cc27b80f30596236441e8845226a43b424f85170a2649c24dbc11b1c1a181c2fe85f50c06048c09789b7194a35bc7768ead000e42aa652c6ab1c1a086c6528d0d22ae03cc0128047008a0b2c71486892485329635580590172084410e802d23ca1a1c47d88f9217a44d4243849f09ae145c289915724e2001c8a78ca4936f383410d8ed91d8e13dc7568e3101e600940228ea7059638ac8f290ef11b1138e0d1821f0436087427182651a12341c76c86a7136e479434388fb120242f41cf8489010200042a8805100aa074c6df81c7071a3a4c0f091c31b2126de706821f04423a9c23c8047004626dc02892869a0f383410d822100b202043fe839f21d6240468e8d2d123a3ae468384fb11b20b2c07a4d2d8d56011c8968eb89a3b383428c850d23ca2e9c68c8047008a333a68ccd0d0436088467c80ef01ea04fc688c2e51f71343627b84fb1d5534261328e0d043e086c1108025005a00ac68389b70a3233e4038802308f2333c17280f509ee143475549b78c0e086c2fe85f50c06088471689b71d4d341e10d82211d7226dc71b4cf9843608846ab89b71a9132de0128cb68b2304fc85544e38346138c7378e830a3216446a74cb7805a00ac7358e25136f13ec17280f48b2308740b0813f0229138e27182f91c21138e0d18e0d043608847238e5b174e388c172804501ea13dc2868e4a834702640558051136e138c038806f19f2341c0d18d091c8e36c472d80270d5614340408e4b0ff60e7c89a8901205a352c25a8e4e83470264271807119f226dc68381a3004e343417c8d2c83471ab404c806f00a202ac040839f1202068c17c8e6f1b6a24ec0b08e77096a44b473541a38132014435680ab01021fec84191f1226a1ff4038806f01f201f4108821d1db2372c65b8d3108e6127c3118591034604540a78525096a4ab475c4d079cf6394c17c8f0899f3138c706870f00fa087468344e3936e33e47678d5b09c6346267ccd111c1a35cc0138cf90a32143c696870f1a39) (q (ReplayFast.packedGroup 6 0x40c29481389a63184c6984e3d8bbe1e6271dc5df014e13126f6c5d31bd938e644a845c9c6f17549c04e318c4e092a716c42d01d60bb2715c0ff03360912714c44d08211b6e16386da9c4b040c1844d4f8856353a711c1a50c4e09224bec42904ee25f41b34e0d8bfe13f2704c1810af9380e1d48fcc9bfb174c0c38dec9beb02e411d4ded891615f26f3c40705dd37863b1876d0cfd376e1848dd790ae222a6e5c327218536fe21584609b77029c3f34db58882448a6d8c0432581368e3cf91069b331ab48db4d9584364f026c8c41f25b51abe02b86ae817700c405d434188360d026c6c0092311330e3a48cc29a0f184c6834a018c3628021b9c07906e5361e35391b690171a144054d83889e4daa6c0c527268135fe31493b09af7189c9e8407f805201fa6bac41d25dd045e01381169ae710a49874d6f807249123d0c0372491054610b81508da71e843694803842e200a402c219100902b610c80ac864b09841924d63883e4f3a68ec62d1a39346621f8d189abf00e49354d5b806e48726abc42d25a5353e30992e691bb018c46e48bd843622f26a5c427047113de34d84f684430d3411040998d3a02626a4c04d2475351602691829a7f11249d94d3ba3ee4f3a69ac45d104e4f3a698c461047602bc8684d2d830a08f2661c327030e330a68ec4450f61346631292e09a2b1d8c3b693c89a2318c422787ba8c9b1834299864c9a1b105c18a84589a131f0c30f86429a0f061c3a4857a9a0b037c9b24d018fa6443267ec0e1270933e63b4839a99bf186c3214ccd8f9603da3f2c7e504913326125925b027132de2158238996b189c0ce8248996716ec3234caf8c661f743284ca58c8628be7e787b0940316dc84b49f58c7211443dd49bb898e17aa4dcc749263926de0d7844d072d25f620383f704ee0ba24a7c429079609dc974930e921710041fa86f705d923d63b38794919f185411d48a5818208aa425c58f1031211e31587bb0f6e10c437e92f7049520fe3b288f4902f114431c80f70f761c2447a47ef81be10b413b83cb213a0afc203808b012e0d7c0b8914a8fcf09dc15f467d88a2449a2fac3eb086617d422c45fd88660c3c161845907e617d61b6830289ef0114172829287c71a5c4a34387805a1a1c3ff86ab0d0e461c01688fb11f242f489a84890b7225c21c2c38707c60e121b9c6c1219a18dc156c2ad04a90bfe311853f119e166a121c02b0d121ffa110c1552539084634390af238d068e85e90eb114102660258fb6812701a40a981f3039901761b9829a80a30144664805d0126019c73f409380ba090c706808d013213dc121821f0442024c011847b0be9024e1328ddb1a8a0bdc6f0405d9c1a090c72b824305fe38342fe860300da01ac049809100ce01a42d5867d015608448ab87e709f6068c02e467d843a27d45098a2f033a36d46d882f71a7d068e110821b01da0b2c8ab84d70346164634a867c85ff164425982fe8fcf086c11082e501d9068e0d18ea68cfb00e468a42ff80a2332433e8e0d09761fbc01d87e705fe39bc723813d05ee356a3f7c099011a024c4a747e79c1a00ec17f813d14021fba33ece0d0b2201ac25d809900760bfc73f85f59bfa28046fa459180a2332227bc1431d59138e01c869522650bfe10d822101da1bdc077421182363ab405541a399be3aaa0b0c017228d049644f88010001014670481a300fa383410d822102c211ec0928051004a00b401580291c06343427180f509523442028c12502c2068c70684f700a2084433e8e0d08f6380c023870f1d5508460d18161024a13dc028847b0422380c0238043008a39ac41f811b024642ac6ab42118346058409284f700a208442548eed1ce60be472542118b2226e473540519c1a343405c821104360884003805100f201cc07a91570fde0b9408d84a91c5202046598e4305fe355a27bc12502c2068c706821b044217d43f3800700a201cc3f784f71d5a03d408d82cb05ca379c6808e248fdf3c1473947e78bea049470687e70cfb1c3c72587ef1a0a19f477d47ef9d6238323f3c5f5090204940b0847b03461fbc71e8e7300ae205c0218d8725661f9a40bce0d09ee087c10d82211d5a008c07a811b04c60b2c6f38e248fdf16444dc4607824602022c8c0f92156164408d813f0d4e392c02b8d348beb04940b081a30bea11ec7018045008601e433e86070fde39cc0918d5e8fdf046c706821b09ee12bc07982cb0fde014c09192b31ced1fbe6a492631ac5181e6c381231a7517d60d1816108f6380c02280430d0e049470688470bea36548f2870f1b4517d60b0847b1c06068c02180450d0e211c03c812500fa383410d85f50ffa42f48758cb7241e181c33e8d051f722364165929e8fcf12bc73b46078902479448584af1dd917d603c80810002078c33e80531096357a2c8c6070bfa17d43018d6f0b223bb2092c16103461fbc3f38007102e19f40924847800e087447d8901217a43ac1cf84890102000402a81d3114a35ec65a8847199922964db897c907f08747148d8d0d123ae435386c911f62404875839f225e000403f8e8f03a632d46dd4125800e011c0928045008611ec70688a51c5236346ab868900a602043fe839f21d6240413a86c9067a1aa43538ebd1d8220fc75c48a5800e049402280430a4a11ec03e8e0d043626ec89884d7029a) (ReplayFast.packedGroup 6 0x9ac42ac35f07fe46a23d6c925087218943ad934a8137026c07d43718b9e0dc204dc9eb13ce026c5f3459f87ba116204dc3cd02f210ac13b835f057e4c0c20383290136008c069909c86e306c410443218dda49a207dcb4b12fa309418a83cd1b0610e416180fb064e4a7409dd06f10ae3ac45cd89b7052a1c1418240fb9b0610e45a5897d184a0c5420c82130f3e31a407d813b17364d7475880ff23dd03ee61282c3169602fc18a83cd083210e43cf93d301f648349c0413b96964f5461282c3062a0f3420c83f502760c8464d836d8e9206041b24321984a0b0c5a583150832084c21c879f272e2094409905910ae232443e888d0bfa2c4407c836d06de0dc48928305193e1eb429f85190b3d04ee05f826b10aa0b6a07dc43916964f543e08c25058602fc18a83cd0832084c4f489e50f3e48ec58893d327022094415905910ae21f440888530bfa0c84191836d27060b6c07d80fd060a1a3c37e87030e0219a438a87eb0a4a00ac09d53d3817e084c42a82db04d60d7c18c887d253b20949cb485590aa41649cb523b817e084c445888d10fa204c4288319270248ec16d497d88520f345a5841913d6279c6c1843912fa0c9c943929d17363ac4419881327020d7c13b8be6a4c71d3c37e87b492fb2d2c20c8d83087231a44be926327be2e6c75888331026229464986f727ba4f4a9f0c0b926d5498e1e68be704ee498c15f82010f314f7e634897d08520f344f589e717ce09dc931835f057e4c0c3cc83ff080e0ca404d802303f642740578250a7bb02e45f3936b84ee0baa4bec313079a2d2c20c8d8308721f0422f888b111a41bc49288131d6234649c088a51736327c64981b10b9e1bdc105897d0efa46742d7939d0bde12b49b5850492fb25f45f353cf8bbe1e6a92bc52500fa130a712c813272d360e1e68e25064e328c2278d830ed20c4c21a8c9f07360e640d78295173603fc91b883720de2174445830306160f7437e845f0f824652712d257086a31a49e7842b02f230949ed82c3082e0c4c651833302361f2c712931d101a213c4458b9b08be03fc3e2893321d604c416e82db00561a3c13a53db8172030c11e93d98c2a324a9e7c3cd1b762f9a906c6dd2419495e21a8ca318d22d2c9e7925727a94eee9dd91efa3de20da92bc7c1184a0b0c5a580bf0626106465183330f8a24cc8758e25104a213c11282dd05b61a3c92b4e25984a0b0c42b93bb173603dc37e8e24a7af1d1c13f8364a7ab416c61253d3883220cc409822aa79f2f9c3e583cd279e498c77653cf93d6279c40b93cea7a31bdc17553cf8626496a40bc0f70e0e205a84fc101213d4f064b59382a77741bc07f8e579cae178412553b1a21222929cfd1c911494e060af8228a6d702e4115535d886a31a45a58c251736106416180ff1cad2c4622c8d0d08322c426ebcc251c4a375c686535b88322292712ce2518494d0637e874f1ca54c9631492f0a63b114431c91c2a61f019c03782069c7338e449852ef836a128c2d752e9862a117c973c88b25c341bc72f52db886e397a969d06d04914b3668e92cd04914b062f785ff0a094ad61358364a567223422f52ad84d23bea94fc5ed26494a7610e844d035e0e6c6f092898f4e0b1c208528788520a143a383609caf085483788571cae21f2758c62d1d61484e0d69212a5031f2c7bb522788a203e4913527d850a49d63a38364a4e31f2c8ca509fa13e20da935c1a7262d496e081925aa4c709dc930930322d1498613b82b6a4b7046c90e524f8882092a924c28302fa0d92922c183273d48ee135835ea46f03fc2208e30a43b04547b2521180e2044a906d3832417214c41551ef9072217444585fca3b314bc37b8714a38746a49b2513f8a5e452275ec0f708a218e489f8ebca353095c0578e84915f22bc4494ebd8e121c1c21484510c72087412b8e851d7a02bc8c4c4290dea0a14177518380ea0aa28abc6392109451e208913f84ae44ee0598e84a25f05c40c1802282c3113c19387cb1e1246543b48eed0f32447c383870913ea0e641cd85df02c2450401081c8a24f17b411e5123a0e20912884c82708bd441e3088e6aa1e341c422f50ef89161402876d071049543962ae90dca1c74efc12a50c389a23a12471c8e300e2489a85dd06f223538961618e249cf727d43b48e7aa167123473950ab880e0fe41b0506982da008a7dbc25521360732195c32b0e5d3c4e41088929e130cac3a091089e0b177c3cb4efb8652008a776c7470f253ba62e9879a9c1b18442458e0d0aed3b7688d844126b5395e181837704891dde0c08e568ee71ddc3b94ed982e2008a5d6c31517591fd63fa88929d9f08ec230804322dd3b2e13b82b89d8f1f2c38e4ec182563d2275ec7a30c72114412b8e8521420074059867f0656104275cc47908f612f2758c0ff04953ab6248874b0d45379e6f383669d57104485082c70cfd3a9e08a81031ec93a4e14282ea9d1f348488e4e89858a3a1612a926504ad3a0e83884589cff011c24c4e7b8c7211444fa825504ae1d9c037920a9cef00640e648239046234a739c4c5242212f2737c06b054939ae24584fc9cc702cc1644e5f820218ac1254e5b85060baa72bc48b0baa15f21a2c3450821394e31c84510f7d07a60cb81e89c9f061c11e4e4b88521854075823d06a60baa723c7491bd91dce3b9867e9c87))) (q (ReplayFast.packedGroup 6 0x2c00980a8a84f1d1433f4f5585da0ba402292508e7b01248944739a392358a32dc73d0cb61ce2799cf551e663de2a12c36300920d82007c01d001e03b2a11c62d088a09226c4c4451b1150862ef84c4a7b34f6401f835e8f5b05e43d69364a83f11748389142a11b42345e6541d88661162a0dc15f047950662e28545282f122c86754159c721ecaa09d31b06fd4f661af93d9051d50462ef84c2a81f1d6c3da540d8a8a1714308848b0aed50062928718a7fb06fc0dc8022a6df10f472f53578c2241ca879c61121e54b3622891a89c07001c08946d981661b6204dce030135491630a842b24894a962a68608a53b105c22f525b906a3b6640f81ea84e3353c215821b0c2a48c445e8d8d1db1026e13887cb01353b6676c8dbe84e3026c3e08271184a35fc65150338e62057c9c85019889a4a726ebc7490c264dba3d6d3d9254a0d7a38dc62d088a41bc49292cc8bfb113c9ab409b88da406404d871b04e2213c2fe811b24b603dc37e9033086a2b8c3d68dd6a067086c21587a308a20c9c81953d986be1a7c1b1525b88da09c4427925aa0fb1d3c2d9471b99461c6c138846d109e110c61282c3020618a483e874f0f251c6e65184430bfa353c138846d109e1c6c612940d0856086c4f389eb190a2b8c9ec86151b1a22f4230834d02e2008c6bf87051bae0ea48cb86e918d14f661618271109e324c758c44302061c143148529098e4b72374c44d0dd138a61938e288e372e6c138846d280217f461280ff08563ac438d80b901864f6411d4eb19d62328a38dc2c3109e20cc41b88511022217409b83090a4a1bf438d86dd270632129edc6270b724f6a9b7c18720e54d2e41c83f2a56b1bf438e520b8c5241f282cc0b9216d3d2e49787b49b074d2c3c94c0d856e0afc03590d8909f0c4c1888c0c85bb482c16e45fd969617f41388c2527fa3d2c18982c3109e215c837809b086a4ad4651810306120c0c37e8295199a2e6c6c18245089e416295ac271184a0b0c427885726ed41660cb93ba909f107c412884f044a416416d51ef85860b6a8bfc7cf0cc141ce2e39072a0b3057c95a4f4ba2e63212429c623217e23242f2c51f0bca167241ec44b0fa64dba2fecb4b0bfa20f44f389eb0e8e1f2c40b483da2e6503408d85fd04e2040c41e80bf10a627ac5718c85075231a43a38741064e49c43b4844f23dd274637e927090a73d2c7b3914f000e45fa41ec271184917f68b98271184a040c65180bf083e084c199939708861e7c1618311104a20ac409905910ae21f44088853111a0c24181826102620b7416d87030e02015c347802b04ea20f484191f1064617f44e887e0a81b026c642540b85864dde221810326ed50262248256a80f18dc0e18258a06b1104837885704960c2430c9034a80b41644975403a4160b6a853c449214d4c0e981839aa80311042218b9ca41b112c90653ff8d2e1c529fecc25017e2d2a9fdc7090f710c863838320a7f318042f98578a7ef12842d753f58a524fc29f9c82708b91f9629f86270fc94fc60818136903b20740f852ed8c524bb29f7c41927db059411453eb880e0d2c1744f33823a3cca9f4c31317994f9e0b29390a7cb1264948804705cd4f8e0078021031911a62248468a7bf0304113534b8e9e4d2a9eec54b0ec21d0419553db8a7e1f92969c4450c5a4b4c9b453d58b9e16ba9e9c20b06ba1e5a9ddc327072d4e0612a806f04ad4d76214818301ca08d2990c03b015144ae895914f05d92c4658881c6a6071afc03882a8a5e3468403480a8a41b1f3c23452018a9e18228a3c627088a34640d292d2a1970d24208503980ce480281bc3270ed20e6281ac6fd0f7940c603481cc84e309c464283c7206111962248464a06718e48a3503184e232143ec8271203311b46424915857e0adc0359168908701ac865484187b61162374c1bf264119863b489f48cbf0f2c14a926084e31ba421482cb01360ccc57189e713d60c4c5f382770796498415f806b04e20ea49068c6884e34064818868904e2210442190eb1212245447d86c70cbe198435286a90d4e1b9439b90d9207240d481990370ec60f8a84bc5b9212d4a763b781c3073549a60cd8382a477065c12a520d864e0a7c6b9835f0e82060c0b8933b22960ba2727c6131c9d47be1cc87072281450e316911c854f1d4c3ac87e1237d0a9615390c9054a01d42d7512588660ea422e46e986261ba2848c19f0eb60e1275ec1c104a51ba63748e0387962f9a374c6e90852380c1938ebd13ce27ac943909104ee35cc930829f0e824cec33f82c705d142467ee87a9232d3af670186e908721f045a5841908be222c83789251d622e6c9dc8c9f0c4a4bc2701c09b15c6380c63446e98dd2328c3e0811b1d7a3a9a846caa107522f02715d1430e75238e31c845111c5360e5718b9b1c5631a2588c32902a60d7a3d6c3a918d11ba608d8ca30f961eb4374497d880e0d9a3d6c7cb1d791bae31c80f713ea095412b86fd0e9e065c07c908c8dd3046c32cc11502063dda09dc6eb0cb21ba207dc6fd2291026e6c1843901f610ac0bc809b184a105c18a93db079a1eb4193835f04d60b0c09d884f05b51eb66c180fb013631a46128315082e10e43cf82c30f5a2e6c10a8eb101fe4eea3d6cc25058631a41e6842b02f24f6c18a841702364d9484885ed06e2327c3d6884f05b6) (q (ReplayFast.packedGroup 6 0xf341b65559a7e608aa925c16d2495555e30f86210c362e62aaac69d0931554e07f94faaaa3187c3108a20aa9f10dc65a5137886e44daaa6c0ff249d03b6008800701d9552e8108644aa931b0433f554798f616dc6404f3f972e3c962db8b9298172fec8a38c0a9e471884412881320de239c12581270c89047608e8f231e4a04a479f4e7f89f639faaa2c747050a1a8aaa1c61f2229550620c9114aa7f17fc2f8857aaa7b107c1145507aa0e24baa9dca2f0c894c6698c88e4aa730ffc12b553782f2083aa9ac057227954ce88883d881e3006400580f0aa63055c0c6552984c654a2a97c4391b4502ce05984109c9f10ac7274e29843a38a269ac41f1a6954b68978460a49310a4141924927d60d7aa95c419045554a613382e8aa4f1a6c37d524b8a9a492aa92c31106262c22a91c6c1279153fe7668d2319ca3be4a7f8ef6aa4341c494e551f966e31d40608a6295972b2c56485bb18ed2b2e2de85b715955476a8e8add0b76325aa8ec5bd0b6e2b7aa8dca43061e298a6f3c04d1bcd4fae21493ea9e5327cc2de8a1c994b187c6524ec19e523b023c5c78b06cd546621592ad06c60d84131912eaa2f065c1a7549587920604a4a55158866444a156c6bf22ce0ab215ac2630569544e0608ae8aa231b7438c4945928a252c18889b4928b0c4c1878944aa1f0374011524b8652492a33bc66b0ced3aae2148eaaaa1b230c2af550b87ea1efa834c04320d10ad613282b4aa13204c6b152eb88524baa73fc6991cfd53de1d1845c9e47048c08f8f22a733106420b8b12a04320c4124434f8c424e641244345869e0d12795c7a3064e4082030c06100b9379e21480470096379a794cf291e9a04a47954f29825a04bc7914ec19fa23b0479453bb80de01c49dd54efa9de53da77dc42b0436428477d8410aa0f22c432254f7a9ee2e92a77c31329dd233e07088ceaa0b0c3c1898a14aa07188421b95018c8a20c412554ff804e04a4065438188660e02a7ecd21049553ee220896ea9f310d494e8b66a9ef0c4451454f58bde05729cdc621086e4e6a513c3a9144d53ce20b8a40a9e3186c2cc4e77802239daa77c30f144553b63098d56a9d7004c003819285fb110410a82fca84f1cfca1354e99ac6209c94e54e7814205325cec439086e2e72988c2ed00924c42a72c18f1f0d538e6a4828d23221402a70c5d702fe083aa6fc3b908d95376438838085fb41bc436887d048a0bf41bf54db8636527aa6cd191259e08d27b0c19b1ec1535e0bd823ca9ab0a7c15e54a5887a5292a69c6130475534634d8292a99f0564208516d8db245b295fc019065a4afa5e0cbc1176e0e945e65479a8f231329ebc3cb27ad533607294cb82ee08d2a64c4510cc24e1c0e64159872605629e2c433278904767a48f29023a3d92701c0091c05531e004800702215316a149030a98700fc054415982b21cae3958330a9830c6c98dc43d263552763148103293952fe1ea820ca97b03e49db54af8c2a05dca5748f391e63462982c749260952ee0da80670419438e31b90e29a5b184c21680e51a59503e21f940ea97303fc66454b7884a164a5a0c163168152d683f946ea96718dc8d650b1863642c21a1c415068552c6445929ca95f039c11b53c3835e0822470d3c311c152b63499132a94f1d84a5354ab8e621e42a54c7610ed64ceaa53c76b279144e635e9138a18717e486143058f6a1d3c18254a5906a21c493454a3a93e20caa50c2c306223ac2a4fc2c30836201a7dec4271f7938b637b8e2ca4d30c6c1d39268a93b1c14a37549b8cd61a6c60651b38cea46caa4cc3a706854e7e9cf8e5ea92f0e9474154958baa413aa49c27b05d54f161d293c4a92309ec15b548f9bc621f2a46c3d5057942c620e90b12869043e00d8015021d522e00c80130225013e24b804ea8c71d9ca315489874e0e0aa43c7cf0b25178e18492dd10b2178c40352df88764b7aa42c82b290720449fa482d863620b2a40c779235d1cb6396854d0661507e222941ea8ff0cbc1cc5415887250528b1c43f281e1d6c0cf9162a8fb15f430b540f8c4a503a9d8c419276151ee40994349683059c5a05479874a31a2a3bc007093151d64139434a8e70eac9f98d74a8e3098c13282b687d7173c3b78798860b0fac18c8304a8df131c294851ea16305a4858546d84f203a4175546b82260962077c03b01dd42a622490a8a8d310948ad5467833e4c0aa32c32d0735518e2e391aca8c31124a2fc42508d551763a78896a8b706740f554598bae082aa2bc3bf073150ee15b943b057935ee0808d7aa8ab058c7c343b7888e0edc233545387ee0e6a19cc3391f99501e2269406a8a31f0432a544f8f9e1eea851c4470f9e1da4851544d8dfa1c5aa25c7d30ca9512637e86dd0e2d511e3e9846ca88b0edc8b94ed99db220a2a21c85926ed26de16184350606201c14a8319136d51063e58660a87f10cc686543d876e11b2a1dc03f27150c161cc829506094c0e21f875b22c634628aad3b7035e4c0c4db43e5888a397a185c32f0e7e4552183c30b07ca0c1a2c0c76f036e16044cf93d4a1df14bc8775439a82e17fc89053c5912e4f1422c54378e8a1e6aa1ac41d02d208a2a19c43308b9388e21e8e22a86315148ce542f834e0cc2920c04d24814c6e0d2862707064c6c124542d90d220d2a15c067022542c68588342a853) (ReplayFast.packedGroup 6 0xda40f5881b015a05443f148219c1649546f283a30d5a015c8f8843b12020e7c941802d228a0c6c189840524d20e0c0cb819f07a22e2495d8c80900b208440281eb03321f8a760d5932551373634387a506aa1a7c3a68551091242b495445079bca382c356925505f249942838eef025e37341aa83531e36369434280291ba71b248bc91449b9b015c17c82f71ae21a8423c86ad23e21e9c302840f0bf617cc1318ec11e3a44e476d922523c2000469784f71e2a366447c91350cf6067c6e6806f1ba53b0602b82f905ee35c4acf874f06d21b0c6e680731ba634bc91291e09ba7015c27b80af1e2a43d46cc8153120236941cf80290101141e70586cd1c164954356805723e20bdc932959f0d6e4b1c9128dd306d247841b588f9226a19ec283858307964954a7f8ec119f643dcaca54ff9b8a43dc6814ec1810e17ec202806f03a2472ca7f811b23523b02a7fc08100524ac46cd90f789ee56c26e9c05723c20dac6bb8ef31a6e04bc04080010052074c6d4835309ee40346cc88f9226a19ec2c1819f1ba601bc87b52c7ab3e1adc35c82f71aba3b8c7648369025e3704912806f00ae47840408d1b005202bc9638d92a4cb015c17c8e0b05ee567c35695a311f224041cf91e12b6a1ae435b94ff1aba3b8c68d8369027e02bc9328dc0a9ff567c70586ad05ee015c17c95a311f224041cf91e12b6a1adc35c913523e20dac92a80870e1e141c25a82f71e0253fc6b28369027e02bc9328dc48a0f19ec2c186ad205a141c44e8dd31b5235dc03791caab6b44d46b88d2f096a12a409f80af1dfa3b6c089902d00de3732ad9c7a70f4635a4385850f0d723b4a345ce550d1639f2ad8c78f0e3d56beacf8e7d2b5b1ae434555ab83a645da27cc4f90cf5569610b8219195a09743f5559982a607dc0e6534583ce07846cd52b1804e00a467f5255810e0af224fc6ad00ae23e44809083226a0e7c8e2849f033e4a0a720c6ad240d350e34392b08b7f390417c8e9e86eb1dac2d44087810e16fc1ba8ed28b7f021cad290830562395473e91350f4601948e2867b05f20dacad78583236a3c2a1bac2b10566021c73e95a521063a6c72a83751b8e16fc345c2f91e1516fe253934486eb1e9c3d1925505f21a943858f0a810f569489a908305660ac43d384050f4610246f286cd11f642f404383972b561ab417b83750b7e1e942fd87a30c0236e46a18dc500ce56646e9868b0b561dec17c86b71b991a2e3d38605081e17ec2f9826308f61af489c959f0d361a7c6de8dc91ba21a2c2588dc2ab3337142fd86010e9e24642d68dc105f2170c6e64375ab3236e4ad68dd306ea47142598dc0ab5b1e8c2598dc10cf60be42c191b51b99566635687a70f4616fe92a836905f23a7cad08ea2810f0ac436688fb217a021c35286ad0b7e5662043d5a51bca420c3d287a3010e56ac8f8836b2b5e56b435e85a70ef556b689a908305f247c41b587a50f4656b43bd86b71c2556b63d387a30b06127cad655af856637a4042d5a52106021470e55ab856237722dfc409080a0ac415995ab073211ec01f87a70f4a17cc30082632b3e19fc722869f04fe39846ad8d85012607cc0a985a10b7d56ae23d87a70c0a103c2fd85f304c61af425991392b3e3944258869b0d3e39147268e590d163982043c087094e56aaad6d5a11db556ae15895a8810f0ac404395a99bf201946ee4e659c9a0194764408785620acc0438e651bb94d1615984b308f61e9c3d282630d724d1433f4e659bd20dd470e4087856237943d387a3010e399417b82f90eba35c2732c7a70f46353417d875d1cb9021e1588de50f4e1e8c0438e6505f23c743aec6b90e15021e1588ddd05620accad28de505f21024202839900d2021c05380a508f61e9c3d287a304c6044c73b858309421d7433f870b0e421a7c78d55a783e645daad2c8f92b471b3470555a18d6e1c2aacfc7a70f4a098c23c86a10cfd1a2e345855709be1212824c47b0f4e1e9413190490cfe1a9435c912d22023aeaacecf1523ca3ada824c69b0d3e566c35690491cc1566e8db92071e2d566635586ad1c91565e17b8e5d0a3239226a3cddd1bca0bdc6a355959ca239e417b8d64ab271a1c3428ebea2670b5489955918f864ce2ac7c4270469563635d82b8a29b18448a6857e9e9718b4221911b0e0a20e47a5558b82ca3b649f65589886e188488a5587820214aca81544f8896513aac2c19b223a0e9c92d5583805a1a342445581a9de3f728f0c02723c1451602b80808cf71ad48a244e589ca00cc33d557f88a20952884d10920a54d1e3069346aa0f541c99c5475a8ea1162abec42729a554ee30f953aaaf718442bb5579844e55de85c8640aaeb47e432050e38892438aab9c19b087a0d3aab8c3d30fb24f3aab7cd75239232d2ab6c5d3097955ae08492f6aad3107411455678886329281bc3b5206d55961ea93ceaab70ed40b052618796498271bc6131c6d37f63a48dfc9b1b086c6c653258832556a234c42708d149ae0b7926a9987110c992440b8856330a1fdc40b00a21b741fd82ec86f701941bd47e980ca1fa2120c215048145f6037917c910b10fc442424d888a0932178c06f05e134ee20f8d3aaac731f42de8ad0aab31064aac53198c3e4c64321552388f60994a915561883e08aaaafd40520a5557630f862116b5556e20f8c0e86db))))) (q (q (q (ReplayFast.packedGroup 6 0x2f3a332ceb31d5e1ac423980870e261c4475b8ebb0d0646dc47d86570f123afa32bc6d10e42169e4d487ec8b47019447b4571807e3abc34386b10be6180423785771dfe1b1447d88f9217a44d46ad88dd1b3637141a995a680bf016402f8d65097633022b6c04924d913f678d92991b49132e7628f03238e3c82210cd5b0aba1aca150c0870c0a17cc27f8daf09f905462868d70824b098c35085072b5e3952056cced19a20be466a40878ae210841508151099602b413185070d361a7c13d8281024a021a266c05503b64a0a092ce0b023600b430285f3024a04a409184cd09fa347c8b78d60899b12bc70a802d0d9a23ec85e9131238e135c691916f1ac904967438e75095e1b3473c889911f5021e13180ad0a0e09fc140869f08420a840a884cb055e17cc30080871cfa39a473a85a3095e15dc2b6408784c602b4283827f050209ec34f80790d82108415084cb055e021c0928e0b0b4636e402a84cd0d99168e3668901073e373c6d64125824a168a275d0ad1ab504962f98601095e15dc2b6802d1d363c3477b84eb024a16c22b6c02d0ada3a8474c922d0b6115b694684eb83a645dc9a244219be20a8615080ad04c613aa0a8c4cb054202b4157826302a21a7c2838e951da639c4097856d1d521084366456d84c602b40a8869f0a0e0a842b68ed71da6132c3d385a709ae138437d82e51a35169e343802d245a121a2b6c0ad04c6054434f85070a4a021c25f84cb015a0a8413181510d3e141c738812f1da60abc74a959f0d4a46dc210c901073e373c0008dc103a6079c0f08ecd1b2615b48744151899602b4157808704c610840a885710d82141cacf86810b4e195c36488fb120242f41cf856b1d2239b46de812f1b9d195e73e8eb31b8e04bc01684df00aa33a22d3c0790d824a8c29284c48b474a8c2624571854237e22b5c02d2045054615080ad04c60544275c6a10a0e37e20a8c4eb0842132c05682af02a21a6c140827f1d3a3adc7408f172b3604bc47d8901217a0e7c12e8d5b1b9e00042a88da12b5637220a8c4eb0842132c15080ad0f4e098c2838edf1d52481c016884911f6346c85e913109ae054476b45078f4e1e9423d954889d70a8405687a70f4a098c7698f0708f61b04283442189960a8405682af0f4e1e9413186a52b3e13ac2108ed31e0e11ec283c69b0cfd108605682af0542132c352959f010e098c27584210a4a1e9c3d286a90a0e04bc2aa869b0cfe11ec25f45559d3a403478b86cd11f6240485e839f238e373c77c83231b91141e15087a70c0a103c2fd85f304c639c47458e8108f61a6c89c44eb89d610867488eb31cda3aa4354812f1d861b34480839f1b9e36f42d3842089d71a9432b802d09be121c44f90bd100223ec3668e9b1cfa3b4c09780790002079c0ed8ef72546371a265c08719950da648386e28543021c1508cca8647168c21042a19c161b341b480ad0646567c35f82a1053e1e9c3d286a108f245046f286ab11f244d44b8858312020e7c27584cb113a3872275c50d1c25132e02c8507005213ac265800103a607340a99345096a365a265c11b0246132c70384b503ee365a275c4eb11ba3c0425a8ef28a0f020c04081d303c2076c08d8123099613ae6e284b51b85132e73b81cd0226054c69e4369815a0c8cacf86bf0f4e1e94350847922820abc74f8ea30d9a23e489a889d0a1a3a6425a8e968647016405682af06460da47348e911d42132c13e8277123a133601688fb120242f41cf91310102135c08d81290246344c8b78d5486d30c8c355879d06d200b41c384eb1972350c0f084cc89d71a1c01684cb06ba1ffc1c3802d0d561e740f08ca7099b247447d88f9217a44d412e913112e214fc2b184c70c46494a265c69f0f4a1d342a8891d215a09721b4c3231d7e0da40e981e703c2076c7578d8f1b7a15c4874436986463afc355805909960da44b844cb9152229c40089010106045c8db80291a2e3adc6c784c986ba13da1b4c58306463afc056805906d236f42108ec3113a3abc2648d170d9a24041cf80830052363c1ae84cc8993489408b44218f4a1e8c35f83950ef50da62c588dd1d5e1dfc76143239be202b415783230d560164239802d070e0974898855523be23e44809135073e25c494180810ad637a405682af1bca076c09481231956131c31186850e621e74441887f10321fc445588e5116e425c275864128de1d3c39086d10f261f843eb89e486471a148ee42f3809249ea056cddd010e332c056908311f22414705425d8d0e47320a8c2e50df502b67059255015a09740a8890484bb00b46e640ad9c16141c7608151015a38520a8c05724aa382c2838de512020e7c8f088f9226a0be417b86ad23e20dac75d8d591a2e02bc0a883691b7a01bc0cc8ea90cf6044c2c1811b239602040148d8e83331e9c3d1875c82a33aec3d387a32b423b0a056c05724aa382c2838de51d8224041cf91e111f642f448388ff2b260bcc17b86ad23e210ec12e83a30f3a11c40169131239a356c2aa92830b624514ad2812f06260c4405687ed06461c8439986e502a2132c3f18199100647aa0a8c80509d60fcc4598421105e089a056d2551c16141c6f28ec112020e7c01688fb217a16c402b92832b2647342aa8d5b226211c48f0891105e60bdc35691f104ba0e8c33284c9100a21d439b831b1042) (q (ReplayFast.packedGroup 6 0x4d8c14d80251acd13ae1318eb71d761086736869b0a0e0be4722433b84c60cecace869b0a0e412219dc47b010e1e9c302840f0bf617cc131833b1d0236bc34d8d0f0a0e44e40198e3f0e2612bc3c88dcd0f310cee47d90bd010e0cec78a8daf1a5e00cc2578efd241e16c427e433b8676021c4cf433b85f23772153c78d0cc90a6e3d3952680bb01746f8405fa26a420c8e2867b0eb62faa02ec29b00ba00dc0af805f0542021c2f98601054e1a7c2bf833b0d5610848728ef08843408c856891c86773bac78684df0aba2f4a153c29b0d1a1b7402e803700be0a9c35586c921ba23ec2ac855d217a1c7c8118ee70f123bc2153c29b0d1a1b7402e803700be126c043840d07fa3bac26f8487097e226c01f8909051e0b2c3738f0b05da4974ad9429b80ba017c04383fd080a1e8c14d8eeb0d5643742ac855d1dce3bc43c6878906750a6e14d805f093612f214dc05d00be0a842e9829b054e108478380871b5e349a210c08709c22f4c2ae8f0c854f017414d8cef123a13ac210429b810e0ff420287a30f1a1e2414d8cef0ae20a9c78c4571810e0ff420287a31b5e0a9c69c429b810e0ff420287a3054e3c4202ec08705364a6430085f300ba174c2bb4421810e3c5c6d78d3280bb017402f8dfe875b00cc6b5433b9dea0a9e23382038bb21a0202ec29b00ba0a9a100c50d1e29018e2868d2e80bb137c2708203010e4a64024805f093612f425f8201075a0cec894818d285215c46898d331a4e340c348806300ba14342108d0b255634ba2b8c0871b5e04f42878d6c8677138426f808700920cec0548067084236bc70744218a1e33ea19dc087253201242f9833b0ce2355c14743ad8092021c2f992cf031e06446ab94288407021c02f849b0ada0d4c34d92cf1a5612f425f82030842037c0c742a780be0a84153433b87fa17cc0469519019a08ea14dc05f0542365c14d82a7810e2f5214dc08709be13846d08daf19fd017e04387a50f46017c2da8e0b0d560cec34f929927f21d3419983551be21a1c1c3912d240a23e447f8d8b198a44d443d803f205a35f41538da921b63614032829b0cf60dac2c191b51b4a1c1424185b717bd0a9e355902d1afa01a42da849b08e61e9c3d285fb0f4618043a785890b4616a44d28be51346361429c9141015236940e986ff054e0eb219dce0b0d56017c2da849b0be618042bb95930dc63afc36588f9226a40b46de833b0ab6363c2d384c086773afc2da86010be615dc04383fd0812130401f85a71b1e15c419d8e908ae315c40fc81411a8d1b8e705805f070e16d430085f30aee1aac37185570ab233c46d385a7225a374447c913520591b8e02f85b50c0217cc2bb808717b90cee1b1833b176919961aa93f90e99169e034803f010e0ff42f981f3298644a40a1823a8ae30e34737445783be48e202fce070bb219942b884570e621e4c705868500be021c1fe84050f461b8c2d386b31d491b8e2ec8665097615c404383fd080a1e8c3598cf68d03465c5e745a78d561b2c47c913511f642f4480808707fa10143d185a70d663b122d3c059073e11cc3ce84cd0b4e00b465483232b49199625d84571c161a142b8805f0f3a1e0c65d8ec31d4633d448e865791f623e448090bd226a0e7c2d3464b8c8223942c7d0bf2939115e2b8805f08ae163c70a45a78d5600b48e684cd12e2121c29f8623098e23322c7c05f0b1d165602c802903c2020a2c7c77f1c39115e04383fd080a3a647808eff0efa3c0c73c846708ad15c602f8e1d0f0e126c77b86ab1d5e3bdc34380870be6180429c84c108de15dc77f84210c96366a210c03f06a607fca14819080bf126c02f84211dee15c4260442180be1ac4043878d0976195c2108ce719e21a1c36288fb11f242f489a8d5b11ba3314663856d04060bcc2a885a68843017c32b86b1010e10842b682030d02382c36288fb11f242f489a91cd11ba15441798dac8843017c32b878d0a6e163c7868d9f0d221c84210458f805a01643c683a30d621494043879d0d0e1b1447d88f9120242f489a839f239a121c46e8971098e16542c79283010219946ad8ca710fe206c0f546658f3a32e46d3887f02ce2394320809b176d195e25d878d0d623acc75f8cdd2b261b1439088fb11f2244489a88dd1b7a07f432b855105e6363c0148eb30ffe059c39b46578f1a3accac986b10d8a23ec4888ebf0e421cd2325d0af1ab5169e34380870cd61a6c94d85a719e23c5c73091cd215a36622d3c6870e421b1447d89110e69017e703805f1c151276289887e80bf199434386b10a4a11cc043879d0f4644b447d88f9217a44d402f8cb1097633640168971226216542c784c710fe239432084830ea21b8c75287130e22192c74e8e9f134e1b443f644838a6e2fa202fc6b1225a23e42928473010e1e743d1805f136214bc29b85cb0ba62f5c5f48be517be120c263861d0b1e127432088e510fe085c10c87de80bf1ac489686870b4624041cf805f0f563884358912d12020e7c34385a300be12ec23980870e26169c89688fb0d0e021c67586570f1233c22d3c6b1225a23e489a88fb0d0e11cc4b887510dfe169a02fc6e300be1c44709405f810e3c7c73384bb25563a3467b8d7900be00b430346e38f82021c1fe84050f4614dc359d19708ce2f3a332c08707fa101474886651d8a119c736845788ae) (ReplayFast.packedGroup 6 0x352478386f70281017e02f8323004a021c02c9225010a020401380631b5e0802042c025010e04bc0958e811b5e343a02fc0250006567c04386b700be016419d8e591c7e36bc097808525150cee00180592b3e1adc01281511bca04bc912914482a3000c3508087005202146d7900d1b4244f42b68e9c810b000c3508087004e4ac42b682a680bf000cacf86b7010e49041998cd119ea019489e8cd906aa33c4390880b0d0a23ec4888736804b1494001959f0dba02140a8802519c2021c001959f010a054467386830d4a1e8c24d83c519a20cec35b86c919ea017c47c43c5810a054400186a108f21e9c3d2838fa2820c8a0a8c0870006352436e840d07fa0bb4acf842102a21aec1c783c51aba39c417b8e48878b054404380031a921b7420683fd05da0e3cacf86b70d761a942878d4d1aee35a403286830d9223e489a84b9238256520a8c0870006352436e840d07fa0bb41e28151071f021c0019241009a11e4204860104c60e3a1e2c421078a3b6a210c4ad00050f1636e80870006352420683fd05da000c25680872482013423c84090c02098c2888d5d071f019c09e80af229e02a487a921320d205720a8c50f02a10cee67083238a1a33b2150c08721f64902042c6dd010a0a82153cd271a1634dca9a8d1285431494001959f004a495a101d405198506660f38878819315b42bd40858006567c06486b70d7612ac36e85d3252244643c78de92b5202146ee41419b3a4a42064c5252a2101762868f0a804b1ae438c4003800614940a0807d019200943608079219a172c2624025819200947368e4505f2066475d4025800601740a080250ad642f447d8d991bb900967598e7d1caa00b434684df025e0094243405d8282000c1018eb71e0e00b4343805d1cb23a0414dc6ad025e374a02ec20304c61e943d380c908f6017478a86b90cfe1a7c78b81411d6e00b47838003010e4aac7408d6d025e014c04087fd073e42f448091c710163be480687870aa9017602e82038406032423d80030a4a0a8404387a504c636bc34d829b2676141c35c82a709c20cec69742a784c60a9c06442038192098c1018eb7054f10841c74203819211ec001852505421e9413182031e0e1a6c14d933b0a0e1572101c141005a01f406480030a4a13143439131113e42f440088fb0406478c1e242038d0e080c9548e58840703240a082630a0e1a7c78b880b201a1e1c19184fd1d3905060648003010e080c153814119d633746d783c519b632fa0a0c141071e383c1e2c47b0006021c3d387a504c636bc34d867f0d4a1ae44248d2e871f11ec3d387a504c63adc75d869b0d7219fa0a0c2630282108475b41418d4e000c34386c511f642f4845806d007e11ec29282a1010e098c0a08daf0d36141c19dcd0f05f2342a0a0c3fd0be634ac0a085111ad90a9e101847b0f4e1e9413185708407000c36e852503321c620a0c13d015e4564054802302d6118202ec6fd2802000e001805d1da6000c0a08087133e1a2a0a0c0031d6637fc23d80870f4e1e942f9860104c61ae433f869f095e3c342bb85591ded000e02e87a70f4605040018ea90eba3aea001c1411bfe000c101421180d23ad2101c05d1bf2021c3d387a504c611ec2588ced0d7219fc34f84af19e217cc30085770ab23392001c1411bfe0174043807d00063b6c10184c10f461c447728beb0bb21e1c2e586811dc62f8c1dd875b1785080e02e807d09823b6c04383fd080a1e8c388846704063b92001c1411bfe021c00182a703323c6c19d8e5d0d5a084219dd1cf071e3c743548211842212bc77e40039bfe12bc0a08dff010e000c35686a9245642f43668901073e0cec74c8e511e02133486d8dc48007000c1e290bd090723ec8db43c588f6000c34180870f4e1e941fe84050f46098c3648901073e0cec77e86b90cfe1a7c38885370d66132a19dc02d238e483c1e286af067638520a0c1411bc90cee04382630d3e4a6419d43c5810e3a4474c8ea1241e4a646c542a7810e1e9434f9299054d05066ff80c909620324043814105f2267c72241419bfe000c34184e50192021c1e2814105f2267c68543c5a3ca23ec85e8dff01921a9c00180870be61804ac190dd198a4a645ee84af0aed05068f288fb217a37fc0648087028212bc672920f0aae331494c8cf084470be44cf8cd082834794480839f11f223ec85e84711bfe032435380030da21a0c02e80870f3a1e8c016913109b605045198123044626c43f0848305f2187428e8541133e32b44404223810e37fc00191e511f642f40169131019224041cf81411466048c26d86dd00ba088a19dc5071b09088e37e87170f8214dc314851d0fe62f9c47586448283046c09f91450102014c4cf8d4c819301746fc400380ba0cec7548ed7010e39c43878edb0006338434d803f05220ff420287a305f6357403381410e2602a47728537078a1a02001c0871b5e346c7698e710252000c8f2870f1db5009648d914480071a1c0438daf1a3600cc47d8901217a20241cf80250912045c04082cb0aa2074c00180550192370411181650e7a364a19dc7a70f4a098c23d833b0ae33c1c34d85070cfe157673e95ad1ca90cee23d80870f4e1e942f9860104c60cec35c867f0d361a7c75b8f17095e3be42bb85598aae2f72275d2230b610cee19d84ea89fb13346e44025810e))) (q (ReplayFast.packedGroup 6 0x1da4a2985928723113c31c825513ea0e442364803888255ba3ffc4230fa6112c9ac44cd875e13323f1c16303d51f8688d84c70212149c97b47df888252e23d5c44d035e499a3d3c7490bae38223cec4c710311ace31c86b28ac750d446385628f134e1c228875d88f6008400b847f0f96447c31a8767038e16ca39ec30f0e770b0c0848edc88fb11f423c86150a6a038427f433b8bbe0cea232c423078e11921e1c3c308d91cce30a80e104791c861d790288d1f108c34746ff88a24eca373c61526e91b8e193844f19f11ace2288e848d5f028c1074691904e08a2347c327075e0d8a345c327075e111c1cb467188924d62332c3cb04ee0d9232bd0b90c8d193e22193188b8351bc85f88248b7f065c3a785ae8b4f1f04980438f8c32187c310861b071d168e22790368aff028ca9b45718a5a19121ccc9d70732277c2de8969067626ba1ccc47b08f211fc3a48f951a0e15f42f6897902be06048298969104a16ec49289e3073216a44f8874f0ad7187cac8455d82ca55e22adc4c7277915667e7863e8aab044c914424d898e14a412645418e9a1e6a288c4492541141e319860f0c9d13f62f6846089cb10948e844dba3f21582266c42324190e6631a8398899711ec23c85df01461302233c5cf23391086310843d2a95103e4f189690042005c4c881c9033a3e02130c50d201d097e12f8261100d10263e594c8878b11ec23c83ad8a7212f21ccc47b08fe25021c7c47b08fe26244a08992867711ec23c80a709810c8e22887d3062f108c23542a78c3a190a150c43908b9088e41789ba84031a1c32b41998d5248120a8d083226a486c8f841418c66193a095c4271a61049651280bf15f902b634683ac810f3e847cf863d1f5902160428f9d0b1a3fca042c58b0b123eaa031c50f1ee901763479132804b1af446f400384c61e943d38087000611e46a486a12482567c1998025010a02b477381251d2e018c2a892911cea017423c87a70c0a103c2fd85f31c9a04ac256913919c60664779412b9c9a3b2448c82f91de61adc7774063815a009477580ad004a049474b80851dce000cacf808700c64a646cb81e502563bbc35c86bb0d6e3b2473285c11de504ae056808700c6000c9208d490dfa1d248a4929080c702b401280032b3e1a947789207004a02b4001959f010e490419980851dce3bc434280631dde23ec488873b0e423bcc35f8e4d05f239d2092c085004a02b4773808700064904199959f0d4235242f9860106aa15b4778857b1b2e4a442ad8eeb0d0a4524031c6b90d761adc7648e6500c63bca056c087000649040568749024902b60438003010a02b4350856d0be618042bd8124815b000c05681258a5e4a42056c0850006567c04392410666154425b84a9015a336474d8e991d423a54342805900c63a8c35b86bf028102b6001959f024a1afc35b868b000612dcacf81250d7e1adc254808724820ff42048363030202b4366812b1c923b6c17c8e7082573794001959f0d4a23e402c8901073e0214043959702564784ada412b8f460be472881e71f3104960018087248243ec042c085004a37fa064d1510cb5021625a800280bf160c08d917c804b000c02f84b9010a009404380032482032409287490f3618042f989b92b3e1afc35b85251a9237942df91490fb21f5c8468527178e2efc1d48a9a824b000cacf876d0193021401282a100050216012805f00061a8404385f30c0211bc0644025810e000c6a486a108f21e9c3d29291004a01768a0913e804b000c94880871a9244fc001929100be12e401280871a92017437b8ef880bb000c350805f0972567c35b9291004a021c6a4805d024a04ac94c856d0f2d0176001805f095a12e4acf86b72522017401286a5010e352420683fd010a11bc3cc92fb0fae28b42958bda824b000c02f84ad252200940438d490ab6049423786f71dae3a7472c8919201904ae37b8da0810b0214092c6f71e2d021634286c50dee23e476b8e59201a44d403291c080c71c848e091530e75017602f80250006021c3508d490be6180425c8f0700ba11bc2b6857b0dee4a4202ec05f000612e477b84211da6567c35084790f4e1e9474d80631caa450402e40639232143478786b71e15017e001805f024a04ac04380030d42018c2b6924106aa017cacf86a508f21e9c3d281511dbe364c3428029010a39c414d86c71c9224048a0839f1db60bec03f8d5d1b820e349b6415184c6000c35085071bba000c09582630d42141c04285fb08f217cc3d38605081e44e4012805702a24a2a095c0870006017cacf8ce10d7233541118cec80c7017c001959f0d42098c0318ce10a0e1ae4056406380be000cacf80630d8237e2031c05f0006018c092c1251da5018e02f80250006567c04380631b5e04ac7388e951c92015c89e82f91dc61adc76d412b810a000cacf80871a920b2c350804d08f21e9c302840f0bf610142f9840904c644e435c8399054e04ac0a0c5bf1cd104ae23c812b1c7e397436688fd12020bec431839f1a9a0c5c08b8dcf03a6078451381e71b66361472885a105e104ae02b913d1d160be478e40638006567c76b8e811cb21ae417c8f1480bf018c04280590006017c3d384790f4a1a848a08025010e01742868f151b5e4a5469740638f4e000c23c87a50d420e3c02fc00300be126c0128525010e) (q (ReplayFast.packedGroup 6 0x359631a94629ac30c4ca3a4d5da8e226aa6adc31121010b667b182d91ee5356616b8fbf05a63f5a16bc2d905ae3ed26aac96513820eac4e94d4d863652226a3c3a52981350e3b985729a7b0e948584d398186030458a4a1b8a4e286a69bc09b1461348669082489a6710d418794e89a6310dc18990f12a9917062e088a49a5f42ec4124d2b9cbe14ac84f4d27833a16ec1a74d2386264fc2099c4c70a52204445687f3026613a428e807d0902126c2604d1f861e116a68dc7cd0bba33a268bc3e5106226c2126c21504993456085800e9a27095c9c08bb68eeb15340dd85ac8ee31dd43b8867e9a2316ec66f4d0f8f3e1424286881912521eba685c0bf05ba4e5a681c7c3134533ae3e18cea99ff0f3410446918c621f5422587ba8543106434882a099f71c146d149a7934e222a67cd06f20a133de31a87b699eb10dc678d25b049133be050820e99db55ac88d4ceb88723292674c60f26cd158e0b4856299cf06749ed4ce585be0b8c208409d813a02440114ce38ede06dc9ea4ce1815e010c0074cdd84ae336e1fa823a99b31da46884cd58daa1bea303c0530c0d278e0ea89e28ad31c942b4874c99a31da48814ccb8f46114484d4cc78a7e186c2cd4cc5835206cc4b4435b8c42408432042e1808a0b841ad938a998304fc8b7400f801e41da095c00f025532fe00790e29977003ca964cb9801e3aaa658c00f255932b600794e09957003c77d4ca9801e41a2653c00f225d31fe007942698f3003c9fe4be1801e484a5efc00f294d2f6e00794a884e3003c1384817801e205a3b9c00f0ee52ede0078d30907f003c41f4bb5801e34524a3c00f128d0f8e00783e28fdf003c3f74afd801e4cea566c00f1bc12a8600793be82ff003c0bf4a9d801e4f2254dc00f21a128b6007932a85e3003c1784903801e452a33fc00f0cfd008e0078022909b1ab402b8689005621348f8890301060e9c91a92a892071a24481484d8d5a1a244264a278c6a1d9c3db49f1876a43e24f5c12f2519278e01580550105068e0a981f3007a068a4efc89513b70e94a1949d78752507a4e7d49f11192716355921e8d1b1a3401c82d5248526c62958462935f10dc20c822b10263c8c959438f87560e3a113c165044d266600782ed05d202bc8694991880e0fe41af4969801e0344a874927801e0364493493f927e25a45ed85bb17b125a62de85b917c124fe54e8aa10b6e2a7a47bcacb11ed2416005919e8e471c8ca3f48f798f231fc2dc8acc8f1350d45b145bf82be414a24eccc320da446a23fc25b0d2a00e499e447b862a4a72007c00f135d0cee2959114801f0cec00743998c4a1e7c29f863f11ca249446487b10f5e16641f3849c801f23dc007918b0f1227aa007c93f001e24142da88f70731003e4b4800f133224142da847b08fe16ec4e289f113c610541d5861f0872117444589250b7e56444c8874f22c9241647b89d7136224124dcc5cb0b5126c621c899c935323944d3c9251985269680d88e6934710544d145bfa0de249482885bf2b21268e1d5845c933b1c1498c499ba736463c17d9318933323dc4eb49978c621eda150c4190541264e2868ffe92db111c4b648f78fb223da4c4c0df05cd260e29c871c92f7066c21045718c3e15c24bcc41f27d925b61d7926692c3111465a495d87a20afa4adc7d90f3111a63ec84688f73112c3dc495981f24e8a4a9c7d91f792506221870502064bb249fd18b13d524e631594b52235246e050948c92331f0ca974789801e1e22482c00f13e11c86211872091ff1d3ca5546578cae35d22aec5bd0ab923de32a89ae919b1094854459185aa164244dc7c122311e264f887c313ad165e21a845e899705949ef440d883e0b5c11543ad800610341fe82e8871f553c83893ca82231064ac54021833603fc7ac401d8832562200bc44b0f9e4d42007c00f067626ba007c3ad001e005c00e889b02220e3c010893f08fb040c1898f648043226c00e8017022211f401081c908f60f140ce81a51272257408087691ed6165c7ba43c582123d621c7c38f0b6a0eb444d861d001e11f44a989890a56040421b882704950e3e23e83ad11363ae41c789910a5e23321d6c4cb0f96008400b8789075a0f144bc440f8a1220621e2c4cb12d20eb4265847d078a4f8c207481da7da059440e440f93be059420743c58ba60f121d6c4cb0759237e32088dd915a23aa1d6c47d07591e2631c94c92afd11f63e58788875b11f43e58021002e0eb42fe81cd11ba55fc4c848dd8c4223321d6c639075a003a466c9db12d2149c00789e308f316ec413954e875b11f44c889db0c3211ec23c8527119a19042da83ac919b239483789692a9e278a463d11108b922cea8488e69153149c322489f8a72028c0a6489988a24e1a007c9d70fa6112c9c3800f1042431c44f83bb078e0f441e2878713ea226244fd44713ad22664bd896d1336256c4d2843d2ade26623aec8272235003e4ac875d113222a400b801d02221f4c225945f23a2109c007889f132d22a63ae899c913f25b405f810306223d023aec9592896008400b801d0676258444d8983022204043ae81c91eb206744e7489b8f96008400b801d0c721144a64946a91330074359488193ea460433e487b820651ba43cc1672b09218e32090b91ae9209e418864090430f4ca234809884e4742402c44f0776) (ReplayFast.packedGroup 6 0x3fcc35580531eea01747e186a1009a154403f82b308de0a4480883330d0a0324362407f8aa2402480186ab1fc6115c3668fab11f201fc0a8c0a50562029c8be8fca80ff43ec1484065895a00a67c88f2f0052019403f8ff309523cbc7e5805702a2402203fcf2f00ca3f2c02b90091f2200a403f81519ffe04bc945407f80fe3e440149009096a38cc801407fa01201947e582f9201e1a0c387900c80cb40247c8802900fe40343418151201e1a9c0328ff301960164364812f12023ffc1cf84b523da400a032d00902a2403c353807f201a1a0c02e8fc31f2212a43648fff12020e7c032415180fe4034804805d1f86014c7ba8f9125560abc7f181e106f61aac4a6859480ff01747e180531eea40247c8807f201e4aac1578fe303c21c3c0a8407fa012489402e8fc31f2201947ff84a9096a3fcc801805923d90196097850d00fe00047f98fab03c249e47f1405d80a63dd48048f91006a00ac3448fcb00ca3cbc02e900d0d320aac47d90eb252623647a882cb008e13ec6608cd51ffe247480742aba0120aac0158fcb201209ac34a86c100e2099495591d70daa0afc1c590cd0e161c346d3405d9e5e00ac7e59009006a09ac02e884521d60e7c47d921f13c61a9c7d5900f2556334c8eb4065a012019487588fb095a0aae4e28ff280cb4a4c46c805d1ea20b2c80684fb2349014e15580651f8640247c8803500a6181c95e868d0ffa0e7c7a8900d21d6240434c84fb11b20b2c66a8695a4fe403a346c0651f863e4401a805d108a0e7c30340659f22019401482aa80cb0194155cf2f095a3fcc28784b71ffd01968048f9100de07840ea8fe31f56019417b8fca80cb0e34157927900ea0aac7f986bb00c901be037837b9fe612a40a8c9eb1ffd01be09180cb0a32143c03740838cb604ec484891280cb146480740319fb600ae0158f2f00623fcc03284ad1fd5019604180651ffd020e17b8f7500563cbc6929009248e3d42032c02b1e5e00c42588ff2805740240328feb0d2a00ac356868d05f20a6c037d00d201e1c3c7ff4065805600c47f990090d1212a414d8ffe80630194804868901063cbc015829b006201bc7ff4083a0121ad47368fff19e64024037cf510d121ad40328e171c3639bc797802b1ce20bdc7ba813f015e044c0378fab02a20dec0414e718d1246fa737d25d05ee3dd2736c6b50a1e3dd48048cf324ba3d4248ec6a704ca04bc28692770d923fcc02a89011f560e7c67080011f22078c8fa85a120050846355891d240a23e47c89135042240b47d54e6b83c607747c88ce11f5539a63b1832f073513b605884ed2215399e299917a99b7094c12885ed19b50d561aa92509ccb15bc73f41cd8016001c0e64be98f862b3a552cbbb160a2fa45f28aa51b9f373c6ba4e6185d6397692085009cb310648894e558e1246526dac6351b6939463a493ce8f2b1f2c2eb927107821da4383870918fe1e52726c41911162234837881320a207641144de98a5637a26c9c6111b25331e2db8cc699cb000c6724ccb8c72332a1c7c415071d19c621186709c931f3c4024e4580ae47826dac1b7290133663108db4842300f410847758c6e1dd2371c3b50dc50bce0fa82f28f9b1f3466c49b7861e26da375c43b0dd538fe9c08fb68beb0f6c2fa4e21843e4afa442c625110938560be9248997710ac65d4e13882a4f12708c443241500c601892c4868b000c1a24ddd879a4c121f5c3c107d5374e1dd90a2902f1f2c40b4da78c6a1dc43dd4d7d91ca41bc6bd4d5d882e4ba26aac44b0f9e4e1a68ad1bb1a2a48a24e3d1a9270926d61888dd2932b0db46a487a6918f231c3214981a17623924afc7dd1f790ad607193d084d335f44ca826704c609a4a9482eb20ca10b44e980b912ea0c4c21a89552ab20e8c4d582b51aa909a64ca89d304d20fd4218826704c60b9c05c894b04ce098c4c489751aba5562134c94b04ce098c4c489750832099421a8269135610a44e0947312ca028415c494b86262552134c6dd00a242841328ddd1c420be438682688043252c4af8015003e113c6d389c7038e043c0108980931310b44c44995932a35f44d989b49c1f362417d93689c1706947d64343886e525c7114121874a0c6c1a1401d883210dc310801d08be04848764e098182374a703c419221137e629593f09be30c4c6e94de98622040c4864de1887237826f2c41d114937863e195429ba7427c6cd4581878216026e8c5b7069d373e40988e71a2137363e589f49b93462c4f3426984ce09a47088e130821371e3c3877f06c935de91d81ea9abb0e8c6ae4d598fae19324d9cd77136526f61328263255d0b5e6ac82d71e9d26ce4d983cb28e126ce6be89b31aaa26f44e09471077e272c21a831b2866222c18782c31bbe523a16bc2d71e8e0b547a44dc58c4244726e1c30f08b1369e10e8da69b8310649f993ee9b7b0c3c69d49b3882a105c4d94db98c3e1eca6d9c78713e936b63e189ec9b5316f43214da78f4611448504da59126368645889b085eb249443e82f50f65367e1e894709b371884aa64d979252330a6c9c52f1cd535f63ec8d7c9b1f058c4b24d8b8a6a053a6c2c53f0ac535f632a89aa9af326ac6bbc3d528e133be1ea8cee9ae30f5415ac0a1056935b63ad931a9ad71d6c6a64d69802a006c0894cf58c4e067467a497f900e25fa6b3c41d28e5)))) (q (q (ReplayFast.packedGroup 6 0xe7c3038f7500e2402447d90bd2262097447c913504ca1a1c70b8e1b201a14e4387900f0d4e00dc7f984af2006471c3d090111f221a5c00081291ea2453c6708372800300c447d90bd004e3fac80486870f423e440148f2f005a24041cf86071eea43ac0158fcb04ca00049398e6b1fc63d4405992591f8500de016805912e2020428b85130a7e04a493740338102015486685a11f5500c636690088057009c7f590090d0e4aa40148f2f004e3fac01690090d0e0a6c7ff80311fe612bc801802b1f86098c02b8901073e0bdc9418e451eea39ac7a8403180523cbc02b90090d5a009c7f5802d1c2e386c24d8387098200c447c8901093e080489a839f1f563f8c17b8971010207f402f8f74806300c48044029a012009c7f580291f964a9c01b8fff201200a47e586ad1fb6009c7f580531cde00cc7a840379fb600a40258fca80533f6c80480271fd601ac01486a50d563fcc2588fff006e403426f85911f860ac41544037a01200a43558ff309623ffc25990030d4e403c0138feb0daa1b3447d90bd21d6422c7a880371f8600e46af84e30b62135c16590110d2e1bea01bc2b11b5d00a601b80271fd6402434386c924be135c0298fff09be21248068f51005212cc7f9850f1eea48848d282e51f8500a60138feb201200dc34386c900a63ffc4248f5124be136447d90bd091243ac26b806b1fb6386c80184bd09d6154c3d086c120223e440148fc309c609d40d1922105a20b347d58f7511de049c02e80a3014e07fc5098fe3066a090202ec4e3059600ec45080f1014a267a029c0271fd6402434388fb217a12242a888f9226a12ec25890031fe613ac3d0902d20223e447d581f30346054c8738fc2806f40240138feb006600e47a88fc3056236bc806803709be3ffc25d84b10286400c1088ff2806f009c7f590090d0e00cc7a880391f860ac46d7900d0d9223ec85e80371f224a6480884850aae0da480186d1096612ec8078ff31ffe4aac031404ba0121ab40138feb109239bc7a84031804e4a9c7f54029804e3fac24387a109be13847c8900d09923d42013d00900a63f0c0138f2f096e3ffc25c900300963fcc355802900ba23e489a902d0a1e3eac7ba80311f9609946708fdb19e63d4202ec0531f861a2402591871fe5014e0138f2f0052014c8088575013232f41ae929920be029c0c7405380963fcc35580271e5e12e480180531f5640b44538901240d014e0138f2f096e3ffc0258ff300d2014c7e582b105521aec1304053804e3cbc014815303e6014c808868500d2012c3f48ff280a715d4873404b804e12b47974027a01200a40138fcb00ca3fcc355804b0132404402e84b52006014c7e1824323be079c0ee88f91fc63eac89a8075071a25cc8e540538052012c02e84b52006009c7e580651fe61aac350805301664a4403a8fe30aa2115c7d5405d8096009c7e5806500fa00a47ff84c300ba15bc9488fc28097009c7e580651fe6012c7ff805d1f86014c038806280bb009c7e580651fe6333c7ed404b805212d427a84f320063d44806804b1f8602ec0e981dd00de3eaa025c4f109ea12d4246848b004e3f2c03e80290096014c059801300ea0834487818c804f00a4356802700ba1ff43fd90eb226a01842458079096a12a427a84f320063fcc7a8900d205a09cc7d582f31f8501e6030848b004e01f4014804b00f23f0c1a98d451fb6417c98f82f7032653ac9048f7480f301741cf8901256d018602e839f120200a404c8e4120210176030805c80df054c025848b09ea13c4487912880c3009c01486a106a63f6c7228f5100c2122c27a8db11ffe074c964406184c600a4013835309ee40347ed82f71eea33847d58d9911f244d435692910ade400c735902d06f5009e7ed8fe300fa00a40308f51004e3f2c15e86ad109a39147e1839f25320212013c02700ca3fcc02c92bd1f86014c03880751eea3eac0ed806e80c300a4030807f00cb01e4032406180fa3f8c7e582bd109a3f0c131929920221a1403082f71f5633847ba407f9fe63f8c03f805300e201d47ba8fab0246076c0648151200501fe7f98fe304ca01fc807807d057e4aac7ba81230a1e03247ff84b52005014e7ed80651fe60164355826500521a840598fe300a63d44013812901960204806839f1202481c80880990dee32f2029cff30d5601f40298fab03b6054480184c309ea115c2a8929082a31aac01484b51cca3ffc806894d2591014e014804b02a633840118f7502460324801856f03ee014c94840c99fe61aac03e80290b6a079c261800109ea0e7c04c80859202481c808407f8d5600a4042900303ce440447c8901226a0e7c8168519022e3eac03f8f7481670abc2b64085896a264a032c0651fb501fe6708f5080cb12a47ff84ab20061b044f581e703ba3f8c7d5838d21b101760188fc280a7363489440299fb640240298f7500ba3f0c01480651fe601fc2c184b71ffe02cc0428fcb25560982059c2b11f9602168d8867a80ff00a425c80651fe600a402e8fc30d4201340298f752012400c03f9291010a0acc1588fe31f9623b43668fab02a223e2042d0091fe6400c3558f9101663eac042902d03b2229c4809207202211bc1048a9e81670a4414780671c32387406481f908521e5c1a586f72256044c12780b28193400c0518e67127d01fe804802900ca) (q (ReplayFast.packedGroup 6 0x27740ce81970cce263c8de86488ccf186c2b786668c931f0c4f7456f882a0eac095c47708ea231c1f383e9204d006e213819d032e006c23086130d42261a00dc197033a1aac30d847108ea006c343934d0256261c4c28613216a02e4324868a8257065c0ce801b084e067c90a856f02564bd44e4401b884e061402189870476112400d4687832e0674355819f0c361a1c90a898e8d17190c46e84e88d0f11cc23a80f90ade04ac4a8852b0d0e191a2b7c197002601cc038856f03221a2c4e4456f88e211cc2b746ab8f821b122b7cfe50ade3fba25ac39f096a25dc35587c10d5a1b167de898e8d831f047de46ad8d5607541cf8977096a1ab235ac5f507051ab63e0847308ee186c2cd88d310ee27543e189dd131e27bc6a786390bfa27d44e1945d13991aae1cf847308ee186c2cd87f111d2190a333cd4f138512d623984770c36166c469883b042a09241f484b48b6301bc1a8456d8bf20ac2259c10d0ad912b6213844903ed0e7e8c589e883ab0e7c35586250f3e199c23884770cc6197423985b1096a23042b0855f02ce075439b891111f612cc36286ad095612b479e46ad9e7612e482344b388e2198c32e86c5208a11c4239904309663ce2355c47108e61a967008df3095637aa350c4490036485a34ac0b911be13a2346c7c308b919268c5852713150e7e1cf86488d131904343c8b50a3919fe91385228cf7129c7fa4649a31611dc23989e913de263c30d86490c862394464859b0ca3065c8de4649a31627a4238847708e61f044fa874f29e2232c461856102be059c4e180f127ae26b21cfc47708ea0854313819d073e234c3f8883b04920fa4441460792ee4d4c4e645b188ee11d43cf862510fd146623b84730a311656324860f242e4b2c10d87a3221e13b42b341418fae0502279c44109e51646267804a8ae7183c9b944b588ee11cc25a456d821601bc3734557834a388c0ca859a8aab163468e449f893e263a264c79f08ee11d4264449f8202127a2a9c30f086a13f228cc2f1252d145e8de8e3f1cee442a287c96713c2143c4c74513a4a61582287c627073e0654aa744fd88320eac8fb8d7489e7042424f44f1833e384a275c60f085a4174108846089c71b7438a44e1864e406226fc15f09b302e4a1c44c9998618a443244b585e2232c2cd44af8c66183c328449f88e611d431590df04951226826804a890f085423b84750bd620ec124448586264ec2237c0a3040d115e051820a8813134403f439f88ee11cc0ce859a871b18dc986438b84f60afa1c3c103086a14ac30e911513620f749a788e486f734dc514828f17a10dce04d8a7286d310e43cf82c3082e25fa1a9d06f124a383a1a5c571068742e46f2433584ee2452180d3dd0e9202b44a742f188ea11dc40c42e5a7e60892168c48b0baa18440bd8e37234e152406a809d09890b3629784c4856307847d780b6855f04c412a42ab815e484214dc1af276e0814085810d00fd0a3e221852b19f509d6189911484e7105c6f042658ae60992138c0230316064406994d284d310b411d42678f9e1ee20a0c5dd028109967298cf70395098e48b8274805b0cf47158274801b00340164261801a369a12ec00d0f2909060068d14842300346704201801a350a04ec00d013907fe0068cc483fb00343b841f7801a344a0f9c00d13310786006892683b300344b44025801a0092007c00d001d04ae006812a8347003465f4193801a32ea0c0c00d195905fe0068ca882a300346534143801a31fa098c00d18f104be0068be0825300345ef4127801a2f6a087c00d04e103c60068816819700343b940c9801a2eda05dc00d107d02ce0068bb4815b003457e4085801a2b32040c00d154101fe006817e80f3003454e406f801a2a6a032c00d1459018e00682f08097003433f4023801a008a019c1810baa00866c985ff282d007e11a823707ea006e2f68254802b1c1439d400d84ce0034131801b1312372401089ab1b3e35c400f80152379007e31d80331366274a00dc04b135600340108dc9003e367c11f863b003609941338263136651c421682e707460ae4a9480b91f8e3f741ec807d0e1a22447ec8811060204c44aa404b809626aa030c44320f5012e6cf89d2803f367c4e98d9f047e18ec00d801e804335e44d5800d00c226f46cf8021128a043c7b2804b021224f2025c0ff131900866cf87a3085a012c4c680211296043c0848f6480c326ac6cf947123160f541e583bf0066274c4f689cb131a27044b2805f882a275a006c00d12e9007e13482cb136500364d58d79001a007ca3883cb031627046c782631356099415c8f871f063e147c786890d5a1b1c47d90eb25260bdc7a18f57027a35a200dc98d003600ca02ec42b119d01660fb892080af4474838904a80ab10541a14053a096066c891404b843610b485040338066279a00ac015003e102200dc0150036155201cc82b102237e2019cdad13a500b663f802c806332544528b4e805b184c54d907280571f0c53a40298e3a1b5438f4027857a00fc15b40019fb600ac7e580291e5e009c7f5802d006224041cf86071eea01c40008fff097e131409786c1006500060158fcb00523cbc0138feb005a00c4480839f0c0e3dd403888fb217a00040568f51015e04fc089403789fa0952000c52500563f2c0148f2f004e3fac01680311202) (ReplayFast.packedGroup 6 0x14640cf88d307de21dc1c147fb8ff627ba450c76b0ec2012a426c3bb22e5121621a84848037462c00d89e88ffb112431b884d0a211aaea5780d50cce04bc3554795885a037c11e4523a0fe148a116c22d030a101410880c900e60e323bbc13104a1168631b808104b1136e3a48776893f1e640949118890f122c16643e78e9e513a00dc9770036121c2d083e713ba16f42db896713c21e5424f8439088a136a24fc7fd0f86275469f849e8ffb149423a89408f2b187c3cf852b1bf60bc445b87050f290f9e2d0861f0f3e121c00d847708ea27744ab85bd0b6e259c4f0801f0146263c10a82f110fe20cc45b88ab07ce27640708531028e03e46c443e788e2235c29383e7017203e429c81468b43121c2d0801a8e4b1c94025466781aa039c01145a193de13a64ee85b70ff9121e00d866713de121c4ec88a105a2259a243c8a112ce352c4ea87fb04ba27844e684870c7a13a431c91bd08a206b40d3938503c246a2274c47108ea263c7118833110e13a405c9384890f352c4ea88a704ba273421987fb13c21f2c23885a1131e069470f8486914f186c31089e10dfe263a450c5bb0ff91a963fd883e8ccf006c3098667131e1a9485a89d510931f0c24e46a58172263c22282150c3e1e7c238847708ea127c4ab80e111422762333c66713c216ec4b393850172352c4ea87c30c3e11c416889d91152237446b46678b6a02c2303c23907ea4eca2d0c7cb01e212447f6424188a209022b7c04722c115b63e587908ad314e40a744ab84724e141fb83f501b2033425542d18a5e0b42289c6e701c21854a57816b0ad900ee0578207261e00ec011449382f2492c9b281e1036a0224103401f803e4ed40bb816b0b350ff63829414816318dc6a785450c26086c289907308c215e411b874507ea0ff4249856904aa02c404045138c6e15140b98185080a3654040802309460e32202c6370a8a184c10d825304ae3374040840523d10dc6216930a803f06c49d993b5003e0ffc1fa810d08c253d40f0401b803627844bb856f10920e7c30f879f0a26263c424844506e2259c1cf861f0f3e211424387c10336181a289c47108e618dc2d084ad02be277435285128adf0dc4424839f0c3e1e7c4ea89670f86199c2b7812b131e270c1d183a909c22732444c47108ee15821b8c8890f820dc498089d4914321fc45588d69113006c424839f06e21e7c4f0884509b7263c69f89d486e321241cf87c30c3e1e7c4bb801b13c2136c333812b131e0e8c1b844db8f86187c0af817b13ba11c423b84db0c85220e3ec90c68b4318dc23884730a221124ac780af04aa068c0238fe90b423f92426c21104a9212600d89ef0ffb1ff441f484588ee11d410a8621204d20fe4f088179aaa27523fec9e10ff71d9c8c589e908e611d43e58a2713ea10d437e898f0c3a0424291907f04951fa63b38dcc8f430c4c1c3479588e611d430e851a8ee706c42e7817919fd1dc62a681bb02e2480a34ac709144d0f9e239847505ff187428e401b92ee006c1f382ff231611c423b895713b227a4296861b0d2a057c0bd89dd2aea158234ad18b13d2186c296847108ea1a5432088e7110e13a406189bf085a08d234ad18b13d2186c296847108ea1a5217fc01b05fe05ec11c938507ee0fd406c80cd0956462c4f4898f0c36155c4e683c10e6e1ab41024737835206cc0f046ad814226b2255d26b0b3604bc12842ff80360f9c255918b08e211dc23982ff02be05dc0b5898f13d227742cd86c90ac248a44e688c113de23243ad94f08d43166c66d42ff93ba462c4f484710d42263c4ec89d505fe02e406c80cd025e46f44f786490d590bfe2398475046e08d400f85ed07ea065c12b80f90a4e0bfa356c8d71112330a350d58f01b203344c7812f0d4112ae1f3839f0c4e12ac47289d90d13149c32044ab8c4e085423b847510fe11c423984aa87cf006c8c586150d1233f49a680e104761b9ca5783f707ea27a435683e68adb08ec1fa859b04a233740d6856d025d166e086859a8d934edc343859b8216008a1f3c61b02be11c423b8473131e27744ea82410ac227bc32488c10f3e0f9c464874f0eb6166c4e6819707820e6a356c61b02be11c4239821513ba144c255cdef1bee12ac702468980361ab411f86891a960e7c4ab89d5086e127e295849e8d5b1a246a5839f131e255c4ea94af270a035409791bd13de1924147468b82f608e4a5786ac8d130e7c30d868b131e27744ab923120be270c4df841b0d12273436489d5062a10cc1d29113287e1f0432486eb9116114442b886d0dd51b26a57861508e211dc2398475242e42d40af80d50ac204bc29588c1242a42fc07c851c8d1311cc23a93b701f214ac344468b873e186c4ee89570aae1a2c4e6455788ee11cc2ab468b842a186c345874f0a321e7c3b489ee8d17085430d86c907d21a2c37dd2e111c91b2630d847108ee11d443f88c10abe1cc41e08f048d8b0c5421b92e725391ab69c283f701aa49ac097802307ea175c355d30f04a11a2e29586408a2711c423b84750a25006e00d896685631a1c226861304a2095c0dc85f903c20ac42d84687821a4eb2333c47708ea085481344b5884e4bd21f3c61b08ee11cca7885190fe20f9c9bd41d587360fdc97a401b803625da095c47708ea190c09588e507c20f7c43f401b873e12d40ea801b13aa))) (q (ReplayFast.packedGroup 6 0x1f040968537095d13b602984eb8f82183c236448599420f9441b87f32939014e53884ed19020c4c2768c81090a2b7c538812d172e014c24e8ca080a703fc275843700a5121653884ed19020c4c24244eb8f9a3192242ca71025a323c2768c81090a22ec6504485890a2d1c21a9229237a13ac61080c3253a520c44844ed991e17442768ca1093a2e5a276cb97025a29c422587d509da2d1c407812d0faa2e5c56f8a7101fe0c446108be3084a0edc08a8c6503963d82407c0c127ea03fc406880f206a204c1ee88a48ba32b7c096895f0ba22d1a48ec4390866319a48bc7a521fd244e6618c9888ff032c4fa401b803611fa002c01b000919a600d86688fdb006c3f647eb80361faa484c2c5026124066618c228fb7109497a45d18c661f6c33885d1031e3e4c0b18165188523e637b871e91df12f435e8e728abf12042af412d825a327a476c48b0ba60b3246fc5d31c1921de37b90ee8d4710ec6a640eb81d64f42096c12d14e221dc64088c119421a8c4608ca1070f0c4c1c388dd8dfa3332351cc8115be1f0407b89f50dfa1c2438382f10ebe1da405d8c650626187429581030752235c61080ad11b219042da951d286e050c248954509821a8c15983d691b310d447288f110ae22542cfc59f0611235e18984350586376c68648d3862a09ca460c7c3051d21de43b8c9e9177527445d8cc2916b1f6418b4877825a22d4538865d107610942248876916b3284538812d051e29c422487c128be20ec2138877a2b62f8a424c3a91d1d211618a86918a5609ca096c69119022e5c538811f81fe0c4c90e401d935e007408f812d2a0520fe5cb8c8110923282348c691193d205e18880148d2329c434884e5102e2a445568441062233646f48d2b15aa416454048178d22202408a84e514e2205c2728a7123a2108c6ad8b0f17ea366c8e48d7490772d1c6f48c20902f2bd46f48b648d232b7c6508b97093a29c440b84270f8211b42c983a303961a4240bcadf172e2d1c65083e51066204c6ba933718911fee37b91188d232f8c5cb842725ea31940cd8a7101fe0f4408a8f5c8c1f0f445f1459587ee4552276d2e32596183c10d87a30c62443c34887d523a633a4276859526c2182235bc7050a4e4bca27ac3350f31010e2148747050a1bd417592eb2a8a1c7c02184f522b91ab603c871e8d4b187c347c527098e446c084870525ed19fea52911c8cf70f3493e41418c1e0502306c60d0a6632ba331c439082e330c18790628cbb1f4c7de46498a4e17ae38289188aaf04247bb44e9886e0c3ca90911a8993042424bc1151eed11de3ec895b0e3e415c38e86b7015911d60b9941688e70784a65439f8c22076424b91a685e31af4324401b8992006c4f74289851249d200dc01b237a1f2c17889f486cb09dc9a1401b8036263a178c2f108e619ea095c7d928c1006e178801b073e188432e8475108a190c1f488e511ce0d3c8378813032e04ac4ea836512ce06746ba911d13c2270c4e6877912d90d961cf82f108ea21141b285d71c0904ae00d839f05e211d442283e10c42190c4738813045208ac1f4834f12de04ac88981d7023e259c4ab86ad00360e7c1788475108a0d941f086210c86239c409822902be0fa41a781970256075c4b383a328b10d9600d839f05e211d442283e10c42190c4738813045602e41f4896f01f227749f6896709d2444c08f895706ca26fc6b189d9135a14d4238c0a102910d9600d839f05e211d442283e10c42190c47388130452057c4ee88771386230c23b84710abe1cc4274812b07460d9413b89ac89d3006c1cf82f108ea2114310864311ce204c1f089dd118611dc238855f0e6221dc4e1822902be19744ea868f139a155c41f447588ea1974274839e88eb11d44f086a50cb911d623a83e10b6a0e7c31082f1003617ac419906f1026239411582290c8a02e40af85252872198a2f5c475073e16ec4b3858307d2197431084730492388c0cb858d139a0f043b4839d23e63b8223ac65d073e188400d821308ee11d42f5883b0cfe16ec711896704ba273233fc01b042611d423b839f0c4217ac41d865d13c219fc82886c7832e359233fc83f0cb9198e45489d88cbb13244f745198e925032264c2f10036084c26443ef82be1aba178c2f107de27ba279c7490d1d0fbe1f787c1261213cc417801b12ce35d497289c289e7006c1cf821308ee11d43cf861f0bd50fbe1f789d485e30e7c30e82f107de205a178c3ef0a320bc44f0898f09e60e7a178c7a90f82006c109847308ea22644fa80f70eca1bf4324865d05e222dc33f465d8cc6197423987c7126a23f43638ed08c93433425380730cf914663e085188a47050c3c94519939a11cc23a85fd0cc2465430c86fd131e446c084852287df1f041cf83ef086e10cc324898f0cc227321f7c39f0f861fec3e0839f0f860fbc28c864913ba27844b385b710ee186c4e183cd2ab627342ab898f115703c4453c747279d222605d87ba90ef006ca1a8169105223144444519873e1f0c4f787c1073e1f0c1f789e112ce175c12e89cd0a1e270c43b851907aa26b243bc39f0c361f044fa898f09e7155c31e84f28a331d3ca1b8d4701e2263a287c3cd1ca10fbe1cf81d30ff627bc1f789e1075216ec4e686610a1d0fbe0e9801b073e084c23b847313c216ec30d850f13ea19843a789cd29e2) (q (ReplayFast.packedGroup 6 0xb9e3ba8637085a09642d7939d131a100425185dd047a02dc0a8424fa77215c41278a750b9610b44c7874f0eea265c4b3864d0469093e2b8824f0e9e1dbc4c78a74849f1dc431b85cb085a4d74452899712ce093c1738234932f16bc4c6807313271774134498f994a33ac21f8a50931b17bc926498b8a4e540a4c3c6fd2631261614290ab23111be619383a08de31be4378804a92d325a4011497f8872340a1c6c5c7071925de268806e8efb490426043638efa1e141b142e7885a086c00182e686af1e441ab87988007000c865497588024622177c283085a4f7425087910e8e012c16386ef05dd1e2e17384070f1626421a4c1c10102240c05b42218ee207044b381c3085a086c0c18151120602dc302834708220d2411082ef024e1e5a4b3c0d312cd25ce4af8ac5074a2aea143c28705d525c63a6879092bf0ea41d58c3086630cc4944464d8c9a522c4af496d8a8a050c45084952af525a6481910492cf039404049658be202da4afd1ff03210e5e19683968e5f152c39749578032153496b495588721a3420a8bb892a310544ed483b836a20ea2eec0d30bb91a4621685ef0a9a09a423080e5032115c6348958719121a44ac385709297240c3de80228ae315c434846fb8c421bec3224571888a417c72f906f11ca15c463946918d22252c1478b9e929b16f4802494b924e0a3c9dc8ae518d626c41d48945862654ca4a0c61d0752231a49fd04b185d24f61d585bd118d24e61898de0924f0a3c644492180ce094a3eac5cb0faa4012452c4012702240a3eac63b0b963fdc389906504ee0dea2e6c5cd25dd00ee9d98431276a06c431b859f0ee2424c0bc93650bde034c01d80230b6a01cc83e8ca48d23417c3ea869117122e342968313173e378420a8b748d2319ec35586910e9e2fac2b58da1125d20fe01185cf25de1e143ee483b8356008a407c5bd0ab112de25b85768fef149c5354209835605ac10447d5a6ba1f523eec5cd0fb91fae48184108fbb008c04e937e8fab05e4925936501a6008c0da87d18b9e33fa3e6c4430d6d1f263d4802a845b10b430985c704d208b423047bd81a602dc2f882688327034c0c9472991762b1a015c02b14c11afe21693128d6b298c35b8a5a8d57173c2cf93b503624f543ba919d00e617bc01180af04d11a4637f8c8920be22ec639467b8b9e06c41ea80a7041919a631087f71b3519360098007032118ce05d870904cd055600c8155250918c637e873a8c1f085c18e83688b83040c2e0460d818634aa076d0ef1b26008407684088bbb0394011426f84da09bc2574549820610742e044758a9211d22edc16703d5014e394815b0a9d00e60299309007229c41898c808ba323c4271c41513bd0c2635f877a80b302b438b4037834e05ac01b403980a60c244918039190201645cb84e3194200546104507a8761e6a271cc8100b20c2402984e3168e183464785db268d0166184805314e2141c18480530072308453887d12452475407c8c8f0a52243402c8b4689c7014c68d830980a64c2464f8039184229c464083090d223282184c03914e220ec01c8c21058610d453880530ba22e5c3628cd901fe366c3e08c8f106620dc837861510a2217444583091a1a1bf49388c65074a31240bc842b047a02e46f893830a4a138a01cd18b0071141e65086330bba1f5c6ac8507191e2d1c9ad858f8b1e209202cc05919d118365cb8c81083210d49cf8a708533107411540398072327c0298a71053232842d3828e860f14b4704429989ca00e664f8a711902014c21a8039172e20fc6cd883320de204c4458299191e1bdc1838b47083254ac22c80b90c1a3124a1a83a5192e0974632460da6d62f8a183ca7100a6327c6408039172e20fc14c905f191d0a666cd906f11ca222c41988130c4210d4296935b0c8a37c43208b470f8202e42da82991892105422c83a519a2319214cc42d0b6a05e41e6867b047a4f3c2f887410f321d9405d80ad0e0e1b6a01ccc9f14e200e44608ca08073014c01c8c8f20be2d1c20c8c9f086a29c40e98ccd0f96198437e89f518ca187429581030e9e183462483a51c26236422c86411116223442b90bf10260c1c2909435053248e2306c7cb008603c201ccc9f14e218345a380c100724d6a306cc9f14e2230465085d180a6114431c931d237a1f2c33087bb1892065c632874f1c2501663188451237a46a402c459f885a5332276c5d7047205ec9c283f724d61aaa234c3d308d112be3f58668892f17a495c4485a3924e5a029ca71025a014c242853306260c446408c210fba23e2242c12d14e2121421a84af172e125c2768ca107ca20dc837885d11163d2c9bb874f07ba11642ec83a30f3113b609691d500a512be029812d0c66125c2ec864c892f1f5c096448580a632042428b97092e1f042578ca1002a1fec61044af9902125c5388485172e03fc02984d7025a18ec3d4910f0dfa1f2408a89330e76241c610813b0dee3dea24bc12d090a29c45cb80ff0fba125a242c12d0c1a014e53884ed19020c4c2578b9715be29c42768c8100a6323c096848501fe10dc3e0860f089e31941d4819b0ba209143a7883720de265c42e888b0dfa167a307c63101fe1f043de86fd1271174621b83a90336091441b883520de2174438888b0d6912be53884ed1902323c2578b4726b60304a4244af80a6) (ReplayFast.packedGroup 6 0x71e01d878b003a1f2c214897d0b5e011c8d080692252071c35e83cb26611e2e00e80fb0f16263c3b58767200a2154127498f8f161d9c9dc80fb003a1e1419a8744924318dc35e81c112411e2e07d801d0f1640143c88749049d1e2e31b801d01f61e2c2a285a909421fa442ac3010e891e2e3ba93b90c6e0074214803b0fd225f42d781c1008e1af41e58277013e063442a878a808f130c260871325220bac023915c92fb007407d90c924c21d16515864914691af621480a92642530c01e878a81d310a414180e902fa1e2a210c0a708410c8616383208227035c08944218d7a130a03bc5450b5201dc8d642618c6e10a4914845104c2522c7019159270210822b6c5c70ece15b2386c4a106e917166d2859685cb4f7420c84290ece1f2c9c38cf70d2a0ffc20084310e0e012c142874723124a1c1b380b90746057c17240fb81f626c447888950832165a244c97d231103ee01d9587133e2bda00ec01d14c2007407d870d1342171424488e711e2204c44a90531aea25440af89fb131e295a244c61d1152191429285c514d21bdca06848b0c221d1439f93a10911147630e84c70a4e14724d0c03b003a283a07dc70d0076007407d8999943e283c53689979a5e50d207dc03b003a1c3450787e914ea03ec4738813286a29b207dc4390c3a22a4322852514da50d45348825124a03ec3d949558212540a386ca4d003b00ec00e870d1342255459a89b111ca239c83788131bca55a46ba815f28322e045638d1726de31d46da8c5092ab26842e285450e1a007401d852b0c3a26644d888e511ce249485f88131bca55a46ba815f28322b1c8ce874f278e265c628934912a9268600e870d133226c44738813286a31ea4ccc03b003a2cd2386c01d1871165e1898596803b14ac2e5803b13321c344d0801d1362239c4788813112a4d6c82994351aea25440af89ab28322a344c78b7a93572a3c4c78b7c9343561c57b470d933200ec4cf85cb1362239c4788813112a4d6c829895102be1c342a29419278e3172386c9b111ce204c829815f11e222544a88d75286a239485f861d0b9626840d8899712e21c3410580a717b926869dc8abe933f00ec3f4828f169d266601d8999163e00745ba4999933226c4473881320a6057c9ad88e5217e249431b861d0b9600ec4cf81b1132e26842a291af282e1d3c2b58c40934326c4473881326b630fc4b884391b461bf489f4997a45203e44cb499f936223c444a8419277230bc8928ab8933300ec58f499783621d9c72993d50dfa126c29049938a8a171c9e3498f87823b524b6c5c72966171c3b5896c92e3313c64e9435169d25a630f950692cf18dc1298257037607041fa840120ea0bca33ac6750cd61dac4b8495598ea30ec6f28b3691ab2e2c63a87dd8a5a19a23bcc61f0c8a110c517470d87460f544aa46f981d251b473046bf940e50d452346b5843e4a92179c96901ae008a138c3c91b75048e21685dd120605dc11e403b8076048c0dec7cb0b9e1d9c21692ef037a1e640d581f505e5048e01d827102451a46084939a8cf3149c534464d809616b63a385cb0f2115be2e585ac86ab0bb417580491205048e091803b0f96226408a8f7706aa042479443558b964012091c03b085a048c3098d2d1aca09c40bd883b01a608f2138cd650b8e1d9c31a85450b5201dc3098dd71a5a10b41aa817304e10d562168460869b1884a8042f38bba08d2091c1230b9e00ec3b3842d25de06f40d585dd046a06ac37f81771076240c08a87bc837b173c3b38635131a16b42a689928247172c33c905f00761d9c2168123037a08d4179856f0ad90bce3b380010a563fdc7f38f8b03323fe20dec6350ece064c0a982f311aa06f486b84a300d2130a179c6350ece064c0a987a3085a086c25e8077038e113c1a641bd876a06f2091c6350ece064c000905f085a1f2c4d0911f200a33dc3dd87910f32402c7bb91a10e1e10048b08fdd05d23fb409182f306aa0acc0cc8f26832716b40c986908663193419891a28cf31fa401d434d898a00f44818191068e10441a687968c9b19d433c91a285771b5c05a84d4838b0aec94884c0837b113c3bc842d04364d747959267058a07140de80228ae309dc83244e1a5561be2130c4510dde1bd40fe82610e1a394a210c90305d90b9e2ee82ec84430ed4270403b8ae229d42b8803b00bf127450f403b80be417c2b893b3276a167c01d86ab0cf6100421880f90e9e1ad4a4586bf0ad6034c4988a250fba225420a94f680bf15c453a82211bae34b430985cb0ae2417c216864d22d6118413884a305ce16bc0cb81c5084227ec50f8a4d00be295a4a5d1111151108650c8a5b14a2149c21042e79bae1d3c3b782e68c9b08841a4c5cb01610bbe52d84430a4e33ea173c2ef087215ac498889505cd0bbe30f8a5b14a210fc51788a8844315c4110824f93f616f453642218ae20884aa8864311ca23c48378895049e03e453a82ef0b964d741a4876f032607140de894a8693263c3a78193032e508c50f41938b5e2634251819304d1093eaa8864311ca41bc1278a6327362882127cd89143d08862b88a75049e501c2b8861f131e190c3a788f1112a0884177ca6108720b9e4fd89a3149908862e582e7044210043de935d010108862e582e712ce1dd431b842d044208f42f785f10b520d24141878b05dd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x132e2e586750906123638e80290e15120e2928aa317ba16f4aae864111ca42fc2018b55293a2d6a201c621104e366a1f2d0570a810dee163802309a609821a6c6010e5a1042130c0230bba02da127c2c50f79035e2a5872d2512012a00ec8a10e564a22008c01d00221f041a6842927ba00ac18087a30c6a1a543b393870642093c37b905f07fe1004201818d050a1d1c776897501ae09821a6c01d00221f041a6802b0d2a2264190818d20be2664526434d803a0044180c7c1005618d444c876714d219e40238a1e85cb2364320422f912a1162116c41d1669064e3828548803b004400e80fb8dee226a00ec01d032631cc07d86a51711064e008801d18e614b40c9822d044203ec30f8b3501820b945f4855d18f6171c3e0822f07962f3a172c01d002208843e083cd0b9e08be27a8bce81f7007407d8c88845b064c00e80fb18e630e46448b3503c7163c6f241bd8636058ca4c419987aa52420c9c22d0022007407d852b032619ec644861f17d231ec63985bd0c95064e00e8bce81f700443e0889901f614bc29580e881f700443e08695144e1c1c0c69387080610041fa86351132045408187670c7614ac07d86171eda1c3c2e582ed05d21e44947869f0e4903ee34a8a27270e100c20083f50ece226407d85ad032503ee383818d0ece18d43d1804b0a96045408187bd00023db426a870f27ca18242e582ed1ee23da407d822f03323d5a0c9c695144e1c1c0c6938708020fd431a88990ece447c0de86f50b96064c1748791234209ec928401d80221f043fd801c817b02e4877401d803a00443e187c1192a14b405e8b9f0c42078c627842925b60404419883720de204c3f988e526b651bc3208b4f0dfa16d46eb82e5193a02e42de8ae5079a05e402f823d0f3222842f881270db5078e00887c3003a02f45cf8437192a10540f1939f169d078e00887c3003a02f45cf8621192a14b421692db106e41bc47286410b6a078c64e86131bea0b96080813283c714b431092db20de23943208101106e1fcc28e849b082a1f0c2de8ae519c631ac1d2803b886e00ea05ec011003a02f411087c10c76465c2e5813b879613d205ec0110f86007464a852d189e105405e8b4f0062030441588111a4502f600887c3003a313c20a861d192a14b4165813b0862113463582e5074a0c6c18981030e9e1164355888b111a22444498ae5217e219c40888b10a3a4fd47218641113a02f40f188a3067e048487594ac827700443e1801d189e325409d874f0ede0b92179c5bd02ce190419f886b11e10b96635831b074a10cc20a861d0a5a0c4c08184591c26222c4488893217e21b440888b10a3a0e049fa8e430c8202f449d413b8c3a08b400887c3003a313c3558ae5075618dc2968c9d0b7a059c32088e9103e35da00ec0110f820b2c3d18635223e1a5444c8767270e289c08a83ff07ea100420184310e0e007426b86f720be00040c6813b27ba035c1278975050a1d1c9438261aa8a0d9c1e6953109dd06360a1856c82771bf40c686210a564b6c08088371ee61fcc09d85211ee2241c3588482831b2e4c5ba8b7f15ee10541d28d60803b289c38386fd270e10c43b388990d2a447c31a801d27ba193200ec01d031a14b42638101108d00ee189803a831b14b45ba8b7f082a0e9430e84c702060c4c22c88af0a3d007662e8b8d187e4b6c189801c808f131c084884680773a0c6cd401d882a525a008c01114c200ec0c68519003900ee023865904c200ec023801d031a00443a485c70f221d3c295877905c9098600e803b04c10636008818d14c1093e34a83210095063602386590b96007402380110c760634179824f079a088427a837a849f253412742f3851e31f2177c1090699063644c8658808f18ec00e87cb008e0044138837a808f0bcc00e80470c7600443e5818d05de298a179c01d008e18ec00882f3031b1bdc3e5874903190bce008801d008e00ec3e585c70a5618ec172861f0c8a239449285c70f96110c3d8874f038e0dea172cc752a3e040c30e89b1026623aa127c28f15a1011e008804714c103ee08a81031edd011e31d8011003a03ec37b852f0a5603a43e58637008e0dea0c6c94f06f503ee295803b0f9600440c6864711ca239c8378813049e03ec1f288d4849f007400886370faa1004744418d851e558a089c10912dd03a608a80e881f72e0c5778a8b09962e02074c1031ed9035e2149094808f4dac2b88401235100462e580470dee004488c405f8e8e1e6a008c01d008e017c06b924b01d204541798011107d035e37b83cd249610a40d893b50fa252ec0be802301ae0d5202fc0fb031a044c02f8a748227007402386f722324ee437b93dd085214bc1278921059a130c24684a30942012c16382ed0226259a127c3cb24c21f9c421913e831b03ec00e803b0fd21f2c17281150aae27fa023c04701f600741e6818d04e21e643b38744831b011c00e82710f9603ec3a2409f850a3ab2023c0fb003a011c04f876b06021d242b68744813f1d242b681c70e89011e023900501f6093a023c0fb003a027c3b5876710aa027c3c2876f0ece1e2c00e80fb085200ec19a897d008e1af4a14800700d206347ef89fd093a27ca04fc0fb003a027c0e387cb0e89071e1e590fa813f00749ee803b01f61f2c0e38745076a10a413b92610fce0a7c04f80ad22b9) (ReplayFast.packedGroup 6 0x18d43b38a271712188488d804720de239432085bd0d2a1c1c0c68c6c8d871a54383818c8bd72a2c56385eb0d4a2b422f5c63515161f04231c767008d0bbe24e8c9480230bbc2f582ef0022006c4aa8b9e85df0044177801b272a260432242ef803600449ca864511ca24946618b8a802300444aa82ee80230bbc00d843515261f2c88f8a270d2a1c1c0c6846311e2225400886bd86922d9a008c01116b22dfc5c9861d075216f46e088c715ee105435ac7ef16e91ac6563911d18a10bbe17785ad8f96447a177c01b0c3a1914472906f05de1016202911d1711120e5778d7516d9101688d8b7885df2a2c22082ee81af358c6ba8bee8037006c20287c3086a16b464a8ae50c3a035c6148417061e120c5a786b1189e0eac22c8893116219042da85bd01623272358c7c3086a0c3c2418b4f0666193435b802b075219d43fa8d0c890734ec27e86bc81af1f0c57287c10c6e004406b864111d2207c2418b4f085a037ca76864d046a32749dc8c4f02be25cc6358415063607ac179819704d609542008988890719043e1863b10c6120c62740d78b6a16f406b8c9c8907239c409952b27de02e464e8749232e0f2c24145ad8d6210122c7c2c3061e489c96e4405880a1fa430e864511ca24942c7440580361ad436987e9080a10d42d6864d0d8510162d6843508091b4e00d86b500221fa421a864d080a1b0e30e8649115223c444a89a3189d1ad63f486b5086a187432488a911e222545a789a30832117435ec3a90d6f313c1108c6a8d6b1924572422f8c8208bc47846598c82205433a45dd8cc60a3c51d45ad886a187432488a911d623c440888950b5a268c1a48a4317f20c4c11085dc869310d41a445ad93fa19d45584349861e4a720f6c4192865006e63987e90d6a006c09f8301030b3224a508c0e827f249c530401b8fd207b432c811b0b5a18dc10e8c890e0a006c2a28613027e06147fe8dff271d07b632c87e90b5a0d240f646b58cb216b400894ed0fd231cc0f6811b003731ec2de801b191107b60f68c888d631f0444c467581860c449fa46598b5a19d432c8c728cf7110c67d46598c3a18dc3f486590a8a171c2638b351912303c6b18825124a42fc33d46598c3a31ec2de864111ce204c32c8b348ceb16b463986370cea16d42de87e918f6004464484430e0a368c3e080d78a72035a33dc4430e0a1ed428d874f265919d63f4861d0c82239c47290bf124a131c31b8c8908861c143da851b0e9e126c59a93bd0a7a26e232cd3251ac64fb460445ad8fd22b44221870517d2368a273c5390e3d10169dc86370c9a1012040c08104a910165618ab915ca0e9420a831b0d6e330c07c892b1262094c4388895032e4be422d43dd882e347a09fc6370a8a085c6ca810d027e16c21a8c03d028d0a5e032814a842f184c31b840501b233720f6c61f18f6203c661418586a206142d6401ba7723164015864d18720c6c1d387050886187c31b8c7b02ce006c06c80cd01be0204607825301f2196200dc02b0c9a30e463d81672772316418d83a70e0a131c221861f0f3e16b407c84cb0cb222dc45c88bf0fe6303c40f8861125a1ed43ac875300360f74186837d03da01f42b4401b910e219c18d833f04d6262417582c10dba201c18686d309ce085c10c8297003516b631b825704a616b41fa8081046a00f40a2465988360b0c26392dd099622dc4338887067e0b4c16a8d80830b06140b9859a8c9b18dc3b8864d01b203342cd808104a5193631b877103061a84040859b0b59180e03282ec8c03156466141838856060c11a45dd9562412c60245af8a4e296a2d6c2570802259466e45a1a7ba1d1c025458f998632522bcd399045a466a115d325045511ae3c2878f0b5d0fee8cc88c680a3014423583fa8ae31df48ae44b7814e12da254c1091441006600884a9003215b632a8a328a9727f4510957314b111de23b895b0a4a1d3ca9d4549a2362882290c4a10a41150639587ea8a431dac36144cb8c3a4c1a25bc3cf057902ae02880ab08d71b7471343758bda46e2198c40702ba240a152d1d7057907ce4c8909c81530b1405b4041808200f42bc407b894601ea022c90303e5007615c958d21b100662e58011095211b42548011084a164c6aa83c707a20f4c15280a9003211ac200801d0ed612843c885af0d863d54978870f096d0076290871705da0ba438580450cda0a4200cc545084a164c6aa821d0c6e112400c870d0a42007200cc0190016522c2d040d78a8a1c742a086b906e902a625480110ff60f4c1e883c7084a164c0548d550c7619d42658617043a18dc22480d7075a1c5c00e870b0dae1ad206bc6ef0dea049c05680d70f221e94393860908220b1426a401d875a1c5c38583310cda0072290c6ef0a41150638f80290a43049c0a1879089eb12f426180412aa913be0388067057912a63ec8010869b180c1a6448384ee42ac84e437ba19245a42d740a980221f643fd85cb26021f6c4a98d550152375c1e384f5090611da054c0110fb211b40088953022a1f643fd85cb260235541e884cb0c2634b405484b706f6130424085252aba2d646cd80ff106620dc44387f309521a945ea44a997ae131ca37944909cd0dee69686130a8a172c25184a1095215dc2bc814302e60dea25bcd9d09421232054c5450b9607e4054806d0b5e049c3c084b70e3d)) (q (ReplayFast.packedGroup 6 0x240223bc9a91a210f1eaab83c7194227345cf43c7878e344447288e720de24944b08d1916fe204c5c487d90fb61c8449343c7990227542da8b970fb2111423b8813078e358c61044779252228c9b443c7902635d462483c708ed27564d4864293a7319cab98b98939b110469349c1875627024e5c433086e2dea424c43710912726ab98c50938b222c83792da83bf1f0c64a41d78832188421b81df0c86231c0eb834e938735d461949c1875230aa0decb390b7a06f24dfcc2b1aea2c924decaf11aea2dba4d2c9a51851176e1d385da905b187441688a893730f4458149b7940635d451b49b3814a05222e8c5d1115126be29c80a5029d26b65f48ad0935718ec34049a58f86303a4d0c42722b628ca4cfc42722b62d624ccc52d1435263e4578f5313fe031c50a497d814a0af24bac417185125ce5c487c3173d035e06b8b3483bf10644b98e4d279620940ef8cf892e7414c20c8e4d03ca4f2a4b4c4272afa45ac0f049678a4e0d6a0e1c6210385259647288e720de204c88e8d751ac62fb24aacd751ac62fda49dc813124f35d46b18b5c8f5f35d46b18bf88cd335d4618465981f21f322acc5250e3d12b630f85590f5d011e2c98c5c802300446aa804683cf14b430e8658808f19a400c80470022249c56c874503ce2e3c49d84ad167d079e535801918320c4411f8621136a100c3ef80b903ce01f45eb811507a23cca493c011008e19a4493801912aa12b45cf4955808e2d3c49dc0470cd224ec6f48a74927719a400c80471851249e0238669003230a466c8a74917f358c61446698cd2011c45f80108327431c200933703250b766b180c705b919a649380111aaa011c33487c112761a3a4a6cfbd0caa2d6a49dcd550f8251845cf49278cd223fe3e08878913b172c44e48d58dfa075243cc8a303a9064e32a819290d3149cabb47f7812e0ae23f0c52710c5075631087e0838716f443c41bd963221e459240478022011c33487c111a9011e02380110cd21f0432a90c708921a945ac4193884e037c4c493112b1d011e0de866900221fdc3e0861f0032064c2248317008e1dbc0e183bb03a91fde0de80110cd21ea43e094610d1f14e43fb419396265284507404788861e7c02394a103262fda023c2131482295c52682c3008e358a0dec66900221f0434781bd00321a942aecaf716ce37a450f41bd8c3e21a40de86a515ee2e4c29385bd0aba218c05c8b75116a100484e8b5890d31a9457b8b671b221b74273468f8c3e1a3c54941bd8fb6171c22186a515ee2dfc38281bd266e2dd20dec61f1aea2094414892510d21ed447f81bc9243110c3cf94da913b1dbc44e4669802219a43ec88d58caa2f5245fcd551929228e37e8982913b0eec4ad46698a4e19a23fbc4e70cee123233dc103274512b621384490c6e50242568e0322de2272334c8a30fee00446aa867b0fb2006445f8fbd0cd22e7a45fcc29117337a45a748af90aa3d4a451c7f700223554147867a913b119412a889ba2ee08d233dc67b14e9221e32388e710262182435ccc314e921866b18a0e90ab030ca8948478c3a42e4454483f8b7a2e52416c8e5104f42fc1ac47f7802214e43fb480f89ee1c623fbc7d920011fd66618b9e8caf195c54a47eb9ac62bda3eac6f51d25180e572957318d50cbe1cd839d080e0cb4197829f053a02b430147d18d76460a32bcaf90cae2dda3decd391422031c52147a5a2362a523c5c61d11511a3691383588ce7105c60b41d783ae26922d7c52b0b5d12a608184a884c3240c13044cb8f8625a2239c4390d19002e005847286b3149c265418d89ea06320dec41d0379000e1ac80028c6719cc319477d87aa43023acc7d90ff51cb62db8cde8d2b1f2c28742f3887e0bca116c4150459177600c803889eb1f2c34a40ab823602aa23cc417136d0f5e3148d0e873310dc69043018b6e0e62179c19f1ad502c620f8d0a8037189c23c401180360bcc008852501621f0c64a852b07ae0c02058c01b01620bcc008852b0a4a446c24e906f11160d2427a83d7192913d600c8a3a816302c400d8b8c87af172c31a87670f961edc3c88799223e1a5438385a1031a0f5c27a80a509461314948801c8163006c179872d003602c4179801100321fa42ee40b180360bcc058872d8f821f0c44c8c9481631fa421a85cb0c3a2b5c3ac864d01623254396877987561dc620a83fc8eb318743a98435167a32546b38705187e505411083a918b91d4e20c8b3c8e8b14ac3fb45dd8a5617743fb472d987a31042de899c8e571064463472787561b0e20a88c683db0ea40f645eb971255cc62c44638f961b0c51342f38022149c6394047883e20b200dc5270023004400d85eb0f86011c64a8b9f15ca18843e187c122360424419883720de204c3f988e50996190437e85bd193a118c5a78dd7189e0eac20a803b05e5118e3e0935b05e7260c0154047886a1f0431a911f08c60bcc3b38a270d2a1c1c0c6872703360d6c2de804719151c9e0238c5c85e7447c21a8b8d16fe1d9c51393870d2a0ea437e87070802063430e8b930b7a190447288e711e242fc409889509964fbc0818af7143e2d643928b75082a0c6c22c82f3061e09ac4c48b668e4b16841e5879288c718d4549846315ad1c361d584151b851b6e30e86408bd7006c2f58b8918e61b4e3528c888bd7006c00885eb0f82) (q (ReplayFast.packedGroup 6 0x371459343558fa64b420bac8e511ce41bc40981748403054c01e8355029e1bd437787130e1e0802151c8dd06b1032e8de9229039a018c11a408d819602340fb800f00220a8c01c8a510b7655cc50c84510c7246f473b8e848547003c151800f0022072c1b38743033e1f2c7d641f78ffe003a046c0cb001e00440c4808d085a138430d85bb0c8623a440f874b14a2291c0cf95730bb6286452e84510c7207da3a5c3af0b7617aa3a1c9cd16f113860468a7106ce0ebe06f842d237a53b40e6889a86cf149c487408d811a00e45038dcf148d0236046890905471f2c078829d8dea139a0e7caed1aea2daa0c4c4e5001d05d688d81448197073c0078011075e05d40c488a9053a003c22787a308520c9c10d8411058a032c1da86e30b460d7c8c182a302a1032e14e80df089e1e8c2148327043610441629289050a032c1da926721f2460c15186bb02a2449c3df418994e2037c1348e4f170a2b2c3344175875e073c0088c8114c2003c2dd861b0c86239c46188e5064e10a432b83b506ce0d841af81750e62057c0c49391165d0d9e13b84e08313230c409822718f505d63d184291c520b142278327043a4a240ba83670e861d2c65c80cb0e12394a0bac18902ea04c42cd867c89c31e8c2148e29058a113c193821d25120a1414180cb0262394c270867c8caf27345c443af839e10a400783af24190236423808c839f003c00886570fb651044a281cf139a28620e7c7690f96073c6ab49458c06221ca208b848caf003c32b87db2882242630d85bb0c86239c40989cd0905195e00780110cad22a64e694411431221e3108981115119a608494fa844f084c29f93ed044e0594443465f8f9617f232bc78b11ce204c0468603884a521a046cb311aea30d2007c603011a0044007811b007214b465988f1112a195c3344603811a003c00886570cbe046c01c852d196623c444a89090c05197e32f842d001e004408d80390a5a32cc47388c30cae25146a78beb123a32724a2c08d0cae25141d58c4e928b0234008800f023600e429689451965180e18983d8801f197c32b808d0022003c3018ca10c3616ec32188f1112a10d44c883a912bd26461a48c0492bf186c2dd8975118d252620b841517f1180e4a48a75085a037c65085bb0c0605c69ae8d57046a17b40b8859b0125252621a895f1942186c2dd88c7082a313a007c65f0cae0234008800f1942186c2dd864311e22254334c349185117ce1a48b68801f10b4334861b0b76190c47288e720de230caa7800f0be6353c5378a35123b0c9c1d8827706be40cc6b945f3853a2d6c134c0df085a4d7413482350d0e17cc0b889031c51003e334861b0b76190c472906f2a9e23c444a800f117e293a007c00f117f10d44d1400f81be10b45bb8269046a17b4007466994e2187421a866918962f9414ec0df076209dc84e8991058a0544045829d265119a64a589a28cbf195c5a78657011a004432f8ca10c3616ec32188e71026195c45f465f929219a4650861b0b76190c472886d086a24741ed841916562c141d4819f0cbe0dfa48ec64311e2225421a845d12130ea4635466992be242430d85bb0c86239c409891d086619a4595491d8c8623c444a89a3118e10645904909923a24224a4c9491942186c2dd8327086a2d3c32188e7102610a420c9053118e057c1d1835f04ee2faa4a4c949169e186c2dd864311ce204c6ba8c4e9293312c5a488471ae924266258d67169122d660081ed161d1ef64848dca8caf192404644f38752319209fc7ef17c5023604684f3027d152e51c8d63140d035e2dd864311ce204c06b44f3811a13cc2a584270cae11248ad8bea8caf152c0088039084e16ec5cf957325ea31aa2a5c54b01e61ef43ec8f528a971094008863b0a96112445a915b1549152e2a585dd0b7614b499b89cd0cad152e008854b14e1221e2b083e11291152e5088d1111ce204c6ba8a4f0b761194833854a89e7023444384f2933f23944928d1914ad25ee3ad9332910f254c00880391202187c2dd864311ca249468c8b7f088e267a26ec8c3102616ec29f8165044e4ef426e856089e702344bd898f0b76187c32188e709e614b450788131ac62902279c08d131e187c2dd864311ca249468c897b110e13cc4e9c84d165113ce30f85bb0c8623944928d1911ce204c060895527be4e9c113815f180613cc60e4887910e29024bdc42512f6112497e498f802200e24bdc011007224044bd80f30fb2263a4bdc0110072109430f85bb0c8623944928d1912024bd45bf49698b76516a487cb8512f63152301c603173d051657a8d7516e1024e1298093028908de226825704a217b411b45698a4e18021e3cd4f193908de34382b1037207844878145007a08da046c3c7002202346418c810b76190c472892519863222007c44d04ae0954085800f03bb00f42b4408d80221f6421390c71f7a195497a843103963eb40468d27033e2d4a046c7d9084e431c7de843125ea02344ec89d2811b1f6432a85bd03ba3cc4046896917b12766451931892cb204c6b18c0e9277239c4b2893a878f00441e389d9166e11dc59849d9909a2d1c30d85bb0c862d3c47289251a322ca2480c4451a4d0f1e00883c71202328468888e7102632244eac7d90ce251843d7490188ee187c00883c719021f64a3088a911ca239c49288131ac6) (ReplayFast.packedGroup 6 0x260c27388ad0e121b7496a8e72867b00d400780112ab60cf2241c5270eb9098e93886fd04c50cf6113861d24e21bf413185bb05631a2447288e720de204c24184411969098e0ea8b84844f1f040c9c60309c105d630e81750c8106160cf875b212d00d6007819309ba00d41138263030a00aa131c00f03261f0434740c98d0e0ac408580c90b6201bc1fb80d903c204c498b42278d82003a01ac011001e064c26e8035190225cc1138c88806b4cdc008800f09d6555c35a8739039616ec21387c1218e1954236843129b20e8c3d7819d1f4233c47cb87870f1a00d40008fa31f521aa4342833d04c51ebe3e0894c8e73109c3e085928d6b13ac3e085bb084e4bd423681cb108e0e8c40d86a502be485c30986b50eb6067c00087871f411ad6617816718c11a962dd89690d6a07aa26ec193001e004426e873919061a9239cc00f0f820044338884d0caa2f8c30d85bb0e722c1443489d48e7316ec30d85270c822394473886d1026255458f82f3165113760c9800f0022137439c4743810a1e4a39cd5570d4b269459a8c811ac616ec43444dd801e1f0400884dd2aae3284352831708622e7c2dd819d12cd1a9629385bb0c82239c40987af169d1376aab84dd007216ec35286410a5a287c5078a410e72258226ed5570f8213742dd86890d4b2394473906f102625843f58b6689bb30845cb8b471ac61114412906f124a508c6e2819718ca0eec97a844707ee0e6c3a788a30f690f0e296957686c3037c134c9af0d01064e134800f03260f0c64442698022003c0c983c3190216ec64187c106c2137461c81710f9214b432088e511ce2324461826918b21d6c0cf9097179e31ec1e583350e921e4a134c42d081631ec48e8bce82e310b406f826902e1137626e87c90b76192e296864a89bb16ec3df90bf10da0bcc62c823701f21c141ac4361966a16ec34486a518722394473892509ba31ec3a480030e863162001c429043a11341da8327264e50941b09289250e000c04287bc8d4b16ec3f043c38f825182113c5bb0785064e0089557001e1f0431d82270d4a16ec0c9897319120f0e0ce844512cd064e3e087db03260f0c2dd8b9f18d629d40ce843d0a5a0d6a1e1c7db0b761f044168a1f0a5a1904472884707862d62416c5bb0f820674222896106b620e4292852d125e295c3a5d2b5281d1a9609681931901089e008800f0f821a942dd874b166a25cc6448961033a1114419835b2ade1374292822718711d2e00895570fb61d2c4164847a0de21b44b08b7f05e62dd2416c5bb173e067429380748e9716ec3a587bf91ca1a223d0c839125e503a3a5d06f124a25845bf87438e0a503a352cca10d4a2e5a113cc7b0e92174c0438e2f0f3502363a48ee880eb11041ad400f8022003c03a808d044d0e161d483848d1b0d2460142278546089c66686fd027e34441b3c8e5217e1a32113c2a3027e3444472906f2a9e1af209fc34918410236008800f00ea089c0468ccd0f961bf44fa86610e9e032c01c861b0b76190c47288f110da225421a813f07520d9a09fc7a114ad02361138075001e004409f80390c3616ec32188e520de553c47888950f9610d404681cb1f5a1ad60cf8b7e827f0a8c21a89a3027e2734351c6b516b1023630d85bb0c86239c46189a316b202345ba413f886a268c09f8c48819710b406f80ca811b10b41d8808c86cf067c8529124854718744a54227844e01d4007801127320a8c5a3861b0b76190c47288f120de2254aa78af7224a510459442a3844e01d4007801105460d9c68888e71026414c9cc88f1112a35d46b1815f224a03c43e5866117da4f5c5d143678546344447388131ac6075c5b342a3854618e43c588e711e2204c44a8d630cbe22d2113c011001e01d41b3861b0b76190c3e582270cc217ac021c0f10e8e1bd4aa28de7050a1f2c021824125d517ae47888950bd62ca44a88b1e8bd723c444a88e7102610646ba9125185d089e30d85bb0c862394837954f11ce230c4098af7044e414c6ba8b591726057c5ba87490cc90d9e3e582a30cc2238c3c5843511e222544d18c4924c22f8a151cb9703ae2d1a06bc63908a244ec9144075801e01d406b811b03ef1f2c73d4189833e1a8a06bc07501ae046c4c785bb0a5a186c32088e520de35ec5c441878206045494040d78236004401c85bb0a5a186c32088e520de0624007844b0fa6035c213915b16b216ec296861b1afa190206bc11b01e635ec457408d84ee0c9c48e835f030e2e4a03ac08d001e004406b81f700ea32042dd82a30856320430d864311ca42fc31c845114c248a49c084c70a4e03e4085851f02a21bf411a8e5301ee036465883628393211c6b1407583ee035c046800f0f4600441b3842b190216ec2f5844f0dc6168c03a81c91c4249c21b3cc810547186c2dd864311ce259459a41f783ee035e007801101ae0d9c3a18c810c3616ec32188e5217e48a407c82a28e871d0c06b83670cad1d0e06b8367002232021b3c809001d035e04680d7002229c430d85bb0c86239c4098861136d035e046801106ce035c007922901f218e468086fd10590d9e046801106ce035e640861b01ad0d9e046800f00220d9c30d85bb0c861d0c49d8b292ae62bda3a1c7d309c30eec6e9876924e2392435d890523061e4c9c580a512b90d9e30e83550f16239449d906f15ea)))) (q (q (ReplayFast.packedGroup 6 0xd5402343c7a882011a1c8cb8d06c3553c63942f38b7610fc3ad8ca4828b34640cf897a808f003c64a83610f861f040a2800f18e64cdc7de800f187e00446478427171a258441a887105e6011a1b0c00f192a0d840a2800f00220e442158c8f0b76344467588e711e21d6c461889518ba102c6458bd5123a0f1a1c8c00f045e3444478889512fe30fa1b0c00f06c231d40a287d91f7a00440078c91139a2e3a1b0c145001e00446478d1111ca249468c890106c231444a98b7a86c312d46394145828a003c0ef8145001e004459e8c8f0ea634444788895224a239c4098d7527de0d8462e8c3f07220f1e1a48c168723000c3a48c8a86c3075c5c6414586c20514007839118e61f043384391845e003c639800f167a325461f8d75104a21b4179884d18b90d860a2800f06c211946394367982e4e5c5344361845e3444473881311ca2494007829d06c22cfc68c884d16490d866ba8c411a322134615429d93862cb20a2c00f171a0a7411782850f82003c6398721192a1f042dd814512c2149441c8c5d125e1d2a14ec00f171a08bc0078b3d192a1114ab78c3e850b08bc00789cd171908be008800f191d027e1d5841508b100d618784fc801f003c01a8011045e0a1414e85270f8227d43a780f70dfa198404f83610c3616ec1b3864087070ea41c24361984210d430e84c70b1d027e07880cb0dea00e430d85bb0c8223c444a88e5119221b485f843510f6295c1d4819f0706353484b83db09ba027c536429d850a08bc01a80110a4e0a7217fd07107090a7614e82ff0c3616ec00d864116ce23c444a8361070b105c21a8dc286c30eac1d48b752ab62dfa17fcc21172e0c3c20b843722361cec83786fd111649c42798458853b101430d85bb0c8223a440f801b053a072c5bf819f05fe287c08a81031eb10bfe5bf83a90d4a057c0cf85bb085a037c11e86131726176c351429d8c3616ec32088e5217e006c93886fd10f60d6450f80f901be14e44d98b58850b149c01a800f08aa004411787c319420a144d285bb0c36190447588110f8219d4347802a850b18ec3e18ca10b76186c32088e711860a1421683ab0752465c6278c6b123a0f1a142c4350f86131c65085bb0c361904478889511d2207c472886d217e215c4738455050a31ac0cf81eb02be0dc401583130206116417f85f507c20f7c4258382850b10d43e18ca10b76186c32088f1112a23ac408863b08aa0d8401583131c8611648cb807d082a0efc3f38c4e845f003c01a87c100220e4421280f713ea1bf43a7829d0c3616ec33080f1050a4e641c28b1316520c3c21a8527075208ba1c2c5bb0c361a24473881320a6358c4aa815f27ae2eba142c5bb0c361bd42ac8641050a23944788b29217e21b444a843506b20ea40cf838507060bdc4204285883216ec30d864110c6239447388f1217e21b4409889520a654ac0af80b909ba1d1c14284290911137661783a90866067c1c2835909ab0bdc22c429d968e198421a8c6507520a746de8c20853b03c414e8038884b0e44202842509aa149c2dd861b003619044598b66884b109426acaf70a4e006a212c5270b76186c00d864110c6239c5ba881320a64fbc0af8b930e9219945ac4405972e00e429c88d51d8d0e463e1845519422d3c30d85bb07220c8c4d243c587561f8a1c8c7c3169e16ec30d8391193a21a49f743918a4e16ec30d863b0f86190443188e7189e204c3a4905302be19948cb433d90a62392191c8691ac50ac68ca85a30fa21b8a0a2c19d088a0d6a031c1631db100d601a814503ee003c3e08035028a1984031801101ee1c1c37e863908a21e8c8de8e7709aa0ac49148e3f01f2184c5658c810c36209c3df42b1806a003c3e0814501ee1c1c008866113ea0bc403191bd1cee13540cb80bb0e9e18e410e87a30c76320430d85bb0d122394464859d0a7a182430b8539092255b2031c06303ed073e4fa80f70ebe1974178870908a210949069469015a1e1c0e7867d039a53142b841cf9c0640e42b84175884a4832031c65d0022003c3e089f501ee1c1c31c84510f4618eca308323245246f41c8846d02160aec0e680631c7e1e0407a86170caa02ec3c3828b0afa1a6438f852505ae187457d8bab174216ec4314145802205140ba803500720ac42024175806a051419e8175084e004401c85bb0c36003c3e083c525a2072c0e7844b22b604542dd861b11ca42fc509887b02061bf47af82670f0e48321e2c33d002200e429380758b7601d219ec175084e004401c800f033a067c22587c122b64b445a941cf933219020bac7ff09ca03cc0088039001e1f040e792d103963d1419e885513fe286c0ba433d822a0f120e7c5bb0c36065c0cf819d100a2bb43f08b6a828b004401a81451012073c19e880908090cf640482b1a4e21bf40ea8b8884c7050c26e41cf970a098c0e581ce828b00d419e81450ffe00440e582b1080b16ec30d85270c822394837840485632e140e7cc55033614e42938f9e828b004419e8035028a32042dd861b05610516008800f028a149c0e744dd8ba61e420e7c5bb0c361904472906f223616ec30d864111ce204c0e7819f11d2207c472886d087605d457583a7063607bc1bf807d052a2b9c1e882bc82eb16ec30d864111ce204c225892710c651a45a841458f82149c26381750b6a21e40a2882b0a72) (q (ReplayFast.packedGroup 6 0x2ca2346c313007217743f486b111e22254825868c8d630a3c30e8da90bef146464e431f934e0f7218ec53511f10c6629a80e30dee397415a42fb843a1e8c22880f713ea48a42fb91bc820f18b43cf84410586106c6b1882520de249443e94231b120c6418f831d032e0e6c3a787b50e061c0417d81068bf714d4070814a82ab02840d7820502d605dc3644049877e113410e80a1210a06bc9a185fb040a012436482930cda0552354c44126291a9629a83bf0e3e02cc3c946a38f961da493887930e0e1c240a146a18a6a03849c6468f8a725082344ccbd0f2d1a1629c94108cfb07fc13681d88ce714d4a71428da3220a320d4c1a928c919462eb83c10415085e2598216855f113415745918a0243f424a85908c470fdc90c4603859210bc20845f78db2533a0c2c18525b2503a2fac0db1cb50cc60e6918c85070bac176828308020b14097825504a217dc086816d0661012ea6a804a82ff4ed4925859a82bb04bc2f785ed04aa094c1ff810d0b3605fc0ae41858c4a06122a1c20501424f62257c41b0586150a136c32d02de4c5a083c2c308360b741c88d890dc209b40838105095d17ae44683848bb713142d7cd45057d168e8a1942d0241167622193788b1f02848444505889a1dda146cd45051a14122bdd355230915c61d59099013d1566263870509f9150e38288848a2f01fc10343bd821602840b68204853702841de829a85ff0bfc88d41ad81be166c35081ad04c113f63cf853f10ca503a279c43911e513ae0d885cf04190226044802289c3175c1e680a3210d05b60b6817d00450f268378e5683e709dc1e481f2864b29dc0d28a7a800b0c9400244dd85860c3c9d7445b8dd6116a040c63701010a5e0dd829689131e847114445a8f62b72212c6f50e3d103e21c882510260d4c9594223844650d2202c31b1ad90fee0f0823a878f131c08185290c464b721e2d18b15c50ebe1878a968723031ca018d6282e319340b84369886a0e9418d89cf07090d8618783a506360da21aad11b074a0bfa19ece3926710b966978d62850b0c3c02a41bda7d63d5207aca7d159205a4559407580ea00bc01687c1008e003c0088c8f01ea31740de80f713ea1bf43a7833d187e0d8c0cf85bb0c360a141d48a690a560c4c08182e4867b00b43e0804713ea1d3c07b8011001e323c62e802f067a322c3098354850b186c2d7828514b50d5631c84510f46145a19ec19f0b76280441185da837b03d4008800f00ea323c2dd861b005e2e340e58489042a06f4419883520de1fc4472833d187e353c6d58c8b0c8214fc2078cc6867b003c03a8b8d01ea31740088c8f0c3606f4837888b106a207c24485bb005e176cac283a702be0cf4216915f19150cf6639829d870a305a07ac011001e00b403a8c8f0f82011c330955b232a1da45c68c3f0e121c1c1b08835103e03d44b4816719161f0429183bf17a903d61d58c7280eb011c404802f801e2cf40088075008e00b43e089f5005e003c64785bb0cc203c432880f5187e2f54133c3cb039f09fc48a40f59aea20a440f8227078a314203ac02f00ea00440e5800f191e2e3430d85bb091206f441980f5102631cc9f78c8a837b553c35840f58ba63e8203ac02f008e003c0088c8f2ab62e341b08833102635d461f402f805e00b43e0804700ea003c07a863b002204b430d85bb0cc227d43a780f70dfa073c0de819f04ce2824295828582060cf43204267844e29246f48bf0837b294c5928de917f901d602387ff037a18ec00880f5025a16ec00783550912099c1138af100ea2822133c00f09122dbc52480758a5601d20dec00f06aa00b43e08655177d03d601687c101ea19c407a8047237a112c31c802d0f824e0400780112992054c64785bb0caa27d423687871f1a2c040b18bb281eb011c225802d0f820c5c008800f008e323c2dd861b01ea0dac0cf828516322bc40de95850cfe057c3a78267289e1c2438385f70bda050c2e9857a850b30fc113c3a700c503d6008800f191e03d46158b2510062dea07ac011008e089c016406380c635d2016c02d0722011c00780110c7608bc09685bb01ea31741428a6918e614ac32388f1112a44945ea867311c64982117c02d0722011c0078011045e0a741b1c42b0f46114431c80cb237a4e049148e77039a32c465581510db203dc1b18e52853b323c2dd8c5d2ae62e32117c22f01ea003c68888f1112a0a7459e81ed18e50a76007839118b903d6016802f8ffe011a016c011005a0e44007802f187e00e42dd861b18ba0e9c63984150866231a017c02f008e1974008802d00720e44023800f0396122461f87cf18ba0e9c7d883d10b7655cc5aa402f878e00b40fb8046805b0e440238011080a00b41d78391008e003c008865d191e186c2dd8c73138210d41fd402d808e10141c8800f002208bc30d85bb1a22239447388c9102600b42f5829c805b18e4228944f0f9e48a48de93810e9e518432a90050216065c0e69599212e1674145877f01ea3e4c2a18fc520263d4c0178693005910161c880110396011c0078c8f0b7630fc2448405084a272c4e084448913067c0ce8b7a888b16ec30d86c2884b27245c044058f9e3eb21e3c391001e004464785bb1a22239c40989bd2ae626fa0c1d1bd0d0e48a40dc81e10306166a1c8c3c7001e00441aa8c8f1a222394837839086ab) (ReplayFast.packedGroup 6 0x44a2083632732381c0af9113222a16d4292951d288203c43e589f500221d1c336863908a21e8c10e91bd2a7e39dc16483470ace371c34d871e868f1d1c02f8347092215f235bc53501e21f2c25cc6f30e3d05fe20b830f23dd054e01984550c7605fc0a987c10f860c741f781f386ca1a020a9c17f0066054c0f9836517d507ce0ad815d03e6192459e41f38c3e330c494892f102622c4829952b0c8a057c05c81f30507149c5ea415b81c610a437b828282a705fc019815302b612e403a8171150d12e682f8b4e82b7054c0ad83ef80ea2b920adc15302fe10d420c8ae507de056c64e874900062504635415ba7de370440983a911ce1adc6888ca082a705fc019815300ea192456b4153885210d407186f70a6a4bec3648501253e17d40a78401114a09540a9815b0972505ca8e898722911b2621486f725f617d420082c501011ac629a94e68abf187c542864d0856353c467951d0ad22b5a0bfc03308aa05fc3e189a512ea0c3c2af817d19421acc64e86b10c3616dc64a85270c82239c4098d6302ba2d3a358c5df0d623f4a359c3cd0f4e0db42eb9087014235220bec5cf02f91ac62da817d194216dc26d8c9c8abf1f0c0198ae500ea157c02e8b4e8abf1f0c5728075061e18ec21a80330abe32843588c9d27de05944148813118a22349c884590e6217da358c7c30c762b9403a87490bee0e14446881320a6057c6f645f788aa1f041d485e998d6171635286808abf2b9403a86b707520e14446881320a64fbc0af85c487df16ec2de85f7194105fe019855f02fe0576849936501b203340ae417f8d6230a4019855f0d620fbc589417d82fe05f42f443ef886a0f34661870512524c6440985b507de414a358c0330abe10d41878663169e381c0af83cd0c3a39642da86ae8bd305fc0d88095040d157e019855f0856233c03a85e900ea198c572455f8abe179e5898663169d09fe1e5827f1819157e9cc855f00ea179c2f4caab0c922ac22f3cd330cc62b622afc55f155e157c61484350e0a07922afc3490abe269c572455f8cc60d2444988b11a2210d41878e0702ca222c492815f0abe17160a88c9c8abf391c48941e58c3e4c64a0a8db903ca557a2a7d3e12a5513b651e866314dd0f0e72c9113082e280a1b7c7310abd0d7e8de81a724521bfc31c87a3043a185434586b3016a18242a781db8cde03c2058c2c30161073e5a78c29272e29d2075c429079a087422683270f564a1c9448084806703ac0e7803303b62932185c7630615076e0ed80f12882238c0cc8bb883b71ac4072c7c3189d00ce01980eb039e09c4519403381d6073c01987c30f820f3406985dd0c3603945a784190a1e32742db81db192a0f0c01841db88aa18ec37b86b511ce204ca9580b926d61a02019c0eb039e0f3406985dd0066039631c83cd01e21d1c966898481a705e49b28dbf01ca034c2f6812f04a650ac1024033862610d4019828f169e4ec464a40338626186c21a86f7051e2d3c72c85b7006632720e7c1db149a076c07583cd08aa073c3e088ab0055073e07581cf02f24d943b9842b1b7e00e411c85ed210a4b34a79843508aa0d7c187951b147a267c396435f8c36117c889888b0b6e24945378d1914a9073e07583cd086a11541b780f10fd21f2ca2089f50072017c30d85b506be073ca77436f86de0c3c520436f886a53cc22f888b124a21aa0edc1db08aa466c189843501d617143e087c317ee313c1618451199a1fa4a2089f50dfa00e4617874f0a5618740818de925ba0f1c8c288d7163e179c2f48c3f10b2216c40384ed0fe20dbc5008c468b8b11548cd85c483b703ac0ed86c1879a03c43e588a68d1b217c45886b486bf4e6488941db81d60f341898455118225d40ed89a505861a3464a852d01861b040bc8773085600e411c90930c3632742f685b70c82239c475885110220b6c09b826b01f254e41af46c188aa22e44d2468da46222e20edc8c112ea0c4c21a81db0d1a1dcc21580390472186c88a91130a5a16dc646468da732165c44688130061076e91881da870f057c72341dba73217120a8c74926ad03ae07581510f8607dc572415193f60e1c1478ae481d7076c0758455288200aca2084350c76293453a8221025a16ec4ce40eb83b601d4a20836b08aa18ec07587c30d6e313c189812d076a0c9c2dd86d911ce23ac40988c310221a3464e853f27de2d3c21586151bf202e4340823d0dd214bc0af81510ac21344991468d9a9e1d245a78003272e2692075d4410d6201d431d8221025a510436088f1112a165c1a48419051e30a45f580eb169d076e0ed845514ae1a340fb802a8d1b1a340fb8a748d1b0bcc2ee8663148103ae13b80ea83b70c4c34687c303b630bc62786c90752333437e810311b11b2631d8c4f0fd21b6409641db8f820c4c21a80750d92239447588f11022225437585bb0e0633344fa86fd0e9e14ac08188d90272076c42947038f861f0422a8c6b075234343fd89a48dd71f0c22a80390bba1fa44d2838318d51b2618984350d921b662dd86b48d931f0c22a80390bba1fa44d28c6b082e0ea422c888d10264e5c5a78dd7193a1b0e2de86b58a561b6a346c31300ea1a3435a88f1112a24fa35ac0750d1a1ad4360c52b19651ad601c87e90d630a3c627468d86261a3468888f1112a412c2cb834917861064601827701d6))) (q (ReplayFast.packedGroup 6 0x2a242de8b62868b1f2c1a242a780ba0a9a1aec0e108561ccc37b92fb0faa0bac1638e4b0b960d7445087968b03330c2f942a7a48a18542158b8900325414a7c889311620a9c92583cd0b9e157e0bc823d01aa199c41d809104150a9e15389b11e510f5e3e583d68ab710d400c950515ee187472c45598852177497d80e30a6a0b16162814b25fe053a28dc1091315044e2de8112865f288457c905b16d106de071853506320f54050891b121645240a491d70ede06dc66b83f7065d14560518d8a89fb06941ad44a18b9e4e744c693d50a06128437844e1864e10ac0bc93650e6e150a259c1c7123602848b393cc895b1f2c3718769032e1e642da834e87af0f3427a83d7144e1c1c2d04493879a173c3b781b70b0202849e9934288cb173c9c443d78b9e23d21bbc5cf09250c062dd83011af50d163b384f5144e1c1c2d08790860320c435a42b7a1724e5a15ac29f13e106068de81a70c7211449c092290f46087432e87cf222e0f4c88681810576185c90042b38c7214d468087090fa6445c35641e58a6a0792133c5952055076e32c93b4830b14d418c82b505664c7a0b9c0c9096605cc1289031028d034e10e859f085a00dc84292cd114a08d420881db2585009e15b802729a100ce01980d3187206141e88bb8830b034c0199173187101c603893ac8307172c24f417d9cc60d12087c8e70e59034e06986c101a600cc08787ff02fa03c4a2087cb13ea099c54c417d8fd2060c35b802e82b70c44081868d2309043e0fb80d38066043c06990a702b5057628a8cc682b732240ae821302fa320c16483d7030a1f04287830102b631cc63d855918b10c0638284430f3e084c63d89a518b24c9429f85b709fa0b0c3ad940f125224ac49688070fe22174500859906ee1454186418587ae05740be8c8305920c040ad84e103090c06359830118b106163828cc3125224ac49687f10fe606143ad8c5318a214fc2ad4185830a31b429384c70a3612b2180ccc312561fc43ad8c7b030b084c29f85b7030a0c021ebc17d190105760ae8b34830b0f5c2cc40d388ca034a075c5b72755034e0198c89021e00cc06984430c3e06143e0855f007219c4075850f18b200ac63d875b0e0a14ac2db87b51f9e1902338c02b1bd2303a2afc019134a37a40154185851e2982069c465030a2cd41e680d3005632244d2923109b7528463941c1aa1a232a0c2c185166e281c0e0801901d62cc45918d19125a1fcc26d949d1659136e0758b230eb614ac18084db165d07066bf8b08830b05e46df85ed08560f3406991c307fe1df43d6412d91ca249468c8c58821f00cc096810f08ca06145688be9030a157c5684185808e017459a410f825a00cc08787c10ce200cc096810f135a00cc096810f166a3224023802b038200e422187c10e0a353c29585bb0c3e18542158c7b0c82061447288e718b2249446183b50f6a1d3c6e581bf03721c84333941a838300ac00c8dd7134a31ec0a2c2c3062216f43469376821f11940878a7d15a227e439489f920be35fc554410f88ca00b4364861f0e06051431b8dd7051e29742de8cc3125e22c4087863f03821494129806700e6172c26141458c3e00b401c85bb051e353c0878a5d0a7e0514528844d076a1baa381c28f140d19ee295867a8dd74eec9d642418c2a485c3fe823a825b00cc09682410f8219c44d6861d0f8219c431d80470a6a0c7499286eb08861c143818c7b02ca4fb44128829124a23143da874f0e4232042e5879907961a02390c1852722316439883b50f251c0e3a485190ba6122c47787908b0b131c28dd3bd0b0a146a120c033048200b42328c8908861c1498c85bd0b7631ec28c8c80875f25e4614412d806604b41d7812d0e0611940154703825a37a43e086710ff6303a375c7c10ce23222096c12d008e1c0c14783ee825b18743758a75198624bc458812d0e0711944fc412d8c7634446d4812d08ca146452e46eb851e1b262328c888d37364c87785f923510ebe02387c1075e19c45f443af808e19c456840b1862202c21bdc749000509062328ace83cb03843738241008700f40a74033808600cc0f2837b22ae238c1d745f1885e0bea2b3d1bd2452042c0978095034e114431c938103b2362a1d7c91b177106b61b88d570b3e05ac2f881ac86f700cc02181e5075e0dec62786490e0a2ecc48c80a1123614948f9941086f700cc02181b127724ed408685cf06f6246c5dd864917650ebe02180e5008600cc0f283bd075d12e6050804926861ac4a46938d23ae203a1dec53501c64e3418c439f821a042c935807f073e166a1d7cc4f0cc62fda0f2c04303ca0d8e61f800f157107960f286b70065079602181e5008e2ae20f2c04301ca07940218033189e187c3318cc3125e24c44588895075e11546d48363163e417c064919b224a2fb21d7ca7920be2a9a1b1cb1b20be2fca0f2c04301ca010c6278419086a1c140f28ab8868f0c3c8c242c9889a0c9c9db83b3035e455434383bc82a7198c58940438066010c0a9418383060d8a0b6cad71a662aba021c63908a205b402187c113ea0b24008944101e20d8c133802f15450b2602187c1051314d4117c4b901e1010e1178171008508be31c8451045e05b691491bd2702042c0b6812f01e20f34144422f8d6e08bc008861d086a510407887cb06c627d413383af150a) (q (ReplayFast.packedGroup 6 0x8541a7896f04be21f402d800482a314e40a845519a2e2c522a7c5b71839152e68b8c108a43561c68b8b368a374ea45914519a5b6295a286c52b0df514260d28398894314ac50f41fb83f646f224fcc611a32327224ac54b14b5124e0088ade870f0e1c63d448f968e388c59443c99b122f1215bc2b70c810ed65a787c316690ebe199801a870f1f0c64e438397d22b921bcc48b0a6212f21aec78f1b650d5e2938ad886571e1438f42ef8a56295a16ec5cb091d0ac620f82dc839f040c919416d8a5627ea041cc9d228e318200dd3370226160c019801b010610d40b687c10f862a4c572955b03962b0c71181a5106620d440987f1039e1d241588aaf1a9e2a14829815f0cca2a8a158d55b1586388c837888b070a0e8c04641cf842a186c2c1951d15ba14fc663835b0a1236ac40c416d8106006c08981cf05620bbc3a48ae5228e2b0c1da840b150a1064207905302be37b4993842902d90bbe01981130036073caad87cb0b06072c7058ac28563160ca8e8690839f006c088c0331525020e567801b8226160c019807509ae0d5c3e0835d086a1f0c08885511a9e1d2400d82cb08521bdc4a781cf033a32d44198813010638bc0e582b1264e16fc5a740839f52020c7d241cf822201d43a486f7129e2d6200dc03302260d5c1ae811100ea18ec6a787490f8610d43e082ef196a20cc83788131116006c4d281cf0bee0e1200dc113086a32d4837888b1066204c0ce80750e9215442c180332ab6072c1c38fa920a654ac32d801b02be02e44888525229a23ec24a832b0dda02ec000880b1f450bbe2c189732ab6072c5bf819f07523e6c1e58b5882231f0c21a80750f82044465a883320de204c44583790ff60bbcaad838727de31841c18c1c870f2c4c1c18b2886f310d408887c300ea1f042dd922f02be33d41d48379193a556c6304379996a20d440f883311860de20f5c50d0e75044603a85bb12e62e4caad8b7f033e0ea40f5811115ed07ae917905f02be2d9c0f58f1307090d7603a8b8906ba0ebc1c3432ba1fa133c2ff929f0e9202ec3db832b0e1216421d7c6f70b7611040ce835b0a4a1d2446f438780ea353c2208cb51066204c6078b35083e0e1c11443778d4a316438e86fd09110d765c4844106ae0ddc63d8cb5106a207c41988c319ce2cd43a787c102ca0d721bbcb8900ea0ddc1ab437999ce1d3c1ae437788561f042208cb5106a207c41988c318f6339c3a7830114c21ccc0af835d92d24e441d187310f250d5e4e6865700ea0d746a78d1111ce23c4409889506ae1bdc5ac854f15ed0d7632b80751a22239c4788813112a0d5c82f8b9327de2bda1abc6bd0cad0d4e0718876868b41bc354430d904a2182177cc9d075e2d3a0ebca1f03ae2d9a089d3370225056e221870502b50a9e03c904c841728541478b6883af4ea457b41138066044c0eb80391902082c5cb82a705de0c341b28be2861b4e6461082c3061e2d1c1c8826b26862f8a177c2a71a0a308415383cd1a0a138421a82c3082e0c3c63282c70c42042429383c912850b1e2da857e854f003c56f420b8226075c64741df805a2b520ebc113006618ec00885cf068a075c0ef82a70f8625cc1058377169e0b94162c1f313490a9e0ef81d70a3600442e78345054e00641b2864916b50a9e00885cf068a165435e41df83ae00442e7834503be1b4c4b9420b803200ac66c89a483bf075c4438b8883af00442e7834518e6077c5c680110b9e0d14177413f8882188432183c311ca0d4ca8d4113854e044c01c8535190204fc3e087c31942446c419906f1026222c0eb8b4720a6057c723905302be325c9f78adf079a05420ebd23120be2b7caad8c210706319209fc039190214d424e911b194241bc3e5888b027e1bdc07182c50faa0c8494f888882a3177c05194110f32129c1054113854e044c0a887c10b020b1a0a8c1d70f82156c2c08b35223626949928833058637a4409802b0452057c0a88c7b27da446c41b885d107204242208215159e3224249879f1e961c1462c83f306f20c32152c2a50e39075e1ae81d7058f4f743e084410ab62694161830f0212446c39d88370dfa217418182950a5e148403c871483af375c3e08c7b03ae16d42de8acf079a127a0ebc7c10ab6446c83788e508561ad4015873319123d2c2e5874f06ad044e08993dd054e157c0eb924b058e16d41a2849d09d230a20ebc55f0b6a0d142508113054e00cc2ac85e703ae14622afc1130d220a9a250d2450c2a375c2158113054e156c34885b50942492c1e6855e8943128434885bd0a331274572435d86ba1772250c49d1939044e15381130b9e0d1419742c78852177437b92fb01c617d43ea89030a6a0b1c0da88a109410cbe24e8c88822716642d085190882044c19745a1893a2b422ccc3450b6a19a22c0c31d0bb90cbe24e8c7c854f00cc1538b970f8225cc3b384f5144e1c1c3928b58858b10041fa92fb0bb90a9e0198b970a3200cc5c482a7065e16042da8345058a492c1e685950b421af22cac88b124a1fd2162c53500660b1401985950692222c8378925198616622d0c4290dee4bec07187d51c2a240c16388a10b9916065c482a7065e14d42ad861d0c8623944788925112a1604162c42925f6038c162455b8b960d12197c0192a0a156ca7c85b511160d144928cc3065d166641f87a48b2b) (ReplayFast.packedGroup 6 0xf0caa08a650b6a1494078866b2165033606687e901b1033606c84510c72020c066813f0072186c39688e511ce23244099435020a03aa09fc0d908a218e4041820504aa00e40cb813f0e59081659a80cd810600e439688f1112a033401984150b2d033606c84510c72020c0028a710e5a239447388c91026033435f810584aa065c08240cd810629c439688f1112a239c4098033286a03320e3c4ed14b9036606c8205038e4ea460e41c784ce081404181c684cf03641028267051e416c60f4267840a020c2764205810603641028033286a204c473872d007234fc114c9b114c103ae0028039148e03ac5f7420581b2084c0418033286a2094409892511ce1cb401c82050f3e187c21c856b1a1219146dc874f0b6a467429e850b10fd081601994351026239c0b489b108aa10d4a8d8e0681b3020c5a783b3162503361a48a028107020c06686ff192e036406680832452042c8de812f012a1bfc102856706d9081601991570ace186c1028c130ba22ffa102c435061e34cc703815f0efa2f4a06ccb43019b020c914810b237a04bc04a80330dfe455c31d80cd286a204c44688e70e5a0f9c2b3878b06d5033604186ff168e020c2b3834e810700cc210841d010642140d7844d0c3203341dc840b0b6a190c47388130452057c10280a104cd03360418421019a036463d8213276e03e40d784230e0a193c2da858f1751108e3cf83491116223442b83c108f1036604190850c3210840668c1f18fa0c3c21a8e591c0e16d40af83c10d5d020e06684212612084c01980d90846020c63e4423806610f415083a5093d0a8630f93b308620ffc0d893b505421cac0af85b526e2108c103443d8426307c631830f1bc60da206cc033042610f463e80d9181110f6109843d1932317c1b08c1a887b10f422b849f8cc62ffa22bcd1920c2254221ecc1f0692222c492849e884303345a28b0d0cc6054e9848b2e819b054c9848033286a204c473888d104a249420e8421277210f460780cd191110f69d9843103624ed49dc803312a211744c883a30c3e4ce4684874f0b6a1dd41068423812a166a210c033286a204c473872d111a107430e86430b6a320421a845d07ce0e8c205c1af014608321f3c951069230020a9d30902a50ece6bf8a0e86db18ec0c08c7a86d70604637434f8c3a46f40cb922901f22cf4197c5b70a4e131c31f88e5217e232428f934114010ca618782c7874a13ca12fcd3f168d076e58581db161d083e4108a5c838f4c2452e41a1885e1f2c17d413f91ca2324082c3e71401020e0418d96819b084c066803281b331dc2578c52819b330c49480c592423162044c3a507b9020e604892118a5006e47289251a322b0a002c0890ab6020c00283330036044c01980c50b6a108c79240c58c360312044c55b01060014199801b0226186c0198089018a16dc34a8b92818b03143214089866600cc002855b0106006c089861b0b06022406286430e5a19142da8525172626542058d070a8e071c210877a818b23c444a8349171102261998033000a156c0418113003602242db855f1706287482d8af28113186c50f93ab15ed020e002833300662d9a002c333003600141e68669058e19a404480830ab60ccc00d86950666044c2db844100360f3430d80c5082e0d24698888b20de12b47118a54818b160caa340898106156c199801b000a0f340898089019a0b1c06240cd86da102c727826b01721604644914718b103162db858314da48dc837888b0692551a044c0830ab60ccc00d80050226186c2c195530c8623c444a834914c232dc1d9843c8107020c3348333022616dc00d86951839020e00283330226006c0418089196e0ecc2ac40898666044c04185b7000a30745208c2908161f748a38dfd17f9020e199801b000a05e42158441079a554c1a7819714824d942a180cd01b2083c1948088800b0ccc00d811304be001404186690b6e0414062869516850316199811300360f3430d85830d2a16d422080c52a8d041619981130cd216dc041800504be186c00d81050d2a2cbc50593991a610416199801b090a1a5453640838666006c41e800584be0ccc089855b01060dac09f8005020a054e5a781531669041619981130b6a110400d83cd0c360cbc062c30f0692381c445815f20de09240cb8456800b186c32188f1112a0d2459a861b0c8623c444a834911ce204c1619325045603146448441069e06844b781050f3e0014ab3413f8ab6097c199801b022604fc2af85b7088229b491b8485062241bca588b2e827f554c09f8a60884712cc4ca40838666044c12f855b0036157c04184410c360d3c32181a511e222541a48c5884bf0ccc220801b079a097c25683330036044c21185b70abe3072211c25f08461a446074423864e0ccc00d83cd0226108c6ee84e10e5a3072270c447064e239438d8c2884bf0ccc00d811304be1a542a7866884bf0ccc08985830036156c12f93990abe11042c1855909c2266c602455b86664c2400d45598b06156c2ac4581869225ac0bf40058ea20012242c485246d15fe64081a518b1157ea4a8994841f083c10285b52a2d10f621e8c80810716dc041443d98b210f48a381a51ba231f2270d147034a15641a743b3876613822adc5b7228e2ffa2accc1f0b6e308a12fcc0b1821016e2938c16800b188432188e711ca))))) (q (q (q (ReplayFast.packedGroup 6 0x2c0bd8d4b0bae054c096877d174904b622b8c0281db01fc04480ed0a56002c6a5817b0bae054c30d88d3025a1912076c08901da01fa09bc31b074a4c0a076c00b009e352c0028a4d14c205ec3be85d702a608e42098d4b29de0b1c52b40898112002c03f817b1a96186c0278005026e2fe40768c110bae19140a988f109c6301209bc07f00160224066804f270a08e405c84131a96186c3a28c89062a191488a88eb0866204409b80f9276e31aa066c04f14e90226005868b00ff022403f80cd0a56013c2938a3a81db290c2968c18819b03349d4930901da01fc0448527009e198c52d40ed80fe013c0448744819b01fc295804f011201fc2938a0880ff4c2407680cd0112186c0278155009e00145fb841d148224e403f4155800a290c60c8bf9027f0d0c32240ed819a2c540278a03261200145838b09082a54946f040cda612186c06693a7042602240278005027e191447388f11026225424a8d632a7a55840768a6a827f4e9c5248a47018e4e94a9540cda612033459a88d3169d022604a852b2612025404480050af2186c32288f1112a165c6074089a61202542958095000a04fc0aa800b0c364e9c0278b350872115c23d8b291116224c0d7844d078224944588e690ad6191c3a785890b1a0e7429780892a463eca0aac61b274e2d3a09fc61b274e2c7a04ac095009e290209aca6108ae295a076c41b0f3e10e4139908f08e50336027861b0c8a23c444a8349140d0256984804f14c2013c3318a7481131754076407f800a301c1a58bee809f013c8de9229021604bc04a800b00fe12ac002863b0112033206cc435026903360c081a08113159c027407fa76a0434085807f03621724237404f8016175c075804f1806013c12f800b0bae03ac331930918b1013e0278267027e022406680d900660e941508c2081b3002c25581da8113099c09f861f006610fc00585d70112084c0aa892112521ec43a7943101b10226133800b0956022409f8033074a0c7a09fcc29027e002c1078033009e10cc1d28d351929099e027800b0956097c68c8929125a1fcc1338b130c36305c38285690a4e186c2c2426784be3464494879f001612ac019831b0876106ca4f832904264c2459a425f9852002c027820f261232246998c94841f12ac5a740eb8782102a027c0050016013c07542058bae028c2434135861e3962027c611210a4edc34381af053617e4085867d04da0a34011807f012a013a075c5130016175c01993090a6a04d40758c891902020e0418c5881d710d40758ca1168e3194610815584260d8209ad3b3276a0ffc1cf40eb81d6115c3318c0281d72d3c6148c6b061e0e94aac84df1c0d03366108d3f181d022612f8b348107303c59a8213095d007e20a82c680170334041801f0016455c60e841b0cba0222066c00b000a311a044cc1d18f603ac630400b8106007c03091bd032e48a407c91570dfe19740058039019a00cc2db861b0a560cbc04440cd8106007c37f800b007246f40308197245203e430d832f14d1002e041801f0dfe455c019865d019a114431c9381237a069c914859b0016104c6408c65184203ae1d2830f0f96116a066c5b70c36020c00f91bd034e48a42cd809508a218e49c081e10cba00cc030819701f2455c19780cd011318fc4788c1718e6317444a8088819b14940a740618a260d7a00fc061051e007a030c0611939007e00f8a6d00c3007c066806101d600e404193b527660fd476785ef01f2110c30f84670e9e1ec449788b113621f3453440eb81d616dc33c813482a70f049e14061803e020c002861500c24ed49d9948b07ea08ec333806700e64ecc1fa81b11a7e074c27583d508d653bca6c9041204a3cdc121903c80c3020c066801f0072018401c80eb8b6e14ac09a406188d229842db861f000a10e48cc80eb000a4664019861f14820c3c1618705058e0184a5e8a56826b187c30040cd819a04d469f8c88826b03340a9801f0072186c2db80330e8a18fc47388eb191229d46148c9510a2204420d82c30622030c08182db026a09ac03e8beb079e0afa066c153003e00144a480cd00724ed49d980f9086229d4189845f112220443a281371852030c64a40cd82a6007c2db861b0e8a033453a8c29192a4edc18a80c312b1054e00f80830c2a054c69f93b503624ecc2e7948b07ea08ec33394bb00e60f54235958082a7054c2348c8882a700e42db861d086a29d4002894901d70c4c88940cd800a25246148a7518d60c54a8a401f81d6007c9848c7a803f03ac041801f019a03669848c80819b03ac04180cd0c3a144c2db80d90b6e1874289813f1a3224bc458863f0a4e4c24639413fa6123222075c083019a00cc289801f082a10d4075813f183e306c6098bff19861d6c3e6831b074a0b1c49582f729b904fe00f8c97019a00cc630830f082a0b1c64e40eb8106007c0758c210c3a144c2db8c2900b61802075c083019a00cc00f80eb18ca0e941ee89a7194103ae06680330c3a144c2db80eb01b3317429380d881d70c3c2db8415074a0b1c1ee8c95266a224a06cc60118d503368428687089a0f042f6815522aa0fdc19683fa8107033460e808301b20334075820f275203340a980eb81b21fa40198415019a036404180390c3603ac51e843506260cea075c0eb020b36941a440eb8c36282c21a830f1a66) (q (ReplayFast.packedGroup 6 0x10d44a8845d07462b743518ac2863300b418c878b15ad0c66472892519862b9200fcad9158e007c55e4315805a2a4a17ac02d15ad08060b78011005a2b7c0b7802d15ae46f40cb922901f205bc016861d065e2b72065d229021a46f41b880df085a032c1009176812705bc016801115be05bc016811101260bd407c823705b70b6c57242f582de00b430e82f515b22b1c26e8aaa85eb05bc0168314812705bc1d78011005a0dc406f8d570bda0bd404980f915ae0c563e68ae485eb05bc226825503ba45da09bcac315ca2b3c09b8ade859f184c3d191bd019248a431c84511cee043471f85b1251e3332034c10d242a01a40a641df805a05bc1678357042605bc0ef802d0a4e2aac257884d15790b6e5578ac3159e105c19441df8a4e077a167c52714fd05262988148836f00a438480bb04c502663e580988293028c07186f70d0a052438c80730b86160c08981b683632e4c3968b96825f175c097409981324f3a0a8d0c903610266051868f01320542166c4430876316a097c14d029e042c08680db025e145a151c8f1112a25445e142a18aea194214dc33708861e7c17a416f801605bc3e580a30d1e227c2ef85390986260c2738029029e01cc38485c31cfe049c131428781e248a48de810d02161bd40d3812f00ca0a1a0b7c00b01461a3c44f85df0a721a140a7807301c6036c06780650232069c103816f093239fc8b8428d886e11620dec4070379099e20f8390819706b406542418c5633b20efc01103bd08e6379911884530c64339421f884e090203ac1d300e908463358632841f074c1d741138666044a023c1d3008d00b60e9802c801f135c007402f83a600ba074c11b01d1082e187860e83b7087c4ab41c9a71a0844a7341818b6e3f4a005d309001505565a185b7168d013e0aa8c4880170724027818100162e243ee8a608393060400281c883af1204051868e8393028c3478d4526862f3a027c181009e31ca0c0c1810392075c0278c170fba29020ebc1810146001429c94211a8a4d0c5d741c980162d9c0c0c18105460d220d8c91b16b1041630f810483030604005804f171a10dc6ae8a688303013c00280a30d1e35149a18bd4825b09740968a4c82ab16dc6234147886e105c1a4899b041e222a092c5271719036605185390d0a479c0a3404f824a03640278228824b0364027800b11ca41bc5c48d9b14c1036609289b1024a036400588e520de4b6c5b3412581b2013c52040d981b21b14092412d8362295a092c04f000a28cc1ea852f014e16bca1041058872231a06cc04f020a0b6a027c04f01c21452027c00b009e0364092828d03910496005812d022a08140aa804f0c3a036409680f9000a30e40928c7a82ab013c11c4125a86a2094837924e81b3013c59a405b814252fa027c12d01f20554027805b0c4210dc1258833102604946b180d906cd04960aa805b0c4204b407c8437049620cc409905302be561c027877d1445036602d800b009e0554310812d01f210dc125906f111644dc419881320a654ac20c845f273616d4a818213000a103416782d3074602e40af8525298e049419b880701b253446ec4125a09e049202dc00b03ae013e0aa812d009e060431080f9086e092c837888b107220cc9cd85b52a06016c21b841908be44dc1d188132a56414c10980051ac60b3c0ed943512a20cdc1f9879f192a322c12e8c5c83b714945d980a10bb5060631080f9086e092c419881320a6057c9cd85b520de222ca9580b92a0614940028349030250d460e8baf04be46aa0c0c00503b62e8206cc5011a8a38d2027c0d9001605540278d331719013e0aa804f01b3002c5b3404f81b2002c102804f111a0d2206cc61d01b216d40c041db8142076c9a14155825a03e40aa8621086e092c837888b2732117c1878b12819b03349c6413f8a5a04fa096c00b113e082c096826705360b345304267940e0b34577412d841604b43e58556825b0a84105800b113e0b6c096800b062a4ea413389b0825b0c5409689b0862b00149d48b5c85b7002c50f42a18416227c1508a0f059b040494042a1a732002c44f89ff0a5618745748315086a4452105c00b113e082c150829b14c24ea42a542a1940e1484577420b8016227c150820b2b0e2902150c4e905410b1eac38a4c85430a849d4800b113e287a150c00b113e0a84501855115d10a8644f82a10d8a227c50742a1801627fc4228af885372d849d48a18851b221c639427386364d2c711426d8636528a0e4cb6103922e02133c8f1112a254412e8b5e84bf35149a1423980162e22107d06f124a1554a1141db9a8a1a3a0d8c3a50a110606005800501460b346a2934316a104b6473812d10261e220aac00b15ed04b64788895069103364079342809f204ca1a8b92801701fc005804f012b175c1e98094809f01fc2288639009e002c4e3804f00fe0014217800b025a522c0668dcc825b48a403f40eda582433a066c4510f46087412e916d1999025607887cb286d02260d7942e80ff013c03f80cd001601fc02780390c6e06c48d7860701120254295874f0ede132ca9d843f0a362fea066cd3f00710226027808900fe00e400587450c0e033430e815516290336027807f0072002c30380cd27522d3a044c00b00fe013c01c81b1043a18442a2863712da1bb426788e080ff03b4044807f0066) (ReplayFast.packedGroup 6 0x3224417879f1375032e065806703660ebc3e08201086e065429a831d0af20464aa7883320de204c445820f2ade4fb41158bf7188e02e41c28111075230ba107cb1f0e1a2c4a08cc11913a2052a0cac0cb03661f04033802f032908061d78b35159e200c61c41b7902617aa0d9c1b70196019c3e083af03a206cc100831d085e083c549855316cd08060db87c100ce032c1d7820103a208b430d8583005e2b5c54989f501ee03c4330874f0dfa2b0c29383a5063608bc32085b50a7208ca117c43511ca23c485f886d112a0d6426a838083672a1457b81b3005d080606583af03a206dc033861b0b061f04a8e820104960c7411783ab1aea018c4098197111a46f41c28b66845f1f0429a822f1525092e0178ad715ba21a4a1a4201950a2bdc144802e836f032c2c187c1040206dc2da85bb152614e44fa80f10467124447741b780ce032c0db420f863a0bea100c0cb0b0618ec47b8067036f06dc1d78acf03a207fc62c9441171107fe0cf822683a300cc5ba41b78f8229f4577802f075e06ce18e85f082e721cc43a87f311a21792092c2f113e9032e092853500ce1f040a4817301960f04227825d0cbe1da472a85ed0bf21e4c0db81b303fe13fc28180791e121c8c12f82a8836f499c734874d00f21a741ba40cb819610dc30d8233106a1fc405182050d0a126c864891b17862f740d28cc682a316dc5ee40cb8196028c2ef868519a205420b9c1250f8206dc05185df040a1a14668849b2192246c5de8bc9034a05cc71141b78f82019c0e841558a6a028435883d5054904963e08155036e0494100843700ce186c04c83a307aa2c0c119906f041e222c14e42338212092a107c8331026358c5d74201824a055412e80a30d0a026424d83d5041e08045e3420f9c462ef2100c8370fe6042428e41558b061f040ef8154834306843c941df8a72028c2ef86851306131421294770b8506861ce8e6907360f8c1fb840721c20ba20aac12500ce1f0405185df0d0a3344864891b0c36160c0d085b702aa30741728c8a8343120c5ea41258f8206840db812483a3032c5c441b78a72260c21281b6839b028c4c18685113e1c248f341258f82019c065861b0b062bdc79f8b93024a19044738813286a2dd41e6809883431f0403380cb00ce2e2457b8b8d16ce0b0c187826704d64d0c5ac40cb80660a1c19985f080cf019c065934d01c218ec13440c5818a3222065c067008e032c1c191751545032e98480670c76032c350868081974c24033863b0a72028ca1080cb02f61df434040cba61218ec9488087a6861a02033c0cb03ca021c033414b8e7a2aba08ccac315720a145574067834214d40708d8d0296019c08c41a18a6a0384476848b0ba644841bc806d12ee46aa06cc0d90eca4fea065c7c1010e032c03a8a93032b21e456b40cb810e0ebc2c187c1059e333431c8451237a48a4065938129920aec17d8ccb046626bc0c2c0751545021e2c187c1030a028c29c85df28223344864891b16b22f0c0d2808703a2227a0c2c583199a18e422891bd0e124e040d381e101b105ce0ca8cc682b301f447640e381c604140ac820f139a2dd20acc1050065051e46783f50dce03840b9410581c6006c08281471012079432b85bb0c360eac20a8158828f160c082833301c6006c0b781471b9e2bdc10a819d071e2cd43e98193063a072c594848f162611046ea826c828f041400d82b301c616ec6e7861b166a08b40c24105803604149a680e30b76186c4678413028e32240c2c3ab02b310d4463414788ee038a082c0e31b9e041459a8b4f05e6274a082c0e31b9e16ec1d58415020a2d3a071c16f075e2ae407181470fa6006c9a6816f075e160c5428213063a2abc1598a930326446c22081cb158620cc0d2831b1baa527a0a3c16f0036038c9a68ae5150a084c3ec831d155e21342578ac281c705bc1d78ab902de038c56741118f9649c432f87691caa1c1c94f8143202e01e2071c1110f96006c071816f063a2a4c2748aae822305bc567816f01c604445728a93028e2aba09bce7702b2180a088c16f003614d42c191490dfa0444568844326320d4c565411182de10d4572816f0036160c98c83532a39038e00d853501c6079408840e38036038c0b783af0a6a0ca40d040e382de2b94071812b82de2b3a071c0e30cc605bc55740e382de0ebc00d85350b06038c37b86f902964a7c485859b04aa06e40cb813680cf038429a85fb00ce053a088c01b0c3605bc82f86e701c22b945578acf05b6137406480f91b1a0d44282409381c61bdc0c2923e803705bc016801b15ad007e08494fc8037221c0b7802d1526007c2248883003e05bc0168111075e004400d84e50fa645fc8de846d13ea07341988781232645d4145401b82de00b400f81110c3a024c24981df07de1914426801a812704ac00fc31502de00b4567832d02de00b408883190022024c56a8aab06920c3c44988b10e5a2b4c16780c9003d024e0b7802d0632004410080930c922b82100c16f00220b3c10040938a4e186c0b7802d063219141f7801b0192024a196c31902de0ebc00894ed0196024a18cc31906290c7e0b78a92862b05bc18a431982de00440168111045a2b7c30d8acf06320c7c322852715ad0c660b78318863f23c444a831f12a2510453d43298f961094078431f91ce204ca1a88f1112a))) (q (ReplayFast.packedGroup 6 0xbc31e85bd013235bc5ee848b1fcd00be00787c108da0e8c01a930900224d340178b03154635d4414881f104a41bc0b1853500c607c403e814d029e03e406880dd03462d640cd83c8813300d4007930900224d3429a83af04522c0c551816300923e2c7e8818f05aa0b4c2a285c70c223fec7a686ed025213ec06e8577231a4fdc0a14049875e3ee431e8fbb1f06171c0c740358f8200bc024800f26122b7c02383af063a14d44268034805f003c017844b1aaa01243e08535062e2134021c31d006b04bc5f1402f806a003c404802f001e35540248ade806b4c24007c00f0092044c04180e500861f0404c815500220c7400784350706269401a83b481cb010c21a800f0092044c3e0809902aa004418e80e5070626941d5830f013e222c447906f103e052488d8972829318dc10b86e7119e0e1c0af83f50b7a35da021c0430f820124089809902aa004418e8535001e05241df871f0e3a009c0b9c6bb0919010e0248113001e020c0aa8043001e0b343e0809900220c741c18c59134a0ed4116831b0586084c6ba882510fa1e7c6444043801e1f04024811301320554008831d0706020c62c89a5008625cc10a8dc5018a20ca021c09902aa00440708535042e47f46c688cf07ea010c04041558f8202641f581491236028486486848293003c4d540998092003c64087c31941003e04c804902261f0400781d118920044513831d0dfa30e439e8bf6801f02643e0800f002222643b384f50b5a289c9c3831d0dfa1c1c1ff8431031a03640a4814b0e7a30740e18c02829310543e08011063a14d45498b6716fe2e4c187831b02ce15c4398872f0d5903665c48c5918f6070c567400f813201243e08adf001e32041d58c8f063a30841c2888b111a41bc409911b1aea2e5c0f28b468133012408980990f8207446248441144e1bf461c81092236075441b8c3f10ba05241a38bf6813302640aa87c101b205cc3b385ad144e1bf4383818d035605240d981b5223620cc40994350e7a30720dac73d162506ce5bf8b9316ce2bdc1d281b7286906ae2e787c103562dfc5c98af7295634f20d5d11b03aa20cc59e947b191505ce06c815500922e5c47f8c8f029205ca06cc09902aa01243e08c81144e1c1c0c68b89166a265c63d40998f82026407088cf07ea4e1c06c40998f4602640e6417398420c3c0b98c65032b18c4938417386aa308204cc5cf0c6a1d9c51393870132263438383f527aa076c11d84a303c102669c383f5035606d40f0823503ea02620aac0490f8222642b3944113ea03dc91491bd11c61d3c37e80f9032e246c6328bcb112e323c43987f306b1041e2dd81fe819b16dc6c2406782e63532024c04926120ebc024930900ce1f0406681070fb6518418e802f0a722b0c54987c10e3a1bf424483ee820f14e40834119833a2dfa083c0492612019c2c187c10232055422383bb020e00bc0ca86a50e3e1c74a1d869707c639a44828293014a0afa0cac1070232019c0ca8b58820f01240aa83bb088e0464066930900ce1f045428a931572041c0d986a50e3e00a438e8731287602cc35d85230f322b742da8d84836701249848aa2820f084c56b83ef12c6041c55741558232012498480670f8204bc5518155032b2c0c4018bb882ab16ec5bf8ae703fe2dd2097c3d10e3e1c7401386bb01450466024930900ce1f0442680330caa2a8c2dd8b0303fe2f0a066c04922ea14e4066863b0f82160c024884d2612019c08c8aa3025e05544018bb082ab16ec0ff8bb8825f16ec5a981ff16a10466426844b0f464c2431c89f501ee03c41599229237a11b415d83310f021c7c1ae8e3f0d3251f2066c04922ea019c58140cb937211b2051cc0d004e526c149800721b1021ea7391d70199020e0728c388093020c065806700920e0c017863b11da02943404083819618ec3e0806700920e0c01783b5075e0c742bc85bb070e4fb441488c527ce1cc404187c3189e07fc2f440838196019c1da804907060e1c2dd83af0c761f04017831d0af24fb441488c527ce1cc461c81ff0b8a3162024c7c101060f34728863b0196020c0f980cb070e020c1e680490f861f044d28087192a14d40aa40878196020c1e68067076a04646b14083819601243e187c1189e021c041812f12e614e4051898309ce504401486b9015a098c3a787631a8e31aa043c0490f86032c6278067076a0e1c4b885b70a7e05a441488c503ae1582024c7c100920f3472880cb00920f3404385350f820e1c0aac53f0b6e028c2ef93cf28221e64a10873109361d3c24081c129e1012604380cb009208141c34049819618ec3e08087187214d403383b5009225cc2db853f0ac61cc464483770d01021e0658067076a18ec3e08c73010e0f3428783870232358c16241199026239c41488c50c361f042db853f0c82149405193cf06de5082043c0cb00ce0ed431d87c11872021c1c385390146260ca0880290d72050cab28680810f084c30d85b70a7e50d40b488251052204c46288e719121584320879f2029020e065863b0a72028ca108d45010d012606580670106046431d87c1077a10bc34083bd00920552041c08302330ccc019408398720464041812f8a72028c09740838196175c0758c3900ce020c6444119819631cc03383b50c360e1c29f8195023226920cac5830f82077a08cc2130c16) (q (ReplayFast.packedGroup 6 0x3a606b87c107a2003c0748107830600e2074c2c301aa0c4420d80b1084e035c3e083b722b610c498083d11f7a160c0e580e90b76056c004800f022a12a47bc8f5b074e0462074c58303962a4c56180e9034a36da06bc0b10f823ef406b40ed9bf2205435a40d7975e035418880d7002a2d6206bc00917d5032e8c892cf047902c600780b10072035c3e080cb1605035e00780b10072177406a87c101da032e1e88182816302c43e080ca8163169c06a875901ae204c47380b10db22aba058c7c101621b7488c40ed9bd22eba06bd3971aea2aba059c0b30f310356004800f0056035422489a100120354076812901ae003c0158449141e041c01c8637113a295c91d8226820f003c004861d01ae218c2928d75104a2494023802b0f82160c0838a570776039c0a48d8514ea1cc42218d8281cf174c24588ef12b5035e02385bd028618440a440d58012003c50f8133106a41bc40f88e501ae03b40948047001e0024015861502861b6c29280d50072227452b83a70336070c0f781590291035600780090c2a050c01584270c3a160c0aa815f02ce08f40a480e701aa174c23a848b004639cc252956c82ab003c004802b0f82561452b83b71465050e00785b50b7a16ec0a480390a5e503424593a10e7e0a9c0a140ed8012003c2d3802a81af00240998833102641bc007802b0f82283c6ba943502520f4c0a485d701ae03b400c87db14661e6482b8309096d03b60078a69061a290206bc009026620cc409800f141e35d409494350292175c14c80b92ad2057c83788e50c3a055432080ed01ae17720aac525287105260078a6c81db002409988331026003c5078d7502520a6405c956902be41bc472861d01da1902094c00f13f503b62da8009001e00ac3e083d301ae00e41f58799001e0ccc3e081290ec228cc48a879b1a8a1a7c076874c81af003c004802b07a616d419987c10b0655c429780d720ae50e43a64133801e287c2a481091b1100de10e842d2702167c01b8540825f184ca6b40a38a56028a092cd9b01fe11042bd4117a0aa0a62074c21504e5028e2dd861b10c500260518009001e039698481f68147003c00480a30f8215b2051c0090f82028ca1e80a3001208443e080b58ed20eec2258e490b26460c83540a3801e00246aa8039016a1f0405181cb01ca1954004800f09ca045407f8f59033a0c942428a9681cb002407283d116b1028e004821106661f041e9817501ca03a4051871f181a1c5c2928707022e16d420141178f321e6c34f80ba81d30394004800f1aaa00e405a8175175e121458140e5816a00240ba800f0ab902d600480171aaa109ca4381cb0c3a003c01c844b22b602d4007811516b20c04aa6883301fe2b0c2208215063606946a0949f152d02d6004844b084e456c00b875903090026004800f03ee02d2033c0670071034608182c30622125c2f140678c362b3c62c8103087614ac2dd819f00cd02d600780b514c202d4004852b01d22b3c2978074816b003c00480b513f6287c03a83ab05fe446c520883320be204c6ba8a0e816b003c08a847c80b30f542ef80a70efa1e64106817b22ce129c1f280d70389002600487c107aa119402c944111c60f5405a81fb057902d607894910666141a02cc7c1009201640078a610f82003c00480590f5202d431e80390b6e0f542da8799014e2e243a781d30206003c01c861b2a9a20d44388837088231ec3e38c590afe23b449b831b071231cc40081d502660be408b8cc8816b177c0078a61001e04540818f7f01131b3447e89350f8d01663e08049001e045400483d50112003c01c800907aa1f042da87990e9e02d40538058816b003c05a40598f8216d43cc87650e9e415c3cd800f007216dc18980e51a8e31840a188ed0e0e016406840e58626003c01c861b16fe3cfc1d28e130132040c4768587111a35446a9879d171902260078039001e04543e085df0f321d3c04480b580c6351c50f4089801e022417780b481130e940818f7c8013003c3e080090032226451387670b9e1bf43e087990746003ca778b5901121cec5d24089801e105401d8a3280131f0400480498bbe3342004c0090092022407880d78cd614bc2ef90b28113003c08a8b59145203fc295852f1ed9012600780390c361f0402489f501ee1d3c37e8a33178614ac0818313074a384c46c80990c82222c2c587f88093003c01c808916b100260248009001e00e430d80d70f8203dc37e822d001e2c0c5ea85c114650376295867881af003c5ac8089045a28a42208aff273e2f1a044c00f14662f0c18980548093003c01c87c119a216d43e0866116b20a0c30d875c8013086c00780390f460ccc3e080490c7a16dc06e80f10c7203dc22882550cde035c74291a9011200249c28411085a53bc1458fd10e1e0b5c5d440dd9786003c06e94ef16b201545e740dda1aa0542068c43718ba18346014099882a5072024c00f00721f040248283013202d65bf840300c5026621d84fd16b1018e0078a568093086c0e987a3066603c431c89f508a2049412a866f01ae3a148d49229034e022400480b5270a4d7c2088609085a08c4a77828b1f6a3e1c19c81f906ba40fc79a903b0486407a01ac449257500be15d8608801f003c8ba800f26120ebc5dc800f109a003c01a930900224d345818aa302c60ebc11485350092) (ReplayFast.packedGroup 6 0x133c2688077001a01bc35c950b0e6501e6033800900c605bc00785ad01b101d6004800f020a3202033c00f00c600240718c8080bf017c0fb406380861fa4007804300be18e453087cb199a197c4fa86fd0e9e019a02fc4510c720ccc3d1800901a6002a027c1150f96013a02cc115009f3ddc0848b888087003c5308009030d00ee004905f001500ae409810e8023002400880190015009e0048da917262124630402580124d3400d400f90120024012800f0566006a007c025001e07da012c00f1aaa01d43e98009004a006c07181930a6a010a012c00f1aaa084403a87d3001200e432a80b5022a072c7bb8fad039e06740cf8b6b1b9e2bb2007c00909ca002a004c0270012003c012803312e5003e048802500122dd400783af07ae1a5479f8a1f00562e340f38b6704e22d62015c00f007600940488a1f00120c4c5ba83af07ae1a5479f8059009e2bdc21581790c2a00aa02cc00f004a0244250404f80760024007802501222dd41d783d70072186c34a8f3f079a287c3e080790c821bdc47388132a5602e49b58b58807702440128027171100ae02c823c804b0094295802a804b009401580270012020c1d786210f82044c6cd906f11ca143c01d838680570094013800f00550096031852b009e003c03183af0d2a0f5c01c87c1080616d4668802502760542012c00f009e018c1d783d700721a5401284030b6e322c66c8c1c804b018c295804f00c60ebc1e687c1004a0c8420185b500be02ec3cc4025801e013c03183af07ae00e41e686950c421f0404a83130fbe01f420185b50b6e307429793cf098613140468799004a1bf48ed409580c6009c02783af07ae1a54aa38402809f018c004800f0f82013c01c85dd144e1bf40468bf6809f018c29580950b06018c00480bd01960c4c6f88363187e0c1c05c8b1f080610b4097804e817b002405e8df117ee030c61f40bd804e00246198cd917dd02562c18063001202540278402812b018c04a86f7019602f46f840cb804e002461c409580c6002420185b7188e018c07f8009012a0c4c5fb890d00da2c7a04ac063004e00245f7848500da2c5a031c00f0f82034404a801900720ebc03184410d2a0f340a485b70fca1d3c71e4095812a003c01380d1075e0f5c01c86950292018c3108441049220d43f88cc714c2290418781ea812b003c06883af07ae00e434a81490a7e16dc0318621042a19041ad88e507d241bc464887f02ba091a031c197034a1b8c031408d8622049203cc61b16ce0adc0468f3e807716dc32040278ab60024013803300f1009e01d80090b4e2ae402380270eb22fda013c2cb001203443e083110586366c22080ff024a20dc37e885d06060a545dc83d1004e1c5a03cc00916e900ee01d8075907a0eba01dc009007602545fb875906c500ee048800916ea034404a800919b200ec03a8ab4807700ec213844b22b60b2c18881250dfa34042f680cb0f821ee43af800f0122045407f821100f203544da85250e29035603c82d881a300240078a4c812b005c01dc7ff0f82112ca2f800917ee002401d8091012a37a45754095801e355401c803b0012121458f403b801e002401d83af149900ee00787c10896517c004803b0ffe28da048c009006500ee0078d55007200ec30d83d300121f043ff8a05149616dc1918091149100ee1e98d55001e002412e8695012a29145028a171c4620cc4098d6300762922066c3bf0e8502c6333823a8147186c30f8ae08123177c11c83e4807714bc07340098076002405880910706011c82f8009001e00ec2ee80b101aa028c1da409181aa0244189800f007617740588009019a43540688386819b0354048803b01621f043fd8009076a0c4c3e1810719290246007803b0bba186c00c80b101aa024408b90d52a8e417c3258c72812302c400480d5076a02446398de5104a42fca4e8c88812302c400483b5001e00ec2ee861b0f82045c2218091070e50d406688250e6224942ef91d924c61e42048c03b0dee175c4768d9300420244204403b816200244d280e90076035c21a87c301aa0c44058800907060fbc04f8893116201b4361838681af00ec06a80e9016200241c18117018a05141c340c5808e01b629788ed0916174c23a84bd00da199c89089772871016605c80ec807703143e180e901620354004803b192a01641c3843505860c44081867503ce203440885b710ae42fc44883030a3a0e141d284f880b3002466c89730f8605ec2eb815318d60e94a1f80d7112100ee06287c301aa0c4407480b100120ccc3e0863b007625cc2958103023231ac1d2943f1122204409c868100fa0f5427580588233002405880e9007625cc345838701aa0c4400787c107d600e4068c5df030100ee06287c301aa0c4420d80e901620024199800f0f82049401d86fd07460e9463583eb00720b441c385b7080614942ef93cf27fe0f92062c0b101aa045c26d811708861e7c16180d50622106c07480b100121f0408c89730d1614ac0ad870526ee551c068885907d60fb40624119822e205c06a41178162002464441078a5a0304081811681d3035400480b1134a37a41da40d7902219d2058d451001202c402387c126022a8a058c0d720be02c206bc0b1084e035400787c101ae0edc7de83d1260203a45578c03074e041c1e88583033e072c08a81031eb9)))) (q (q (ReplayFast.packedGroup 6 0x204c6ba8b3480230014005804703a6003c00880250016003400780330012330c498889512fe2982008c0050016011c0e9800d0c3e003c01980090022038c46786e71b1a0fd400c8da9004e24c444a897f18ee020401e82dc8023110c30f8005001200442ee80191b52071a00cc009135100462dd80090e4e2982005c00d00120a3c005800f00660034008801913f60024071801b0666024c5428adf155e084c66193b9125224845614019a612002e0068009051e003c019800d002200ac005802d0012006401d8353003d00ee0078033001a0044015800b13f500660078033001a0044015800b003200340078033004e111449440278012330a00cc0111509002e0078033001a009c004816f0016177437b8019026a113434d401980321772013c00902de187c01d802701ba191201dc649141100ae2218333001200ac4fc8a7d0e0a330c00d8da3263224a429285b5102655a414c815f09b203d2018c1af0d9d00b6004801b13f500ae004816f14c1009e10984150886239447388f110262254ab4845f0536117200cca0f14da00240154011801a0024147800f12a600340078009002200640b7801b20be2b3c00fc663155d00662ee8018802300240718011007627ea008c01100190066002800900fe27dc33189f8802329843248a68801b0014008800f00660024006811b0032009c5a78dcf0bba007a013c11b000a011c004821f20be42dc01c80b90b7630a4188867a803f4ea461440198022003c01980050012006400f8005018a0042006c0050022011c007803306660024016800d004e084c6e78d75083a20940498ca118524ee43ec82c318d6387c96f4027804e00b40028011008e4d3453a402d800a00440078033001200b400cc019117e22344098d75169d00b600f80050022011c0e9800f001a009610b8535028d007e008800f006618740028c89193a10d400f4011804a00140088ae5001e00cc0028009001605bc2ee861b006210d420a802d001a165c189888d10262d3caa08e070532175429284de805b10542ee8333000a00240168597111a204c4b840318012002c0078005003223345f5402d800a00245378a11005700aca1a4011801e00cc012802d0012001400d8011150e2b644fe80a3027d00b600480050036003c019800b0bba186c3a2864511ce204c0068b4f083a00c2012c00f004a0014004905f00fe2b92012c00f00660014004801b002200e430d87450c8a23c444a8025082a165c53a4025801e254c00cc0051911003e00c8009001e05bc1d78b75004a013c016801900122bdc02cc2031ae90096007800902de0ebc00c8b75009e00b430f80190012003c3bc80251711013e00c800f00120c7a016c02d0033002424e80190012003c0b783af000a2b946278d2f1ae90066004849d0032009e0028b4e8033002424e8018803f10540134019801e00942208621001205bc1d7800519122b9462784150756007a007c00900320a3c007802d800a2e7a00cca1f001f00640074027801224f200cc44100121432007c00d00121272006ca75000b0034019804f001e0164189802d004e002400283af02de417c21a85dd0c36006457b8e590d2a3cfa02cc02d00120ebc0b78a1f009f002401683af02de017a013c00f086a00240168005075e05bc2ee861b0032013c18980270d2a2e3479f8b930362444c29f88e507c20f7c997404f801200b41d7816f143e221c534400f801e002401683af02de013a016c00d006600345ba8059001200b4071801b02de003400786210f960c748cd8ab9189221242d68c2e805b00340168059801a003c61c402d805a2dd2021c3f7016100b600482c6804f0024ac3400d8012010c01687cb03a60034199800f0f46009c10e8451199a1fa4a2081f713ea46f4383831d026d009e02c800d001e0024021822d086a268c4468893102622c46ba806315ee2d1c31085ad08c6009a02cc04303a6003c02c80750fd216b423180d880b31f2c004804303a6003c0fb805880c700241c78af68087010c00480630fd207dc0828ade80c7010c004800b01e25104471819900c600240b78a33054626c2031c0f10012002ca2088e30332003c5e7404380860024031816f003604143e5831d00dd018e3e58009022a3ddc0318103143d018e004805f8f961322021c00f001204ac021400d80ee002402f801b020a079429a80e100c61054033800d022218745cb884918c9019e00484351346224c458841500ce16b430e802680ef002402f801b0f960c7408281e502de018c037ca9302962b7c37e8a2680cf0eac20a80090c3a10d44d188c7111616f4837911b1721017e02f806700c6002403b800b00de2a4c036802c80df0024005862100de2abc36289fa80ef019c03184150012417c2ee84350c3601dc50f8b8d0a5a09d203bc61b001200b420a83332b0e04b44fd406f882a0eac1c783990d8e00e2033c3330012019c31a87670032004400586150f964e1c1fa88bd08c245dc0c881570add019e3e5803900c60024033800b00de0024297900102da0e3c250406f8012002c01682f5110e2a4a033c0630072417c30d84150012037421a8645222a2394478906f112a254422e83a300ce0c4c50f40678f961464124844f0ed249c40cb81a080c70024031801b00ce00343f48078801b1d9c31a821b0f46151487985c70b52) (q (ReplayFast.packedGroup 6 0x450c837888b075210cc22e81ed00c7105c05e803d0fde009a020c01b00b6004420a80a30636066c1d4843300ae01043d480e100c602d44d183991116178417e40e182be058c0b380bd0136184c231879501320a1401e40639266244400884150636066c1d4843300c620cc437888d048a0dfc17b828c80c7004420a831b03360ea4409886702420cfc135869301c202640318345111503861d480e129821d5439a4063a70e118c200809b070a4fbc01e89890179010602d8011082a028c18d83a908660854024810722860104419906f0132219c403888b051a018c0af816302ce02f404d861320e61e5439883410079006e051800f001a00541d4801a80c718b433f874f2b0a168c2da94aa8037003c189801a80af1f643e0805b0146066c3e580490c5a018c96982f900ad047e17f803c804704c41cb8022823322ec03440c7998624c444a83d9002a00c205fc049007a0034007803102061c1446b40bb8f96012203ac019002101c603a80bb018e01c203ac0c3017e01d208bc6d50cee1c2a058c3a9075602c2089c435088601a2088c313010d02461898090811b0594046410f8182030c589410986d200f2083c79f009101be069806e820b18dc14b825281ff003c07ac01102c6414a077c439067903b60989465004503a61d88327089a0874214800325124a1c3a08085056a32e2073c3cb0f31038e2f68d5681c316e41d5816719e90376765817d0571036631484dc800b00145a040d7800a0f1206ac0051739034e00293e881a3001486240cb800a2792062c005192502f60028b4a8177001453340b5800a1f12058c005185902be0028c5681470014634409d800a2b6a04dc005193502660028c9e812b00145b94093800a2e1a048c00518e1023e0028ab6811b00146224087800a30da041c005158102060028a8280ff0014571407b800a305203cc005166501de0028b4c80eb001459d4073800a2c72038c005141901be0028a3080d300146434067800a309a031c62d086e0ea40cd89d7223a0f6ca0940618dea524a02fc0af027a03ba02dc0052316321202cc41923ee4fba02ac3f5247901260028ca2806f003c002853b006e313464f8b4b00922e6c02a8005086e31340188c6906360694711883510e20dfc14a891b17cd0156002825d132e326a027c087123501263e582870be100de002853b006e01246268c9f1696328c6498c9b082a10e429a804f173650d4412802720de4d0c71880f9081e11c43e084f70e3d013e00283bd085e2f9c1de85350971012600280370a7631345a58ca3000a327c64d853f0f3e084c3128222808300146268031080a31a201bc53b000a175c5f3853919de072402d402d80e6170a012c00514e6004e00580390b9e00940028c85001600e42e78025005a1f2c0058039005a18d437f80130bfa007c23283a307aa006c01b402d801600e42e78041276a4ecca4583f50092185411d8667005a52ea024c013007a010e0028c932942328a020c013001600e40028b9b000a2e7402080050085011e0028b9a80874b6c837888b08f63092020c005173a1f041f58031007a3434445906f25b62e6a01ec005184900ee0028bac803f007c002884e806f00145ab4035a7820e1200fc00514be0c3c51f4013a612004c0a0801f005b0f54013c00517cd007e0058039003e004c09393b308024ed4a45842d0b9e52ec1734013801600e42e78013004b18bc2b94013801600e400f876f0ece114c093859f085a173c08a824f107600b41ea91fb0026009c0128461040e17b42d584b10655004e00580390026027403d402d800a002c01c883b04120834011808f178200b200fc00b00721aac08a800b0072167c127883b0b9e26349ce842d08c2173400f402d801a4fa40078005005900ce0028bcc80630014a3c402d80362e6a015c005170e3d2c6434027885a086c0bb816b003e18142a04025885a17bc2a681230699007e0bb816b04c1006e0028c4d18d2271404c401787aa1e6a005c0171246005c0a0801b002e4df40058b75023e30e200dc01726fa002c5264019800a026a00bc00b00220056002837280230014626400b8016050400280110016005418980171946006461282c3003618540818e110e9e1d6c634844d035e0f04018839b035201c4021401b800a00440058015002e0c4c6518019184a52846494019800a18943cf905f21aa324c64d853f293a3ac426388b707e2206200bc0050022002c00a8313086a0ccc3d1806122ae18e42288c93199a1f2c37e87bb078e00dc1618c24802b00142348c848023002c0a0800d800a29ca005d18b000a002c20a8a7317360c4c3138d31246e015441b8c6910ba1fcc0068ca3002200546124011800a52742ce8c93058238b2006c7c10091002e984800b001a417c0078533181e4cfc3e08d7f14c1003e0028c84801b002c5c48a61049a31ca005c0050016005c8c58ca2801700146428d1b1911002639893e6800b0024006828f000a002c023800d0c3e003c01980090022006c00f80e30a6a01a401286110032330c49488131aea190c2da8b47006a151428881bb0b360764020814e8033006400640258c3e002400c8da9198624a44098d751685007e0048059141d006e0058011001e0014023800d0012087c9a6847714e10046005800d0c3e003c019800900221de40048cc31252) (ReplayFast.packedGroup 6 0x65200ec01d03ee00bc00e800d002a004c0218000803b1f2c02880f70e1218e4078865f04fe0072017c0e50d6e254c3e98639043a1e8c30b802e80a3462c013404f83ba0aba016c71d005a12fa021c0430bbe013a021c0430746058402187a900fe0e8c3e586a300ae063c7c98f8f011201161d5801080875104007955b002202f4aad80d7086a00cc02380432ade0262021d11f0f8234a2014c055008d00160028537004d001629c85370a5e010c00280290037006c00640438a6e45d4007852f0a6e14e4006800522ea023406b8055000200f402394410085001600282cb00523f747ea87110e263f647eb86a70d061b4436588fb120e1b92020c05d015e0e9c04340058a6e00043e080290a5e14dc29c8045085a010403b800500c209ec04982ab00be0ae2002c5390a6e00a4022804100ee10a421683f70f8201bc8d980bd077e406404886e9010a170c36b80050e9a1dfc028948b1c0601d405381af00d101d600680d70316515403a4005aaca1e6c06b85d3000a5392028c3bf07ea0144128406985421302028c3f70dd20fe48c0839505c209e405b8022808b1f040348077008a024c1df8050812719ac336827b11021c2a028c06900ee1c3c022852f0f8214e403783ad089a1f0402891b301d20244042928907260942048c7930f32174c3a64077889a1f04297853900a21c5c37786f5077e033404287990976174c15f90e119c901162978069089a1f0429c80512916380c02287170dde1bd41df808509de1e6448184bb122e012a022ce0329161c3c050804480df1c1c23f40698a7200a429b80419d4e0032014c5390a6e003429780ab0082027c03487c100521c5c03786ef0dea0efc042879909761f9c15f804b09ee0b7c1718917089a045408e406f805201a43e0809f0a7214dca1e801e805314e429b800d00de016c014406f80d21f0404f85390a6e52dc03740698a7214dc2978041013e01a4049800d013a005406b8111012249c408980771ace0462049d445004d01de45d807680d3027c25a85390a6e025c006404180d21c4429b804080d314e429b800d062614e429b800d0a5e027c2928711003e01bc04886fd098e0904049844d00d21c1c31c847f23520182034c5370a72005438886fd001a46cc0898069293a18a43f9892d0f6a1d3c1df87990f2612ec2e9838b0e9902861df84ee813f14dc000409da612025e189800e811f002c01c408d8032004a029c92510ae0c1443e402fa37a03dc4fa922900a600ba011c44d0045020e22680ec804b1154012408187ee06f203dd3b7046d004e08d801280a7169402940798f9e064a039c25b04dd01c68c5807080bb02c402e40718c6a019e32f800080c7170c38c405d81060e940474057800a0204047816901390016002808d00e5015611f84550236006408a810100aa04447b24055886e0154080823f08aa046c08a83ab1ece034c1df800080ab4b9c04f404f8f963342019c033010e10640394033882a107403c40319c4a019a000c033000201fc013801907aa45d4007803100770c4c7e64033801a000403f802700664d0c1b283d501421a142ef8cef041a129c3444033801a000403f80270a72013a014c03b0065006e0798f49021e01c403d400180b6006c051800f008e00040068015002200a404c87e9009218a4007800d002a004420a80a3075210cc05f831302061c1422c80c711161f0485f946f00ad00a602a80490f9627d43a7802880ab1d6c014c31309e10006051805b001e0ea400d804700c6000404c8029017a0154024805d00220c6c451916280bb228c05183a9281e24ac4988871112a424414a8027070a025a02ac0a30132114407b89f511c61c243a7802700aa0624008805d012f498401e405d814610cc1d4830f1a76031429a8f090d59015601383a910de21c4409888f070a00f493080f48053009c014801d8a7202944d7814d0e3a1c7c08684f7003900a602e8171043a14e4052814d0e3a1c7c01482a523ae045c22880dc8003006c02380010c9a0044051805b001e1fa40248055007a0d841878dde80ab000408f80268003016c00780bd0832006c023806301460ea404b80550a9a06ec05a8027237a012438280bb01ce1dac35c80011f4e0df47e440e78a72123205dc637071a16cc2d5809b0b6a1e1c83c881c816b18dc15690c90b65025e31b810d1d79015600d804700b6018c04b859b130648a40248705001e028c1d48637004e095c05a8385007a0194082870f00a902d6314800f017a106405184331116223449288130f6a4fb43a7809b0b8e039c07f40978036011c02d800f017a084c03180b50092041c38280270236028c04b80bb0fee00747e090c9200e3cb45d38ff0817709f413c8109002102d607b89f50e0e07f4013809705020072031c05b0036011c05d87c10146003c1d48063013218943ad946707b603ba031c7c10146003c1d480630169047e06f89ae816b18a4051800f075202f420c83fc80c718a432687710021016e3ec804080af1fec062401b80ae006c020c655004d006e02b81d30036016c05183a9033601040318027023e0f2c93087e7066a210c1328f9a80c7028c02d83a9086601248a1906f111602d422c841900c502d602d80b501c30c3c01e40b580b6028c02480b503360ea411f81d308521a0413b83cb0fce022c5888f9a816b))) (q (ReplayFast.packedGroup 5 0x1b7436f817f289a014c3da88d704321d5c3a880fd00e5008e01e82c3082e03140248107017a084c6b18d3b056220941d186dd289a014a00fc007007a008c0068113001e007400a80211a1a222c42b888d003e000ca05803100da02f2011c00700060c2c29a80230f821a0438e871f077e1a9437989470e9250ea011c00f000e00f43318048800f0074001830b06f600b400680c901ae001c37780ad0dea003c04280bd00220eac0b1802720a60efc025829f105201f41ce881f03d1001e0028003005a00344c98023000e036c175804d007e018c25f4023805a0034001837b089a008c0df81b90262240c032859b016e0bac17684d307ee1c64385866b0eda1aeca2b8290804700b4006844d0046042c06782590bf202a2011c02d001a113400180c906f600744c9802f004600dc311839d0742101c04088db05d21c7c920878f0af900de8f98719123e01ac6ce4023805e00b4006832b00461a1c80e40238d0e008a017c02d001a000c4c983bf0e3e00bc3c18037057a022c0114037a3e60294261402fa726020a016c02d000a046c37b8003089a430c883402d801e000c1bd801d000a01441df8313005a0084817402d8a520312010c04501ad007600e80030bae03ac4c9808f017a003401080b9018221dc06240218226007400185d701d600544c9808f006602f40068011001e00b406286f7005e2234409822502be0082017c0030bae03ac006809d01f6117a016c1e30091007600189930bae03ac04780bd001a0274024803d05863894a2140098c4a10e48319338800700e4006801d109a000c9dc82c9035a00da001c039001a2134007809b003a00bc03f80bd27de20a4462802d0442000c0048098805b00e4006801d005e02f403f884d001e026c0b28011031e0eac01680268073046c4268028803b003401e884d003a02f420f809b0586002c0248107001e0c3c00780bd0426110c22693b90c521c1401c807f27de016441283a300a500e61648036803b002c024805112a601ec9dc800f01f203643e0801c805f01ec08580df1aae0dc42f6804e805b0efc7c44029802a0044007802900fe0eac000800d00a20efc01d40298002005404d80110016044c00a800d002602f4019809d286a204c4468027001e117c3e083eb007200a43989564805314fca1a8829118a05a42b28481000a38ea00ec4e7000a26bc052814d1cfe00b2005c071003a00a400580570002115402180e300cd002e005802909ca003a014c001005e002c06892d1001d002e006800100e2007422a80430072002c014807e805f01c400e802f00af000400780d1099a537c03c402f803a011c01e8001061e) (q (ReplayFast.packedGroup 3 0x5403f802900020efc35180110f321d3c08d8115020600ac7b380550005004608d85d300510026000811b0052175c00b8749002600241ea8799286e025c04280b30dde006a004c0050e3d000e0e980410756000c04a40078002000ea20884d000e003c0708113003a007c06b800f000e000c4c98049019600f404c80c5082e1894010845f29d2002444580bd0eae1d4449280c900a2353c3d9800d077e004438080c3075600d437087ed11f6361c7f040218092000c4c980990c4a001c01e82c3001e105c00f80c502260074083844d0f82008c06480511a9e00341df802100223434061820b1116223401a892510a2) (ReplayFast.packedGroup 2 0x18005000e194c00040078bb20002001c7d70003009c0018001077e1a8c00540038002000c0248007008e003424e87c1000a009c1df898302e625f2001c05b004e001c0078019001200cc00187cb0f82035404b845f111641bc96d80468013003c00c811b004a01fc02a8007008d000e003811b0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39813 : (runProg 6 (evenMask 217) (s39813,get4 s39813 0) p39813).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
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
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6107 := (m.poolC false [6, 10] [60] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 27] [12] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 27] [60] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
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
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  intro h16 h20 h23 h39 h46 h62 h80 h87 h88 h100 h103 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u100 Z2671 100) 120) 124)
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s39813 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3359,(R (R Z7467 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z606,(R Z4752 u20 20),Z606,Z606⟩,⟨(R u93 Z1490 93),Z5448,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2323 109),(R (R Z6321 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z3594,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z925,Z4915,Z925,Z925⟩,⟨Z1712,(R (R Z5741 u62 62) u126 126),Z1712,Z1712⟩,⟨Z2522,(R Z6476 u88 88),Z2522,Z2522⟩⟩,⟨⟨(R u39 Z309 39),Z3799,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R u23 Z1167 23),(R Z5079 u20 20),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z1973,Z6038,Z1973,Z1973⟩,⟨(R u23 Z2802 23),Z6648,(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨Z501,Z4210,Z501,Z501⟩,⟨Z1382,Z5259,Z1382,Z1382⟩,⟨Z2188,Z6178,Z2188,Z2188⟩,⟨(R u124 Z3082 124),(R (R Z7173 u16 16) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3437,(R Z7509 u88 88),(R u65 Z32 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4783,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1526 u62 62),(R (R Z5497 u62 62) u126 126),(R Z1526 u62 62),(R Z1526 u62 62)⟩,⟨(R u45 Z2386 45),(R (R Z6348 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z184,Z3642,Z184,Z184⟩,⟨Z972,(R Z4947 u20 20),Z972,Z972⟩,⟨(R u100 Z1799 100),(R (R Z5862 u62 62) u126 126),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2558 113),Z6524,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z357,Z3868,Z357,Z357⟩,⟨(R u29 Z1266 29),Z5126,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u39 Z2002 39),Z6074,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u49 Z2895 49),Z6708,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z525,(R Z4280 u20 20),Z525,Z525⟩,⟨Z1412,(R Z5314 u20 20),Z1412,Z1412⟩,⟨Z2224,Z6216,Z2224,Z2224⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7300 u16 16) u80 80),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3491,(R (R Z7677 u88 88) u116 116),(R u65 Z65 65)⟩,⟨Z741,(R (R Z4811 u62 62) u126 126),Z741,Z741⟩,⟨(R u29 (R u23 Z1567 23) 29),Z5624,(R u29 (R u23 Z1567 23) 29),(R u29 (R u23 Z1567 23) 29)⟩,⟨(R (R Z2457 u16 16) u46 46),Z6408,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩⟩,⟨⟨Z262,Z3707,Z262,Z262⟩,⟨Z1042,Z4997,Z1042,Z1042⟩,⟨(R (R u100 Z1868 100) u116 116),Z5960,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R u113 Z2617 113),Z6562,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z386,(R Z3986 u20 20),Z386,Z386⟩,⟨Z1329,Z5173,Z1329,Z1329⟩,⟨(R u45 Z2089 45),Z6107,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u124 Z2976 124),(R Z6889 u88 88),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z556,(R (R Z4462 u62 62) u126 126),Z556,Z556⟩,⟨(R u124 Z1449 124),(R Z5358 u20 20),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R (R Z2266 u36 36) u60 60),Z6260,(R (R Z2266 u36 36) u60 60),(R (R Z2266 u36 36) u60 60)⟩,⟨Z3264,(R (R Z7407 u16 16) u80 80),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3543,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4857 u62 62) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1631 u16 16),(R (R Z5691 u62 62) u126 126),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u49 Z2496 49),Z6440,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z288,Z3741,Z288,Z288⟩,⟨Z1138,Z5046,Z1138,Z1138⟩,⟨Z1937,Z5996,Z1937,Z1937⟩,⟨Z2753,Z6595,Z2753,Z2753⟩⟩,⟨⟨Z460,Z4080,Z460,Z460⟩,⟨Z1355,Z5211,Z1355,Z1355⟩,⟨(R Z2158 u46 46),Z6140,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u124 Z3028 124),Z7067,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z579,(R (R Z4687 u62 62) u126 126),Z579,Z579⟩,⟨(R u29 Z1472 29),(R Z5403 u20 20),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2304 45),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3318,(R (R (R Z7438 u16 16) u80 80) u116 116),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3373,(R (R (R Z7477 u16 16) u80 80) u116 116),(R u65 Z20 65)⟩,⟨(R Z614 u80 80),Z4759,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1495 93),Z5457,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2328 109),(R (R (R Z6326 u16 16) u80 80) u116 116),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z172,Z3613,Z172,Z172⟩,⟨Z929,Z4922,Z929,Z929⟩,⟨(R Z1736 u36 36),(R (R Z5752 u62 62) u126 126),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2526 49),(R Z6486 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u39 (R u23 Z320 23) 39),Z3813,(R u39 (R u23 Z320 23) 39),(R u39 (R u23 Z320 23) 39)⟩,⟨(R u23 Z1172 23),Z5091,(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨(R u39 Z1978 39),Z6050,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u120 Z2818 120),(R Z6658 u116 116),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z505,Z4232,Z505,Z505⟩,⟨Z1386,(R (R Z5266 u62 62) u126 126),Z1386,Z1386⟩,⟨Z2197,Z6190,Z2197,Z2197⟩,⟨(R u124 Z3090 124),(R (R Z7191 u16 16) u80 80),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3454,Z7527,(R u1 Z37 1)⟩,⟨(R (R Z694 u16 16) u46 46),(R Z4788 u20 20),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u93 Z1531 93),(R (R Z5508 u62 62) u126 126),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6362,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨Z188,Z3651,Z188,Z188⟩,⟨(R Z985 u87 87),Z4955,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u100 Z1845 100),Z5890,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u49 Z2577 49),Z6536,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z365,Z3882,Z365,Z365⟩,⟨(R u93 Z1286 93),(R (R Z5136 u62 62) u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z2034 39),Z6082,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u113 Z2933 113),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z541,(R (R (R Z4305 u20 20) u62 62) u126 126),Z541,Z541⟩,⟨Z1419,(R Z5320 u20 20),Z1419,Z1419⟩,⟨Z2236,Z6228,Z2236,Z2236⟩,⟨Z3211,(R (R Z7304 u16 16) u80 80),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3498,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z747 u16 16),Z4829,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1582 93),(R (R Z5641 u62 62) u126 126),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2466,Z6416,Z2466,Z2466⟩⟩,⟨⟨Z268,Z3716,Z268,Z268⟩,⟨(R Z1091 u87 87),Z5005,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u45 Z1879 45),(R (R Z5970 u16 16) u80 80),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R (R (R Z2651 u20 20) u36 36) u56 56),Z6572,(R (R (R Z2651 u20 20) u36 36) u56 56),(R (R (R Z2651 u20 20) u36 36) u56 56)⟩⟩,⟨⟨(R Z402 u88 88),Z3992,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1341,Z5182,Z1341,Z1341⟩,⟨(R u109 Z2116 109),Z6114,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2988 124),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z560,Z4487,Z560,Z560⟩,⟨Z1453,(R Z5366 u20 20),Z1453,Z1453⟩,⟨Z2272,Z6276,Z2272,Z2272⟩,⟨(R (R Z3288 u56 56) u62 62),(R (R Z7419 u16 16) u80 80),(R (R Z3288 u56 56) u62 62),(R (R Z3288 u56 56) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3566,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4874 u62 62) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1655 u80 80),(R (R Z5700 u62 62) u126 126),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2505 49),(R Z6452 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z292,Z3760,Z292,Z292⟩,⟨(R Z1143 u88 88),Z5058,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1946 u46 46),Z6010,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R (R Z2758 u56 56) u62 62),(R Z6606 u116 116),(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩,⟨⟨Z478,(R (R Z4116 u62 62) u126 126),Z478,Z478⟩,⟨Z1359,Z5221,Z1359,Z1359⟩,⟨Z2170,(R Z6148 u116 116),Z2170,Z2170⟩,⟨(R u124 Z3032 124),(R (R Z7072 u16 16) u80 80),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4703 u62 62) u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1476 29),(R Z5411 u20 20),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2310 45),(R (R Z6308 u16 16) u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3324,(R (R Z7446 u16 16) u80 80),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3395,(R (R Z7486 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z618,Z4767,Z618,Z618⟩,⟨(R u93 Z1499 93),Z5463,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2360 109),(R (R Z6334 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u100 Z176 100),Z3617,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z933,Z4931,Z933,Z933⟩,⟨(R u100 Z1752 100),Z5806,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u49 Z2530 49),Z6496,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z348 u103 103),Z3843,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u23 Z1204 23),Z5097,(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨(R u39 Z1987 39),Z6058,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u120 Z2874 120),(R Z6672 u116 116),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z509,(R (R Z4248 u62 62) u126 126),Z509,Z509⟩,⟨Z1396,Z5292,Z1396,Z1396⟩,⟨Z2204,Z6198,Z2204,Z2204⟩,⟨(R u124 (R Z3099 u116 116) 124),(R (R Z7200 u16 16) u80 80),(R u124 (R Z3099 u116 116) 124),(R u124 (R Z3099 u116 116) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3460,(R (R Z7637 u88 88) u116 116),(R u1 Z41 1)⟩,⟨Z716,(R Z4794 u20 20),Z716,Z716⟩,⟨Z1553,Z5597,Z1553,Z1553⟩,⟨(R u109 Z2411 109),(R Z6378 u116 116),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3677,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1018,Z4965,Z1018,Z1018⟩,⟨(R u100 Z1851 100),Z5910,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u49 Z2589 49),(R Z6546 u116 116),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z374 u16 16),Z3886,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1304,Z5142,Z1304,Z1304⟩,⟨(R u100 Z2069 100),Z6090,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2946,(R (R Z6792 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z545,(R Z4309 u20 20),Z545,Z545⟩,⟨Z1441,(R Z5340 u20 20),Z1441,Z1441⟩,⟨Z2240,Z6242,Z2240,Z2240⟩,⟨Z3234,Z7352,Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z88,Z3528,Z88,Z88⟩,⟨(R Z771 u80 80),Z4838,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1595 93),Z5654,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2485 u80 80),Z6424,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z277,Z3722,Z277,Z277⟩,⟨Z1106,Z5011,Z1106,Z1106⟩,⟨(R u109 Z1906 109),Z5980,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2682 49),(R Z6579 u116 116),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z429,Z4023,Z429,Z429⟩,⟨Z1345,(R Z5195 u20 20),Z1345,Z1345⟩,⟨Z2136,Z6125,Z2136,Z2136⟩,⟨Z3011,(R (R Z6944 u16 16) u80 80),Z3011,Z3011⟩⟩,⟨⟨Z564,Z4535,Z564,Z564⟩,⟨(R u124 Z1457 124),(R Z5372 u20 20),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u124 Z2280 124),Z6284,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u120 Z3298 120),(R (R (R Z7426 u16 16) u80 80) u88 88),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3575,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z905 u20 20),(R (R Z4892 u62 62) u126 126),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5720,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2509 113),(R Z6460 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z296,Z3764,Z296,Z296⟩,⟨(R Z1147 u88 88),Z5064,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1961,Z6020,Z1961,Z1961⟩,⟨Z2770,Z6620,Z2770,Z2770⟩⟩,⟨⟨Z491,Z4132,Z491,Z491⟩,⟨Z1364,Z5241,Z1364,Z1364⟩,⟨Z2178,Z6156,Z2178,Z2178⟩,⟨Z3037,(R (R (R Z7076 u16 16) u80 80) u116 116),Z3037,Z3037⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4732 u62 62) u126 126),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1480 29),Z5434,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u109 Z2315 109),(R (R Z6312 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3333,(R (R Z7457 u16 16) u80 80),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3403,(R Z7501 u88 88),(R u65 Z28 65)⟩,⟨(R u45 (R u29 Z638 29) 45),Z4773,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1503 29),Z5480,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2382,(R (R Z6342 u16 16) u80 80),Z2382,Z2382⟩⟩,⟨⟨(R u100 Z180 100),Z3633,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u23 Z954 23),(R Z4941 u20 20),(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z1763,Z5842,Z1763,Z1763⟩,⟨(R u113 Z2554 113),Z6508,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z352 u87 87) u103 103),Z3850,(R (R Z352 u87 87) u103 103),(R (R Z352 u87 87) u103 103)⟩,⟨Z1254,Z5118,Z1254,Z1254⟩,⟨(R u39 Z1996 39),Z6066,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u120 (R (R Z2889 u88 88) u116 116) 120),Z6688,(R u120 (R (R Z2889 u88 88) u116 116) 120),(R u120 (R (R Z2889 u88 88) u116 116) 120)⟩⟩,⟨⟨Z515,(R Z4264 u20 20),Z515,Z515⟩,⟨Z1408,Z5302,Z1408,Z1408⟩,⟨Z2210,Z6206,Z2210,Z2210⟩,⟨(R u124 (R Z3103 u116 116) 124),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u124 (R Z3103 u116 116) 124),(R u124 (R Z3103 u116 116) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3465,(R Z7641 u88 88),(R u1 Z45 1)⟩,⟨(R Z720 u80 80),Z4802,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1557 29),(R (R Z5606 u62 62) u126 126),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2424 109),Z6390,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z247,Z3683,Z247,Z247⟩,⟨(R (R Z1038 u88 88) u116 116),(R (R Z4989 u62 62) u126 126),(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R u100 Z1859 100),Z5942,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u113 Z2613 113),Z6554,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3976,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1321,Z5158,Z1321,Z1321⟩,⟨(R u120 (R u100 Z2075 100) 120),Z6100,(R u120 (R u100 Z2075 100) 120),(R u120 (R u100 Z2075 100) 120)⟩,⟨(R (R Z2969 u60 60) u62 62),(R Z6842 u116 116),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨Z550,Z4334,Z550,Z550⟩,⟨Z1445,(R (R (R Z5350 u20 20) u62 62) u126 126),Z1445,Z1445⟩,⟨Z2246,Z6252,Z2246,Z2246⟩,⟨Z3259,(R (R Z7403 u16 16) u80 80),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3538,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z776,Z4848,Z776,Z776⟩,⟨(R Z1627 u16 16),(R (R Z5661 u62 62) u126 126),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2491 49),Z6432,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z284,Z3735,Z284,Z284⟩,⟨Z1114,Z5028,Z1114,Z1114⟩,⟨Z1925,Z5988,Z1925,Z1925⟩,⟨(R u113 Z2720 113),Z6586,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4044 u62 62) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1350,(R (R (R Z5206 u20 20) u62 62) u126 126),Z1350,Z1350⟩,⟨Z2151,Z6132,Z2151,Z2151⟩,⟨Z3017,(R (R Z7053 u16 16) u80 80),Z3017,Z3017⟩⟩,⟨⟨Z569,(R (R Z4615 u62 62) u126 126),Z569,Z569⟩,⟨(R u29 Z1468 29),(R Z5397 u20 20),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u124 (R u100 Z2285 100) 124),(R (R Z6295 u16 16) u80 80),(R u124 (R u100 Z2285 100) 124),(R u124 (R u100 Z2285 100) 124)⟩,⟨(R u124 (R u120 Z3308 120) 124),(R (R (R Z7430 u16 16) u80 80) u88 88),(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3581,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z921,Z4908,Z921,Z921⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5733,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2515 113),(R Z6468 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z300,Z3793,Z300,Z300⟩,⟨(R u23 Z1155 23),Z5072,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1968,Z6030,Z1968,Z1968⟩,⟨Z2779,Z6636,Z2779,Z2779⟩⟩,⟨⟨Z497,(R (R Z4184 u62 62) u126 126),Z497,Z497⟩,⟨Z1375,Z5247,Z1375,Z1375⟩,⟨Z2184,Z6168,Z2184,Z2184⟩,⟨Z3044,(R Z7107 u88 88),Z3044,Z3044⟩⟩,⟨⟨Z599,Z4740,Z599,Z599⟩,⟨(R u93 Z1486 93),Z5442,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2319 109),(R (R Z6316 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3341,(R (R (R Z7462 u16 16) u80 80) u116 116),Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3361,(R (R Z7472 u16 16) u80 80),(R u1 Z8 1)⟩,⟨Z607,Z4753,Z607,Z607⟩,⟨(R u93 Z1491 93),(R (R Z5452 u62 62) u126 126),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2324 109),(R (R Z6322 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z3595,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z926,Z4916,Z926,Z926⟩,⟨Z1730,Z5742,Z1730,Z1730⟩,⟨(R u49 Z2523 49),(R Z6478 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u39 (R u23 Z310 23) 39),Z3800,(R u39 (R u23 Z310 23) 39),(R u39 (R u23 Z310 23) 39)⟩,⟨(R u23 Z1169 23),(R (R (R Z5086 u20 20) u62 62) u126 126),(R u23 Z1169 23),(R u23 Z1169 23)⟩,⟨Z1974,Z6040,Z1974,Z1974⟩,⟨(R u23 Z2805 23),Z6652,(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨Z502,Z4212,Z502,Z502⟩,⟨Z1383,Z5261,Z1383,Z1383⟩,⟨Z2189,Z6182,Z2189,Z2189⟩,⟨(R u124 Z3084 124),(R (R Z7188 u16 16) u80 80),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3439,(R Z7510 u88 88),(R u65 Z34 65)⟩,⟨Z671,(R Z4784 u20 20),Z671,Z671⟩,⟨(R u93 Z1527 93),Z5498,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6350,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨(R u100 Z185 100),Z3644,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z982,(R (R (R Z4950 u20 20) u62 62) u126 126),Z982,Z982⟩,⟨(R u100 Z1800 100),(R (R Z5868 u62 62) u126 126),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R Z2574 u116 116),Z6528,(R Z2574 u116 116),(R Z2574 u116 116)⟩⟩,⟨⟨Z359,Z3875,Z359,Z359⟩,⟨(R u29 Z1267 29),Z5127,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u39 Z2003 39),Z6076,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u113 Z2921 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z528,(R Z4289 u20 20),Z528,Z528⟩,⟨Z1413,(R Z5315 u20 20),Z1413,Z1413⟩,⟨Z2225,Z6218,Z2225,Z2225⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R (R Z7301 u16 16) u80 80) u116 116),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3493,(R Z7735 u116 116),(R u65 Z66 65)⟩,⟨Z742,Z4812,Z742,Z742⟩,⟨(R u29 (R u23 Z1568 23) 29),Z5632,(R u29 (R u23 Z1568 23) 29),(R u29 (R u23 Z1568 23) 29)⟩,⟨(R (R Z2458 u16 16) u46 46),Z6410,(R (R Z2458 u16 16) u46 46),(R (R Z2458 u16 16) u46 46)⟩⟩,⟨⟨Z263,Z3708,Z263,Z263⟩,⟨(R u29 (R u23 Z1044 23) 29),(R (R Z5000 u62 62) u126 126),(R u29 (R u23 Z1044 23) 29),(R u29 (R u23 Z1044 23) 29)⟩,⟨(R (R u100 Z1869 100) u116 116),Z5962,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨(R Z2626 u116 116),Z6564,(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨Z392,(R Z3988 u20 20),Z392,Z392⟩,⟨Z1330,(R (R Z5176 u62 62) u126 126),Z1330,Z1330⟩,⟨(R u45 Z2095 45),Z6108,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2982,(R (R Z6902 u16 16) u80 80),Z2982,Z2982⟩⟩,⟨⟨Z557,(R (R Z4463 u62 62) u126 126),Z557,Z557⟩,⟨Z1450,(R (R (R Z5361 u20 20) u62 62) u126 126),Z1450,Z1450⟩,⟨(R (R Z2268 u36 36) u60 60),Z6264,(R (R Z2268 u36 36) u60 60),(R (R Z2268 u36 36) u60 60)⟩,⟨Z3274,(R (R Z7409 u16 16) u80 80),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3547,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4858,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1632 u16 16),Z5692,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u49 Z2497 49),Z6442,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z289,Z3756,Z289,Z289⟩,⟨Z1139,(R (R Z5049 u62 62) u126 126),Z1139,Z1139⟩,⟨Z1940,Z6000,Z1940,Z1940⟩,⟨(R (R Z2755 u56 56) u62 62),Z6596,(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨Z471,(R (R Z4113 u62 62) u126 126),Z471,Z471⟩,⟨Z1356,Z5215,Z1356,Z1356⟩,⟨(R Z2159 u46 46),Z6142,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u124 Z3029 124),(R (R Z7068 u16 16) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z580,(R (R Z4688 u62 62) u126 126),Z580,Z580⟩,⟨(R u29 Z1473 29),(R (R (R Z5406 u20 20) u62 62) u126 126),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2305 45),(R (R (R Z6303 u16 16) u80 80) u88 88),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3319,(R (R Z7442 u16 16) u80 80),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3375,(R (R (R Z7478 u16 16) u80 80) u116 116),(R u65 Z21 65)⟩,⟨Z615,Z4761,Z615,Z615⟩,⟨(R u93 Z1496 93),Z5458,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2356 109),(R (R (R Z6328 u16 16) u80 80) u116 116),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z173,Z3614,Z173,Z173⟩,⟨Z930,Z4926,Z930,Z930⟩,⟨(R u100 Z1749 100),(R (R Z5800 u62 62) u126 126),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u49 Z2527 49),(R Z6488 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z328,Z3816,Z328,Z328⟩,⟨(R u23 Z1173 23),Z5093,(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨(R u39 Z1980 39),Z6052,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R (R Z2839 u87 87) u103 103),(R Z6660 u116 116),(R (R Z2839 u87 87) u103 103),(R (R Z2839 u87 87) u103 103)⟩⟩,⟨⟨Z506,Z4235,Z506,Z506⟩,⟨Z1391,Z5267,Z1391,Z1391⟩,⟨Z2198,Z6192,Z2198,Z2198⟩,⟨(R u124 Z3091 124),(R (R Z7194 u16 16) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3455,(R Z7553 u116 116),(R u1 Z38 1)⟩,⟨(R (R Z695 u16 16) u46 46),(R Z4790 u20 20),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u93 Z1532 93),Z5589,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6366,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3671,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z986,Z4957,Z986,Z986⟩,⟨(R u100 Z1846 100),(R (R Z5894 u16 16) u80 80),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u49 Z2578 49),Z6538,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z366,Z3883,Z366,Z366⟩,⟨(R u93 Z1287 93),Z5137,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z2039 39),Z6084,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u113 Z2934 113),(R (R Z6785 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z542,(R (R (R Z4306 u20 20) u62 62) u126 126),Z542,Z542⟩,⟨Z1425,(R Z5321 u20 20),Z1425,Z1425⟩,⟨Z2237,(R (R Z6235 u16 16) u80 80),Z2237,Z2237⟩,⟨Z3216,(R (R Z7305 u16 16) u80 80),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3505,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z748 u16 16),Z4831,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1583 93),Z5642,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2478,Z6418,Z2478,Z2478⟩⟩,⟨⟨Z270,Z3718,Z270,Z270⟩,⟨Z1095,Z5006,Z1095,Z1095⟩,⟨(R u45 Z1880 45),(R (R Z5972 u16 16) u80 80),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R (R (R Z2652 u20 20) u36 36) u60 60),Z6574,(R (R (R Z2652 u20 20) u36 36) u60 60),(R (R (R Z2652 u20 20) u36 36) u60 60)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4006,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1342,(R (R Z5185 u62 62) u126 126),Z1342,Z1342⟩,⟨(R u109 Z2121 109),Z6118,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2992,(R (R Z6935 u16 16) u80 80),Z2992,Z2992⟩⟩,⟨⟨Z561,(R (R Z4506 u62 62) u126 126),Z561,Z561⟩,⟨(R u124 Z1454 124),(R Z5367 u20 20),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u124 (R u100 Z2276 100) 124),Z6278,(R u124 (R u100 Z2276 100) 124),(R u124 (R u100 Z2276 100) 124)⟩,⟨(R u124 (R u120 Z3295 120) 124),(R (R Z7421 u16 16) u80 80),(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3570,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z883,Z4875,Z883,Z883⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5707 u62 62) u126 126),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2506 113),(R Z6454 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z293,Z3761,Z293,Z293⟩,⟨(R Z1144 u88 88),Z5060,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1948 u46 46),Z6012,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R Z2760 u56 56) u62 62),(R Z6608 u116 116),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨Z486,(R Z4126 u20 20),Z486,Z486⟩,⟨Z1360,Z5235,Z1360,Z1360⟩,⟨Z2175,Z6150,Z2175,Z2175⟩,⟨(R u124 Z3033 124),(R (R Z7073 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4704 u62 62) u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1477 29),(R (R (R Z5417 u20 20) u62 62) u126 126),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R u45 Z2312 45) u46 46),(R (R Z6309 u16 16) u80 80),(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨Z3325,(R (R Z7451 u16 16) u80 80),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3397,(R (R Z7487 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R u45 (R u29 Z628 29) 45),(R Z4768 u20 20),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1500,Z5474,Z1500,Z1500⟩,⟨(R u109 Z2362 109),(R (R Z6336 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u100 Z177 100),Z3618,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z934,(R (R Z4935 u62 62) u126 126),Z934,Z934⟩,⟨(R u100 Z1753 100),(R (R Z5809 u62 62) u126 126),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2531 49),Z6498,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z349 u87 87) u103 103),Z3845,(R (R Z349 u87 87) u103 103),(R (R Z349 u87 87) u103 103)⟩,⟨(R u23 Z1209 23),(R (R Z5100 u62 62) u126 126),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨(R u39 Z1989 39),Z6060,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u120 Z2880 120),Z6674,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z510,Z4252,Z510,Z510⟩,⟨Z1402,(R (R Z5296 u62 62) u126 126),Z1402,Z1402⟩,⟨Z2205,Z6200,Z2205,Z2205⟩,⟨(R u124 (R Z3100 u116 116) 124),(R (R Z7201 u16 16) u80 80),(R u124 (R Z3100 u116 116) 124),(R u124 (R Z3100 u116 116) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3462,(R Z7638 u88 88),(R u1 Z42 1)⟩,⟨Z717,(R (R (R Z4797 u20 20) u62 62) u126 126),Z717,Z717⟩,⟨(R u29 Z1554 29),Z5599,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2412 109),Z6382,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3679,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1029,Z4980,Z1029,Z1029⟩,⟨(R u100 Z1853 100),Z5915,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u49 Z2590 49),(R Z6548 u116 116),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3888,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1307,Z5143,Z1307,Z1307⟩,⟨(R u120 Z2070 120),Z6092,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z2956,(R Z6818 u88 88),Z2956,Z2956⟩⟩,⟨⟨Z546,Z4318,Z546,Z546⟩,⟨Z1442,(R Z5343 u20 20),Z1442,Z1442⟩,⟨Z2241,Z6244,Z2241,Z2241⟩,⟨Z3235,Z7362,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3531,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z772 u80 80),Z4840,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1604 u87 87),Z5656,(R Z1604 u87 87),(R Z1604 u87 87)⟩,⟨(R Z2486 u80 80),(R Z6426 u116 116),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z281,Z3724,Z281,Z281⟩,⟨Z1107,Z5022,Z1107,Z1107⟩,⟨(R u109 Z1917 109),(R Z5982 u88 88),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2705,(R Z6580 u116 116),Z2705,Z2705⟩⟩,⟨⟨(R u65 Z434 65),Z4028,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1347,(R Z5196 u20 20),Z1347,Z1347⟩,⟨Z2138,Z6127,Z2138,Z2138⟩,⟨Z3012,(R (R Z6945 u16 16) u80 80),Z3012,Z3012⟩⟩,⟨⟨Z565,(R (R Z4546 u62 62) u126 126),Z565,Z565⟩,⟨(R u124 Z1458 124),(R Z5383 u20 20),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u124 (R u100 Z2282 100) 124),Z6288,(R u124 (R u100 Z2282 100) 124),(R u124 (R u100 Z2282 100) 124)⟩,⟨(R u120 Z3299 120),(R (R (R Z7427 u16 16) u80 80) u88 88),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3577,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z906 u20 20),(R (R Z4896 u62 62) u126 126),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5723 u62 62) u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2511 113),(R Z6462 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z297,Z3765,Z297,Z297⟩,⟨(R u23 Z1149 23),Z5066,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1962,Z6022,Z1962,Z1962⟩,⟨(R u120 Z2772 120),Z6624,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z492,Z4156,Z492,Z492⟩,⟨Z1368,Z5242,Z1368,Z1368⟩,⟨Z2179,Z6158,Z2179,Z2179⟩,⟨Z3038,(R (R Z7077 u16 16) u80 80),Z3038,Z3038⟩⟩,⟨⟨Z593,Z4734,Z593,Z593⟩,⟨(R u29 Z1483 29),Z5436,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2316 109),(R (R Z6313 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3335,(R (R Z7459 u16 16) u80 80),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3432,(R Z7502 u88 88),(R u65 Z29 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4775,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1505 29),Z5488,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2383 45),(R (R Z6343 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z181,Z3635,Z181,Z181⟩,⟨(R Z960 u20 20),(R Z4943 u20 20),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1765,(R (R Z5845 u62 62) u126 126),Z1765,Z1765⟩,⟨(R u113 Z2555 113),(R Z6512 u116 116),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z353,Z3854,Z353,Z353⟩,⟨(R u29 Z1255 29),Z5120,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z1998 39),Z6068,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u120 (R Z2890 u88 88) 120),Z6692,(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨Z518,(R Z4268 u20 20),Z518,Z518⟩,⟨Z1409,(R (R Z5305 u62 62) u126 126),Z1409,Z1409⟩,⟨Z2211,Z6208,Z2211,Z2211⟩,⟨(R u124 (R Z3104 u116 116) 124),(R (R Z7296 u16 16) u80 80),(R u124 (R Z3104 u116 116) 124),(R u124 (R Z3104 u116 116) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3467,(R Z7653 u88 88),(R u65 Z62 65)⟩,⟨(R Z721 u80 80),Z4804,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 (R u23 Z1564 23) 29),Z5607,(R u29 (R u23 Z1564 23) 29),(R u29 (R u23 Z1564 23) 29)⟩,⟨Z2435,Z6394,Z2435,Z2435⟩⟩,⟨⟨Z256,Z3684,Z256,Z256⟩,⟨(R Z1039 u116 116),Z4990,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u100 Z1862 100),Z5946,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u113 Z2614 113),Z6556,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3980,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1323,Z5160,Z1323,Z1323⟩,⟨(R u120 Z2076 120),Z6102,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R Z2970 u60 60),(R Z6850 u116 116),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z551,Z4336,Z551,Z551⟩,⟨(R u124 Z1446 124),(R Z5351 u20 20),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2249,Z6254,Z2249,Z2249⟩,⟨Z3260,(R (R Z7404 u16 16) u80 80),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3539,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4850,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1628,Z5662,Z1628,Z1628⟩,⟨(R u49 Z2492 49),Z6434,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z285,Z3737,Z285,Z285⟩,⟨Z1116,Z5037,Z1116,Z1116⟩,⟨Z1930,Z5990,Z1930,Z1930⟩,⟨Z2731,Z6588,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z447 65),(R Z4060 u20 20),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1351,(R Z5207 u20 20),Z1351,Z1351⟩,⟨Z2152,Z6134,Z2152,Z2152⟩,⟨Z3018,(R Z7056 u88 88),Z3018,Z3018⟩⟩,⟨⟨Z573,(R (R Z4616 u62 62) u126 126),Z573,Z573⟩,⟨(R u29 Z1469 29),(R Z5398 u20 20),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u100 Z2286 100),(R (R Z6298 u16 16) u80 80),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R u124 Z3309 124),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨Z139,Z3585,Z139,Z139⟩,⟨Z922,Z4909,Z922,Z922⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5736 u62 62) u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2517 113),(R (R Z6470 u88 88) u116 116),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u23 Z303 23),Z3794,(R u23 Z303 23),(R u23 Z303 23)⟩,⟨(R u23 Z1158 23),(R Z5073 u20 20),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z1969,Z6032,Z1969,Z1969⟩,⟨(R Z2785 u126 126),Z6638,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z498,(R Z4192 u20 20),Z498,Z498⟩,⟨Z1377,Z5249,Z1377,Z1377⟩,⟨Z2185,Z6170,Z2185,Z2185⟩,⟨Z3051,(R Z7113 u88 88),Z3051,Z3051⟩⟩,⟨⟨Z600,(R (R Z4749 u62 62) u126 126),Z600,Z600⟩,⟨(R u93 Z1487 93),Z5443,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2320 109),(R (R Z6317 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3351,(R (R Z7463 u16 16) u80 80),Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3366,(R (R Z7473 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R Z612 u80 80),Z4755,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1492 93),Z5453,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2325 109),(R (R Z6323 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),Z3596,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z927,(R (R Z4919 u62 62) u126 126),Z927,Z927⟩,⟨(R Z1733 u36 36),(R (R Z5745 u62 62) u126 126),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2524 49),(R Z6482 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u23 Z314 23),Z3803,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R u23 Z1170 23),(R Z5087 u20 20),(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨Z1975,(R (R Z6042 u16 16) u80 80),Z1975,Z1975⟩,⟨(R u39 (R u23 Z2807 23) 39),(R Z6654 u116 116),(R u39 (R u23 Z2807 23) 39),(R u39 (R u23 Z2807 23) 39)⟩⟩,⟨⟨Z503,Z4219,Z503,Z503⟩,⟨Z1384,Z5262,Z1384,Z1384⟩,⟨Z2191,Z6184,Z2191,Z2191⟩,⟨(R u124 Z3085 124),(R (R Z7189 u16 16) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨Z35,Z3451,(R Z7511 u88 88),Z35⟩,⟨(R Z692 u16 16),(R Z4786 u20 20),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1528 93),(R (R Z5501 u62 62) u126 126),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2394 45),(R Z6354 u88 88),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u100 Z186 100),Z3647,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R Z983 u87 87),(R Z4951 u20 20),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u100 Z1801 100),Z5883,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨Z2575,Z6532,Z2575,Z2575⟩⟩,⟨⟨Z360,Z3880,Z360,Z360⟩,⟨Z1278,Z5129,Z1278,Z1278⟩,⟨Z2030,(R Z6078 u116 116),Z2030,Z2030⟩,⟨(R u113 Z2927 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z531,(R Z4292 u20 20),Z531,Z531⟩,⟨Z1414,(R Z5316 u20 20),Z1414,Z1414⟩,⟨Z2231,Z6220,Z2231,Z2231⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7302 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3495,(R Z7748 u116 116),(R u65 Z67 65)⟩,⟨(R Z745 u16 16),Z4826,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1569 29),Z5633,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2459 u16 16) u46 46),Z6412,(R (R Z2459 u16 16) u46 46),(R (R Z2459 u16 16) u46 46)⟩⟩,⟨⟨Z264,Z3710,Z264,Z264⟩,⟨(R u93 Z1076 93),Z5001,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R u100 Z1870 100) u116 116),Z5964,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨(R (R (R Z2649 u36 36) u56 56) u60 60),Z6568,(R (R (R Z2649 u36 36) u56 56) u60 60),(R (R (R Z2649 u36 36) u56 56) u60 60)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3990,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1335,Z5177,Z1335,Z1335⟩,⟨(R u109 Z2110 109),(R (R Z6110 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2986 124),(R (R Z6917 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z558,(R (R Z4464 u62 62) u126 126),Z558,Z558⟩,⟨Z1451,(R Z5362 u20 20),Z1451,Z1451⟩,⟨(R u100 Z2270 100),Z6268,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R (R (R Z3285 u56 56) u60 60) u62 62),(R (R Z7410 u16 16) u80 80),(R (R (R Z3285 u56 56) u60 60) u62 62),(R (R (R Z3285 u56 56) u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3559,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4869,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5696 u62 62) u126 126),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2499 49),Z6444,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z290,Z3758,Z290,Z290⟩,⟨Z1140,(R (R Z5056 u62 62) u126 126),Z1140,Z1140⟩,⟨Z1943,Z6004,Z1943,Z1943⟩,⟨(R (R Z2756 u56 56) u62 62),Z6600,(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z472,(R (R Z4114 u62 62) u126 126),Z472,Z472⟩,⟨Z1357,Z5216,Z1357,Z1357⟩,⟨(R Z2161 u46 46),Z6144,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u124 Z3030 124),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z581,(R (R Z4701 u62 62) u126 126),Z581,Z581⟩,⟨(R u29 Z1474 29),(R Z5407 u20 20),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2306 45),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3320,(R (R Z7444 u16 16) u80 80),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3392,(R (R Z7481 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R Z616 u80 80),Z4763,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1497 93),Z5459,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2357 109),(R (R Z6330 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u100 Z174 100),Z3615,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z931,Z4928,Z931,Z931⟩,⟨(R u100 Z1750 100),Z5801,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u49 Z2528 49),(R Z6492 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z331,Z3823,Z331,Z331⟩,⟨(R u23 Z1174 23),Z5095,(R u23 Z1174 23),(R u23 Z1174 23)⟩,⟨(R u39 Z1983 39),(R Z6054 u88 88),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u120 Z2868 120),(R Z6664 u116 116),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z507,(R (R Z4246 u62 62) u126 126),Z507,Z507⟩,⟨Z1394,(R (R Z5283 u62 62) u126 126),Z1394,Z1394⟩,⟨Z2199,Z6194,Z2199,Z2199⟩,⟨(R u124 Z3094 124),(R (R Z7195 u16 16) u80 80),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3456,Z7562,(R u1 Z39 1)⟩,⟨Z714,(R Z4792 u20 20),Z714,Z714⟩,⟨(R u93 Z1534 93),Z5593,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2398 45),Z6368,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z218,Z3672,Z218,Z218⟩,⟨(R Z988 u87 87),Z4960,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u100 Z1848 100),Z5902,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2579 49),Z6542,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z369,Z3884,Z369,Z369⟩,⟨(R u93 Z1292 93),Z5139,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2045,Z6086,Z2045,Z2045⟩,⟨(R u113 Z2939 113),(R (R Z6789 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z543,(R (R (R Z4307 u20 20) u62 62) u126 126),Z543,Z543⟩,⟨(R (R Z1437 u20 20) u60 60),(R Z5322 u20 20),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2238,(R (R Z6236 u16 16) u80 80),Z2238,Z2238⟩,⟨Z3219,(R (R Z7306 u16 16) u80 80),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3506,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z750,(R (R Z4836 u62 62) u126 126),Z750,Z750⟩,⟨(R u93 Z1591 93),(R (R Z5645 u62 62) u126 126),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2482,Z6420,Z2482,Z2482⟩⟩,⟨⟨Z275,Z3719,Z275,Z275⟩,⟨Z1096,Z5007,Z1096,Z1096⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5974,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60),Z6576,(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60),(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4008,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1343,Z5186,Z1343,Z1343⟩,⟨(R u109 Z2122 109),Z6120,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2997 u126 126),(R (R Z6938 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z562,(R (R Z4507 u62 62) u126 126),Z562,Z562⟩,⟨(R u124 Z1455 124),(R Z5368 u20 20),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u100 Z2277 100),Z6280,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u124 Z3296 124),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3572,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z900,(R (R Z4887 u62 62) u126 126),Z900,Z900⟩,⟨(R (R Z1657 u80 80) u88 88),Z5718,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2507 113),(R Z6456 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z294,Z3762,Z294,Z294⟩,⟨(R Z1145 u88 88),Z5061,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1954,Z6016,Z1954,Z1954⟩,⟨(R u120 Z2763 120),Z6614,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z488,(R Z4128 u20 20),Z488,Z488⟩,⟨Z1362,Z5236,Z1362,Z1362⟩,⟨Z2176,Z6152,Z2176,Z2176⟩,⟨(R u124 Z3034 124),(R (R Z7074 u16 16) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z589,(R (R Z4730 u62 62) u126 126),Z589,Z589⟩,⟨(R u29 Z1478 29),Z5431,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 Z2313 109),(R (R Z6310 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3326,(R (R Z7452 u16 16) u80 80),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3399,Z7492,(R u65 Z26 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4769,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1501 29),Z5476,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2364 109),(R (R Z6340 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z178,Z3619,Z178,Z178⟩,⟨Z936,Z4936,Z936,Z936⟩,⟨Z1755,(R (R Z5816 u62 62) u126 126),Z1755,Z1755⟩,⟨(R u49 Z2532 49),Z6500,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z350 u87 87) u103 103),Z3847,(R (R Z350 u87 87) u103 103),(R (R Z350 u87 87) u103 103)⟩,⟨Z1215,Z5101,Z1215,Z1215⟩,⟨(R u39 Z1990 39),Z6062,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u120 (R Z2887 u116 116) 120),Z6676,(R u120 (R Z2887 u116 116) 120),(R u120 (R Z2887 u116 116) 120)⟩⟩,⟨⟨Z511,(R Z4254 u20 20),Z511,Z511⟩,⟨Z1406,Z5297,Z1406,Z1406⟩,⟨Z2206,Z6202,Z2206,Z2206⟩,⟨(R u124 Z3101 124),(R Z7203 u88 88),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3463,(R Z7639 u88 88),(R u1 Z43 1)⟩,⟨(R Z718 u80 80),(R Z4798 u20 20),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 (R u23 Z1555 23) 29),Z5602,(R u29 (R u23 Z1555 23) 29),(R u29 (R u23 Z1555 23) 29)⟩,⟨(R u109 Z2420 109),Z6383,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3680,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1036 u88 88),Z4982,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u100 Z1855 100),Z5935,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u49 Z2591 49),Z6550,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z376,Z3889,Z376,Z376⟩,⟨Z1309,(R (R Z5146 u62 62) u126 126),Z1309,Z1309⟩,⟨(R u120 Z2072 120),Z6094,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R (R Z2967 u60 60) u62 62),(R Z6822 u88 88),(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨Z547,Z4326,Z547,Z547⟩,⟨(R u124 Z1443 124),(R Z5345 u20 20),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2242,(R Z6246 u88 88),Z2242,Z2242⟩,⟨Z3237,(R (R (R Z7399 u16 16) u80 80) u88 88),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3533,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z773 u80 80),Z4842,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1606,Z5657,Z1606,Z1606⟩,⟨(R Z2487 u80 80),(R Z6428 u116 116),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z282,Z3729,Z282,Z282⟩,⟨Z1108,Z5023,Z1108,Z1108⟩,⟨(R Z1920 u103 103),(R Z5984 u88 88),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2708 113),Z6582,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4042 u62 62) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1348,(R Z5199 u20 20),Z1348,Z1348⟩,⟨Z2144,Z6128,Z2144,Z2144⟩,⟨Z3015,(R Z6971 u88 88),Z3015,Z3015⟩⟩,⟨⟨Z567,(R (R Z4547 u62 62) u126 126),Z567,Z567⟩,⟨(R u124 Z1459 124),(R (R (R Z5388 u20 20) u62 62) u126 126),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u100 Z2283 100),Z6291,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3300,(R (R (R (R Z7428 u16 16) u80 80) u88 88) u116 116),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3578,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z907 u20 20),(R (R Z4903 u62 62) u126 126),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5724,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2512 113),(R Z6464 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z298,Z3767,Z298,Z298⟩,⟨(R u23 Z1152 23),Z5067,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1963,Z6024,Z1963,Z1963⟩,⟨(R u120 Z2773 120),Z6628,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z495,(R (R Z4182 u62 62) u126 126),Z495,Z495⟩,⟨Z1369,(R (R Z5245 u62 62) u126 126),Z1369,Z1369⟩,⟨Z2182,Z6162,Z2182,Z2182⟩,⟨Z3042,(R (R Z7080 u16 16) u80 80),Z3042,Z3042⟩⟩,⟨⟨Z594,(R Z4735 u20 20),Z594,Z594⟩,⟨(R u93 Z1484 93),Z5437,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2317 109),(R (R Z6314 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3337,(R (R Z7460 u16 16) u80 80),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3433,(R Z7503 u88 88),(R u65 Z30 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4777,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1506 29),(R (R Z5492 u62 62) u126 126),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z6344 u16 16) u80 80),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨(R u100 Z182 100),Z3639,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z970,(R Z4945 u20 20),Z970,Z970⟩,⟨(R u39 Z1783 39),(R (R Z5852 u62 62) u126 126),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2556 113),Z6516,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z354,Z3861,Z354,Z354⟩,⟨(R u29 Z1260 29),Z5122,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u39 Z1999 39),Z6070,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u120 (R (R Z2891 u88 88) u116 116) 120),Z6696,(R u120 (R (R Z2891 u88 88) u116 116) 120),(R u120 (R (R Z2891 u88 88) u116 116) 120)⟩⟩,⟨⟨Z519,(R Z4272 u20 20),Z519,Z519⟩,⟨Z1410,Z5306,Z1410,Z1410⟩,⟨Z2212,(R Z6210 u116 116),Z2212,Z2212⟩,⟨Z3105,(R (R Z7298 u16 16) u80 80),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3488,(R Z7659 u88 88),(R u65 Z63 65)⟩,⟨Z722,Z4806,Z722,Z722⟩,⟨(R u29 Z1565 29),Z5618,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2452,(R Z6402 u88 88),Z2452,Z2452⟩⟩,⟨⟨Z260,Z3686,Z260,Z260⟩,⟨(R (R Z1040 u88 88) u116 116),Z4993,(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R (R u100 Z1865 100) u116 116),Z5954,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨(R u113 Z2615 113),Z6558,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z380,Z3982,Z380,Z380⟩,⟨Z1327,(R (R Z5163 u62 62) u126 126),Z1327,Z1327⟩,⟨Z2083,Z6104,Z2083,Z2083⟩,⟨(R (R Z2972 u60 60) u62 62),(R Z6863 u116 116),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨Z554,(R (R Z4362 u62 62) u126 126),Z554,Z554⟩,⟨Z1447,(R Z5352 u20 20),Z1447,Z1447⟩,⟨Z2255,Z6256,Z2255,Z2255⟩,⟨Z3261,(R (R (R Z7405 u16 16) u80 80) u116 116),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3540,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4852,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1629 u16 16),(R (R Z5678 u62 62) u126 126),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u49 Z2493 49),Z6436,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z286,Z3738,Z286,Z286⟩,⟨Z1119,(R (R Z5040 u62 62) u126 126),Z1119,Z1119⟩,⟨Z1931,Z5992,Z1931,Z1931⟩,⟨Z2734,Z6590,Z2734,Z2734⟩⟩,⟨⟨Z455,Z4076,Z455,Z455⟩,⟨Z1353,Z5209,Z1353,Z1353⟩,⟨Z2156,Z6136,Z2156,Z2156⟩,⟨(R Z3023 u60 60),Z7057,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z574,(R (R Z4667 u62 62) u126 126),Z574,Z574⟩,⟨(R u29 Z1470 29),(R (R (R Z5401 u20 20) u62 62) u126 126),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u124 Z2287 124),(R (R Z6300 u16 16) u80 80),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u120 Z3310 120),(R (R (R Z7433 u16 16) u80 80) u88 88),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨Z141,Z3589,Z141,Z141⟩,⟨Z923,Z4910,Z923,Z923⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5737,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2519 113),(R (R Z6472 u88 88) u116 116),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u23 Z306 23),Z3795,(R u23 Z306 23),(R u23 Z306 23)⟩,⟨(R u23 Z1160 23),(R Z5075 u20 20),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1971,Z6034,Z1971,Z1971⟩,⟨Z2787,Z6640,Z2787,Z2787⟩⟩,⟨⟨Z499,Z4194,Z499,Z499⟩,⟨Z1380,Z5251,Z1380,Z1380⟩,⟨Z2186,Z6172,Z2186,Z2186⟩,⟨(R u124 Z3079 124),Z7121,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z601,Z4750,Z601,Z601⟩,⟨(R u93 Z1488 93),Z5445,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2321 109),(R (R Z6318 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3352,(R (R Z7464 u16 16) u80 80),Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3368,(R (R (R Z7475 u16 16) u80 80) u116 116),(R u65 Z19 65)⟩,⟨(R Z613 u80 80),Z4757,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1493 93),Z5455,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2326 109),(R (R Z6324 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z3602,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z928,Z4920,Z928,Z928⟩,⟨(R Z1735 u36 36),Z5746,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2525 49),(R Z6484 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u23 Z317 23),Z3811,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R u23 Z1171 23),Z5089,(R u23 Z1171 23),(R u23 Z1171 23)⟩,⟨Z1976,Z6046,Z1976,Z1976⟩,⟨(R u120 Z2815 120),(R Z6656 u116 116),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z504,Z4227,Z504,Z504⟩,⟨Z1385,Z5263,Z1385,Z1385⟩,⟨Z2193,(R Z6186 u88 88),Z2193,Z2193⟩,⟨(R u124 Z3088 124),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3452,Z7518,(R u1 Z36 1)⟩,⟨(R (R Z693 u16 16) u46 46),(R Z4787 u20 20),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u93 Z1529 93),Z5502,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2395 45),Z6358,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u100 Z187 100),Z3649,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R Z984 u87 87),Z4953,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R Z1817 u103 103),Z5886,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2576 49),Z6534,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z363,Z3881,Z363,Z363⟩,⟨(R u93 Z1281 93),Z5132,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z2032 39),(R Z6080 u116 116),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u113 Z2928 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z539,(R Z4293 u20 20),Z539,Z539⟩,⟨Z1416,(R Z5318 u20 20),Z1416,Z1416⟩,⟨Z2235,Z6224,Z2235,Z2235⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7303 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3496,(R Z7776 u116 116),(R u65 Z68 65)⟩,⟨(R Z746 u16 16),Z4827,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1580 93),(R (R Z5636 u62 62) u126 126),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2461 u16 16) u46 46),Z6414,(R (R Z2461 u16 16) u46 46),(R (R Z2461 u16 16) u46 46)⟩⟩,⟨⟨Z267,Z3715,Z267,Z267⟩,⟨(R u93 Z1077 93),Z5003,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5968,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6570,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R Z401 u80 80),Z3991,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1336,(R (R Z5181 u62 62) u126 126),Z1336,Z1336⟩,⟨(R u109 Z2115 109),(R (R Z6112 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z2987 124),(R (R Z6932 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z559,Z4470,Z559,Z559⟩,⟨(R u124 Z1452 124),(R Z5364 u20 20),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u124 Z2271 124),(R Z6272 u116 116),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R (R (R Z3286 u56 56) u60 60) u62 62),(R (R (R Z7411 u16 16) u80 80) u88 88),(R (R (R Z3286 u56 56) u60 60) u62 62),(R (R (R Z3286 u56 56) u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3564,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4871,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1654 u88 88),Z5697,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2502 49),Z6448,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z291,Z3759,Z291,Z291⟩,⟨(R Z1142 u88 88),(R Z5057 u20 20),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1945 u46 46),(R Z6008 u116 116),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2757 u56 56),Z6604,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z475,(R (R Z4115 u62 62) u126 126),Z475,Z475⟩,⟨Z1358,(R (R Z5220 u62 62) u126 126),Z1358,Z1358⟩,⟨Z2166,(R Z6146 u116 116),Z2166,Z2166⟩,⟨(R u124 Z3031 124),(R (R Z7071 u16 16) u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z585,(R (R Z4702 u62 62) u126 126),Z585,Z585⟩,⟨(R u29 Z1475 29),(R (R (R Z5410 u20 20) u62 62) u126 126),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2309 45),(R (R Z6306 u16 16) u80 80),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3323,(R (R Z7445 u16 16) u80 80),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3393,(R (R Z7484 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R Z617 u80 80),(R (R Z4766 u62 62) u126 126),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1498 93),(R (R Z5462 u62 62) u126 126),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2359 109),(R (R Z6332 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z175,Z3616,Z175,Z175⟩,⟨Z932,Z4930,Z932,Z932⟩,⟨(R u100 Z1751 100),(R (R Z5805 u62 62) u126 126),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u49 Z2529 49),Z6494,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z347 u87 87),Z3830,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u23 Z1203 23),Z5096,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨(R u39 Z1984 39),(R Z6056 u88 88),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u120 Z2869 120),(R Z6668 u116 116),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z508,(R (R Z4247 u62 62) u126 126),Z508,Z508⟩,⟨Z1395,Z5284,Z1395,Z1395⟩,⟨Z2203,Z6196,Z2203,Z2203⟩,⟨(R u124 Z3097 124),(R (R (R Z7196 u16 16) u80 80) u116 116),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3458,(R Z7635 u88 88),(R u1 Z40 1)⟩,⟨Z715,(R Z4793 u20 20),Z715,Z715⟩,⟨(R Z1552 u126 126),(R (R Z5596 u62 62) u126 126),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2409 109),Z6374,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3675,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1017,(R (R Z4964 u62 62) u126 126),Z1017,Z1017⟩,⟨(R u100 Z1849 100),(R Z5907 u88 88),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u49 Z2587 49),Z6544,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z372,Z3885,Z372,Z372⟩,⟨(R u93 Z1293 93),Z5141,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u120 (R u100 Z2068 100) 120),Z6088,(R u120 (R u100 Z2068 100) 120),(R u120 (R u100 Z2068 100) 120)⟩,⟨Z2942,(R (R Z6791 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z544,(R (R (R Z4308 u20 20) u62 62) u126 126),Z544,Z544⟩,⟨Z1440,(R (R (R Z5325 u20 20) u62 62) u126 126),Z1440,Z1440⟩,⟨Z2239,Z6238,Z2239,Z2239⟩,⟨Z3232,(R Z7308 u88 88),Z3232,Z3232⟩⟩⟩,⟨⟨⟨Z87,Z3527,Z87,Z87⟩,⟨Z767,Z4837,Z767,Z767⟩,⟨(R u93 Z1592 93),(R (R Z5652 u62 62) u126 126),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2484 u80 80),Z6422,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z276,Z3721,Z276,Z276⟩,⟨Z1098,(R (R Z5010 u62 62) u126 126),Z1098,Z1098⟩,⟨(R u109 Z1905 109),Z5978,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60),(R Z6578 u116 116),(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60),(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4016,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1344,(R (R Z5192 u62 62) u126 126),Z1344,Z1344⟩,⟨Z2133,(R Z6122 u88 88),Z2133,Z2133⟩,⟨Z2999,(R (R Z6941 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z563,Z4532,Z563,Z563⟩,⟨Z1456,(R (R (R Z5371 u20 20) u62 62) u126 126),Z1456,Z1456⟩,⟨(R u124 Z2278 124),Z6282,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z3297 124),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3574,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z901,Z4888,Z901,Z901⟩,⟨(R (R Z1658 u80 80) u88 88),Z5719,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2508 113),(R Z6458 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z295,Z3763,Z295,Z295⟩,⟨Z1146,Z5062,Z1146,Z1146⟩,⟨Z1957,Z6018,Z1957,Z1957⟩,⟨(R u120 Z2764 120),Z6616,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z489,Z4130,Z489,Z489⟩,⟨Z1363,Z5238,Z1363,Z1363⟩,⟨Z2177,Z6154,Z2177,Z2177⟩,⟨(R u124 Z3035 124),(R (R Z7075 u16 16) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4731 u62 62) u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1479 29),Z5432,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u109 Z2314 109),(R (R Z6311 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3328,(R (R Z7454 u16 16) u80 80),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3401,Z7497,(R u65 Z27 65)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4771,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1502 29),(R (R Z5479 u62 62) u126 126),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2381 u126 126),(R (R Z6341 u16 16) u80 80),(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨Z179,Z3620,Z179,Z179⟩,⟨(R u23 Z953 23),(R Z4937 u20 20),(R u23 Z953 23),(R u23 Z953 23)⟩,⟨Z1756,(R (R Z5841 u62 62) u126 126),Z1756,Z1756⟩,⟨(R u113 Z2553 113),Z6504,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z351 u87 87) u103 103),Z3848,(R (R Z351 u87 87) u103 103),(R (R Z351 u87 87) u103 103)⟩,⟨(R (R Z1227 u20 20) u56 56),Z5116,(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨(R u39 Z1994 39),Z6064,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R u120 (R (R Z2888 u88 88) u116 116) 120),Z6680,(R u120 (R (R Z2888 u88 88) u116 116) 120),(R u120 (R (R Z2888 u88 88) u116 116) 120)⟩⟩,⟨⟨Z512,(R Z4256 u20 20),Z512,Z512⟩,⟨Z1407,(R (R Z5301 u62 62) u126 126),Z1407,Z1407⟩,⟨Z2209,Z6204,Z2209,Z2209⟩,⟨(R u124 (R Z3102 u116 116) 124),(R (R Z7293 u16 16) u80 80),(R u124 (R Z3102 u116 116) 124),(R u124 (R Z3102 u116 116) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3464,(R Z7640 u88 88),(R u1 Z44 1)⟩,⟨(R Z719 u80 80),Z4800,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1556 29),Z5603,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2421 109),Z6386,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z244,Z3682,Z244,Z244⟩,⟨(R (R Z1037 u88 88) u116 116),Z4986,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R u100 Z1857 100),Z5939,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u113 Z2612 113),Z6552,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3892,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1310,Z5147,Z1310,Z1310⟩,⟨(R u120 (R u100 Z2073 100) 120),Z6096,(R u120 (R u100 Z2073 100) 120),(R u120 (R u100 Z2073 100) 120)⟩,⟨(R (R Z2968 u60 60) u62 62),(R Z6828 u88 88),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨Z548,Z4328,Z548,Z548⟩,⟨Z1444,(R Z5347 u20 20),Z1444,Z1444⟩,⟨Z2243,(R Z6247 u88 88),Z2243,Z2243⟩,⟨Z3258,(R (R Z7402 u16 16) u80 80),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3536,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z774 u80 80),(R (R Z4847 u62 62) u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1624,Z5658,Z1624,Z1624⟩,⟨(R u49 Z2490 49),Z6430,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z283,Z3733,Z283,Z283⟩,⟨Z1111,(R (R Z5027 u62 62) u126 126),Z1111,Z1111⟩,⟨Z1924,Z5986,Z1924,Z1924⟩,⟨(R u113 Z2719 113),Z6584,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4043 u62 62) u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1349,(R Z5203 u20 20),Z1349,Z1349⟩,⟨Z2150,Z6130,Z2150,Z2150⟩,⟨Z3016,(R (R Z7038 u16 16) u80 80),Z3016,Z3016⟩⟩,⟨⟨Z568,(R (R Z4548 u62 62) u126 126),Z568,Z568⟩,⟨Z1460,(R Z5389 u20 20),Z1460,Z1460⟩,⟨(R u124 Z2284 124),(R (R Z6294 u16 16) u80 80),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R u124 (R u120 Z3307 120) 124),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3579,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z920,Z4904,Z920,Z920⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5732,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2514 113),(R Z6466 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z299,Z3773,Z299,Z299⟩,⟨(R u23 Z1154 23),(R (R Z5071 u62 62) u126 126),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1966,Z6028,Z1966,Z1966⟩,⟨(R u120 Z2776 120),(R Z6632 u116 116),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z496,(R (R Z4183 u62 62) u126 126),Z496,Z496⟩,⟨Z1374,Z5246,Z1374,Z1374⟩,⟨Z2183,Z6164,Z2183,Z2183⟩,⟨Z3043,(R (R Z7081 u16 16) u80 80),Z3043,Z3043⟩⟩,⟨⟨Z595,Z4736,Z595,Z595⟩,⟨(R u93 Z1485 93),(R (R Z5441 u62 62) u126 126),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2318 109),(R (R Z6315 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3339,(R (R Z7461 u16 16) u80 80),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3434,(R Z7505 u88 88),(R u65 Z31 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z4782 u62 62) u126 126),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1508 29),Z5493,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2385 45),(R (R Z6347 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u100 Z183 100),Z3641,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z971,(R Z4946 u20 20),Z971,Z971⟩,⟨(R Z1789 u36 36),(R (R Z5855 u62 62) u126 126),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2557 113),Z6520,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z356,Z3866,Z356,Z356⟩,⟨(R u29 Z1261 29),(R (R Z5125 u62 62) u126 126),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u39 Z2001 39),Z6072,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u120 (R (R Z2892 u88 88) u116 116) 120),Z6700,(R u120 (R (R Z2892 u88 88) u116 116) 120),(R u120 (R (R Z2892 u88 88) u116 116) 120)⟩⟩,⟨⟨Z522,(R Z4278 u20 20),Z522,Z522⟩,⟨Z1411,(R (R Z5312 u62 62) u126 126),Z1411,Z1411⟩,⟨Z2215,(R Z6212 u116 116),Z2215,Z2215⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7299 u16 16) u80 80),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3489,(R (R Z7667 u88 88) u116 116),(R u65 Z64 65)⟩,⟨Z724,Z4808,Z724,Z724⟩,⟨(R u29 Z1566 29),(R (R Z5623 u62 62) u126 126),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2456 u46 46),(R Z6404 u88 88),(R Z2456 u46 46),(R Z2456 u46 46)⟩⟩,⟨⟨Z261,Z3688,Z261,Z261⟩,⟨(R (R Z1041 u88 88) u116 116),Z4995,(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨(R (R u100 Z1867 100) u116 116),Z5956,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R u113 Z2616 113),Z6560,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z383,Z3984,Z383,Z383⟩,⟨Z1328,Z5164,Z1328,Z1328⟩,⟨(R u45 Z2084 45),Z6106,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z2975 124),(R (R Z6886 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z555,(R (R Z4363 u62 62) u126 126),Z555,Z555⟩,⟨(R u124 Z1448 124),(R Z5354 u20 20),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R (R Z2263 u36 36) u60 60),Z6258,(R (R Z2263 u36 36) u60 60),(R (R Z2263 u36 36) u60 60)⟩,⟨Z3263,(R (R Z7406 u16 16) u80 80),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3542,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4854,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1630 u16 16),Z5687,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u49 Z2495 49),Z6438,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z287,Z3739,Z287,Z287⟩,⟨Z1128,(R (R Z5045 u62 62) u126 126),Z1128,Z1128⟩,⟨Z1936,Z5994,Z1936,Z1936⟩,⟨Z2744,Z6592,Z2744,Z2744⟩⟩,⟨⟨Z459,Z4078,Z459,Z459⟩,⟨Z1354,Z5210,Z1354,Z1354⟩,⟨(R Z2157 u46 46),Z6138,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u124 Z3026 124),Z7061,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z575,(R (R Z4668 u62 62) u126 126),Z575,Z575⟩,⟨(R u29 Z1471 29),(R Z5402 u20 20),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u124 (R u100 Z2288 100) 124),(R (R (R Z6301 u16 16) u80 80) u88 88),(R u124 (R u100 Z2288 100) 124),(R u124 (R u100 Z2288 100) 124)⟩,⟨Z3317,(R (R Z7437 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3591,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z924,Z4912,Z924,Z924⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5738,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2521 113),(R Z6474 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u23 Z308 23),Z3797,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u23 Z1165 23),(R Z5077 u20 20),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z1972,Z6036,Z1972,Z1972⟩,⟨(R u39 Z2801 39),Z6644,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z500,Z4196,Z500,Z500⟩,⟨Z1381,(R (R Z5256 u62 62) u126 126),Z1381,Z1381⟩,⟨Z2187,(R (R Z6174 u16 16) u80 80),Z2187,Z2187⟩,⟨(R u124 Z3081 124),(R Z7152 u116 116),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z605,Z4751,Z605,Z605⟩,⟨(R u93 Z1489 93),Z5447,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2322 109),(R (R Z6320 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3357,(R (R Z7466 u16 16) u80 80),Z3357,Z3357⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39813 ok39813)
