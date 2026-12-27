import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s22261 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1015843) (lf 286725) (lf 286725)) (node (lf 7449468967) (lf 12214796342) (lf 7449468967) (lf 7449468967)) (node (lf 102762974726248130400632852) (lf 1130522266074546232) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 69827109511223)) (node (node (lf 11476770955) (lf 918833290969448500) (lf 11476770955) (lf 11476770955)) (node (lf 135801968418967) (lf 954848891231698972) (lf 135801968418967) (lf 135801968418967)) (node (lf 1728715) (lf 1153029265873731592) (lf 1728715) (lf 1728715)) (lf 3285391)) (node (node (lf 7748434236364146507923) (lf 116557896908816) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 17114325175) (lf 864791192335286326) (lf 17114325175) (lf 17114325175)) (node (lf 16443580645) (lf 1153040265150922822) (lf 16443580645) (lf 16443580645)) (lf 3359063)) (node (node (lf 12886179984) (lf 116558702215196) (lf 12886179984) (lf 12886179984)) (node (lf 13490512009) (lf 1044920335097200652) (lf 13490512009) (lf 13490512009)) (lf 69826572574767) (lf 13087408144))) (node (node (node (lf 1335435) (lf 1144021518205829148) (lf 1335435) (lf 1335435)) (node (lf 4362461201) (lf 13422755912) (lf 4362461201) (lf 4362461201)) (node (lf 65426915254295) (lf 1044943975603830854) (lf 65426915254295) (lf 65426915254295)) (lf 1144050110474928310)) (node (node (lf 112710479126669) (lf 107215269593152) (lf 112710479126669) (lf 112710479126669)) (node (lf 8120705081) (lf 9371900839435329765406) (lf 8120705081) (lf 8120705081)) (node (lf 14832804045) (lf 1153040261392826382) (lf 14832804045) (lf 14832804045)) (lf 3277077)) (node (node (lf 1237015) (lf 6420241635954756255760) (lf 1237015) (lf 1237015)) (node (lf 1630403) (lf 1144024264971583560) (lf 1630403) (lf 1630403)) (lf 7986798663) (lf 3195235)) (node (node (lf 3691372583) (lf 10603986974) (lf 3691372583) (lf 3691372583)) (node (lf 1663115) (lf 137998641709076) (lf 1663115) (lf 1663115)) (lf 140203773452463) (lf 1080943082922860560))) (node (node (node (lf 13221601413) (lf 107212987924510) (lf 13221601413) (lf 13221601413)) (node (lf 12282405043) (lf 131955757547606) (lf 12282405043) (lf 12282405043)) (node (lf 9076798002144061571270) (lf 1071986464089030764) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1040507)) (node (node (lf 9731956875) (lf 112163273244748) (lf 9731956875) (lf 9731956875)) (node (lf 1466523) (lf 7822338316140471222316) (lf 1466523) (lf 1466523)) (node (lf 17114587295) (lf 1153022670682914852) (lf 17114587295) (lf 17114587295)) (lf 3457325)) (node (node (lf 963857191810515078) (lf 810727106085814288) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 125908377182341) (lf 1130485978969063432) (lf 125908377182341) (lf 125908377182341)) (lf 131957033582792) (lf 3457393)) (node (node (lf 7046897701) (lf 11543740460) (lf 7046897701) (lf 7046897701)) (node (lf 1958087) (lf 90170355662884) (lf 1958087) (lf 1958087)) (lf 141303419347177) (lf 11543273516))) (node (node (node (lf 10134610055) (lf 810743601377476654) (lf 10134610055) (lf 10134610055)) (node (lf 134702322458773) (lf 8855148809891132719132) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311374647496) (lf 9002749773083725561864) (lf 119311374647496) (lf 119311374647496)) (lf 9445881521099734106334)) (node (node (lf 1140957193) (lf 131954482479200) (lf 1140957193) (lf 1140957193)) (node (lf 4362592311) (lf 918829989817319470) (lf 4362592311) (lf 4362592311)) (node (lf 1892547) (lf 9002983986652628320312) (lf 1892547) (lf 1892547)) (lf 3227973)) (node (node (lf 14832345229) (lf 8855391997673941401616) (lf 14832345229) (lf 14832345229)) (node (lf 8486466154191170060422) (lf 1130533257969762312) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 68726792429613) (lf 3391869)) (node (node (lf 1417261) (lf 109963242962996) (lf 1417261) (lf 1417261)) (node (lf 16174882961) (lf 118757658394662) (lf 16174882961) (lf 16174882961)) (lf 68727597867061) (lf 13422362691)))) (node (node (node (node (lf 548883) (lf 17046683683) (lf 548883) (lf 548883)) (node (lf 130854635823274) (lf 112163071557696) (lf 130854635823274) (lf 130854635823274)) (node (lf 121510599237781) (lf 1130538758749208632) (lf 121510599237781) (lf 121510599237781)) (lf 69826975031351)) (node (node (lf 24740957921293) (lf 864791188510081078) (lf 24740957921293) (lf 24740957921293)) (node (lf 1107986675685277846) (lf 7379472335485979164702) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1663131) (lf 8560262102494514708488) (lf 1663131) (lf 1663131)) (lf 3416479)) (node (node (lf 46732801187861) (lf 9664659472) (lf 46732801187861) (lf 46732801187861)) (node (lf 1581121) (lf 954868682172563520) (lf 1581121) (lf 1581121)) (node (lf 15906676933) (lf 9003074076237361938520) (lf 15906676933) (lf 15906676933)) (lf 3359067)) (node (node (lf 1351843) (lf 10469965852) (lf 1351843) (lf 1351843)) (node (lf 13490495625) (lf 1098963530625744908) (lf 13490495625) (lf 13490495625)) (lf 13503521126143666995246) (lf 783715955024183312))) (node (node (node (lf 1089541) (lf 864777994370547742) (lf 1089541) (lf 1089541)) (node (lf 368657) (lf 117661435084876) (lf 368657) (lf 368657)) (node (lf 103366625961301253300994070) (lf 140754334302278) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 66528440295513)) (node (node (lf 112711552966797) (lf 918844288233209928) (lf 112711552966797) (lf 112711552966797)) (node (lf 12886417590) (lf 9372026940224896368670) (lf 12886417590) (lf 12886417590)) (node (lf 1826911) (lf 1153040261929697302) (lf 1826911) (lf 1826911)) (lf 3375389)) (node (node (lf 47830836371463) (lf 9371720687753653223440) (lf 47830836371463) (lf 47830836371463)) (node (lf 46734412161093) (lf 1080980466855444564) (lf 46734412161093) (lf 46734412161093)) (lf 15638257863) (lf 3342691)) (node (node (lf 2617548809) (lf 139648580960286) (lf 2617548809) (lf 2617548809)) (node (lf 12249124504285601153092) (lf 1044920335634071572) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 1974385) (lf 79173159247888))) (node (node (node (lf 7231862348606289805445) (lf 878297596391964716) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 16308953267) (lf 16107044960) (lf 16308953267) (lf 16308953267)) (node (lf 9076798002144061472918) (lf 140754334679156) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2056427)) (node (node (lf 96217938911371) (lf 1144026468625399884) (lf 96217938911371) (lf 96217938911371)) (node (lf 1126004372394033306) (lf 94566322470956) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 193520556818524) (lf 972878680487821350) (lf 193520556818524) (lf 193520556818524)) (lf 3424567)) (node (node (lf 1269787) (lf 819734305340571664) (lf 1269787) (lf 1269787)) (node (lf 8412670170696942895236) (lf 137997836402696) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 109412288176133265261412394) (lf 3309941)) (node (node (lf 860169) (lf 105564793733166) (lf 860169) (lf 860169)) (node (lf 13624729743) (lf 1044925283906158628) (lf 13624729743) (lf 13624729743)) (lf 1153054011731837160) (lf 11677491246))) (node (node (node (lf 1122313) (lf 954870335063883822) (lf 1122313) (lf 1122313)) (node (lf 1098977826827436180) (lf 6715389547731715719196) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 778333) (lf 972852292208607240) (lf 778333) (lf 778333)) (lf 141304358904001)) (node (node (lf 1187983) (lf 1144046259834699888) (lf 1187983) (lf 1187983)) (node (lf 4228309039) (lf 1080959576134516782) (lf 4228309039) (lf 4228309039)) (node (lf 1990851) (lf 9003074058645175894072) (lf 1990851) (lf 1990851)) (lf 3227975)) (node (node (lf 10551960982613777399830) (lf 1080943083728535568) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 40136939708425) (lf 1130537656016338952) (lf 40136939708425) (lf 40136939708425)) (lf 130307900154029) (lf 3506557)) (node (node (lf 90673421238057828838834188) (lf 12080382004) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14430150867) (lf 129752774836262) (lf 14430150867) (lf 14430150867)) (lf 68727329169461) (lf 13691805772)))) (node (node (node (node (lf 1204357) (lf 878288799225069596) (lf 1204357) (lf 1204357)) (node (lf 1071961176664260750) (lf 131954281152576) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8117540287063797563540) (lf 1044942876092203076) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 140204310421687)) (node (node (lf 42334217805837) (lf 1080963973643788342) (lf 42334217805837) (lf 42334217805837)) (node (lf 35737953558581) (lf 9371720695450234617886) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510321741) (lf 1153055654153191432) (lf 6510321741) (lf 6510321741)) (lf 3547567)) (node (node (lf 117110136283283) (lf 6420178585559972954128) (lf 117110136283283) (lf 117110136283283)) (node (lf 17248559295) (lf 1144019866925105216) (lf 17248559295) (lf 17248559295)) (node (lf 15369543845) (lf 1153056759033544792) (lf 15369543845) (lf 15369543845)) (lf 3375457)) (node (node (lf 99517413499013) (lf 95668115193886) (lf 99517413499013) (lf 99517413499013)) (node (lf 8560262138234951729288) (lf 1044920335231418382) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 132507192058031) (lf 864770297789153296))) (node (node (node (lf 4630683653) (lf 918841536971112478) (lf 4630683653) (lf 4630683653)) (node (lf 7583670289) (lf 13691224140) (lf 7583670289) (lf 7583670289)) (node (lf 122610110881991) (lf 1130537661385048152) (lf 122610110881991) (lf 122610110881991)) (lf 66528306077753)) (node (node (lf 7527046286980976582794) (lf 109964249989192) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 516123) (lf 6715398563727063498796) (lf 516123) (lf 516123)) (node (lf 8523604055) (lf 972867685371396132) (lf 8523604055) (lf 8523604055)) (lf 3522845)) (node (node (lf 100615985488019) (lf 7379481334988652527632) (lf 100615985488019) (lf 100615985488019)) (node (lf 97926681079912863791333380) (lf 85221278965768) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 66528037642313) (lf 3359083)) (node (node (lf 860199) (lf 105564659515436) (lf 860199) (lf 860199)) (node (lf 15906480325) (lf 140754333892628) (lf 15906480325) (lf 15906480325)) (lf 7584194665) (lf 10940022812))) (node (node (node (lf 4764803079) (lf 918841537910636588) (lf 4764803079) (lf 4764803079)) (node (lf 64324987412517) (lf 16107110512) (lf 64324987412517) (lf 64324987412517)) (node (lf 66526426882133) (lf 1152998479547695112) (lf 66526426882133) (lf 66526426882133)) (lf 14020088513050138345532)) (node (node (lf 10671480967) (lf 1144030866671910996) (lf 10671480967) (lf 10671480967)) (node (lf 8389140541) (lf 7379517380278345973806) (lf 8389140541) (lf 8389140541)) (node (lf 942147) (lf 140751984590886) (lf 942147) (lf 942147)) (lf 3350935)) (node (node (lf 1302683) (lf 864770301345923088) (lf 1302683) (lf 1302683)) (node (lf 12027736542807803314182) (lf 1130511267736879112) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 9224444023324234301610) (lf 3342711)) (node (node (lf 7181033515) (lf 117659421818926) (lf 7181033515) (lf 7181033515)) (node (lf 1974477) (lf 1071946881670430756) (lf 1974477) (lf 1974477)) (lf 16577880275) (lf 13087703092))) (node (node (node (lf 900799099506311300) (lf 95668451377198) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 65424767508531) (lf 9371720694350722990108) (lf 65424767508531) (lf 65424767508531)) (node (lf 1827037) (lf 7231952413996934955016) (lf 1827037) (lf 1827037)) (lf 141304291786944)) (node (node (lf 1187977) (lf 86871082516496) (lf 1187977) (lf 1187977)) (node (lf 8523341871) (lf 7084369478396991160372) (lf 8523341871) (lf 8523341871)) (node (lf 7852597349) (lf 7969885260326791331908) (lf 7852597349) (lf 7852597349)) (lf 3162443)) (node (node (lf 8191210140077751713934) (lf 86871887822876) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 57730333745221) (lf 698136016963354636) (lf 57730333745221) (lf 57730333745221)) (lf 1080994218402152652) (lf 3408255)) (node (node (lf 129753983303844) (lf 139650057355316) (lf 129753983303844) (lf 129753983303844)) (node (lf 14430134419) (lf 134150821412902) (lf 14430134419) (lf 14430134419)) (lf 134705544077493) (lf 786499)))) (node (node (node (node (lf 1204359) (lf 918841536836894748) (lf 1204359) (lf 1204359)) (node (lf 7583686701) (lf 112163608428616) (lf 7583686701) (lf 7583686701)) (node (lf 9003002018649834291348) (lf 1130534361507938372) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 1144050111280365782)) (node (node (lf 95118293049483) (lf 918841539252813888) (lf 95118293049483) (lf 95118293049483)) (node (lf 8120639543) (lf 7822230222052832739358) (lf 8120639543) (lf 8120639543)) (node (lf 6241820701) (lf 8560181039900245147660) (lf 6241820701) (lf 6241820701)) (lf 3244301)) (node (node (lf 117110136283269) (lf 7822131135164449013776) (lf 117110136283269) (lf 117110136283269)) (node (lf 581699) (lf 109959216627784) (lf 581699) (lf 581699)) (lf 7047274535) (lf 3490145)) (node (node (lf 810742502000967812) (lf 109961766567966) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12175328511995280900106) (lf 1130534357884059662) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 17114718443) (lf 954870333050617872))) (node (node (node (lf 11074084997) (lf 1080950779504255006) (lf 11074084997) (lf 11074084997)) (node (lf 7583834129) (lf 14228062292) (lf 7583834129) (lf 7583834129)) (node (lf 135804250415255) (lf 1130534363923857512) (lf 135804250415255) (lf 135804250415255)) (lf 13872496543863466033208)) (node (node (lf 25840603750411) (lf 112163273048140) (lf 25840603750411) (lf 25840603750411)) (node (lf 1564843) (lf 7822230229749414133804) (lf 1564843) (lf 1564843)) (node (lf 17114587351) (lf 7231952429390097743908) (lf 17114587351) (lf 17114587351)) (lf 3211559)) (node (node (lf 118208171532423) (lf 9371729694952907980816) (lf 118208171532423) (lf 118208171532423)) (node (lf 125908377215173) (lf 1130481580922486792) (lf 125908377215173) (lf 125908377215173)) (lf 1080992019110461640) (lf 3211631)) (node (node (lf 466981) (lf 117659287601196) (lf 466981) (lf 466981)) (node (lf 1663175) (lf 1130522263792844822) (lf 1663175) (lf 1663175)) (lf 16175194349) (lf 10603749406))) (node (node (node (lf 4765048839) (lf 1080971124496269356) (lf 4765048839) (lf 4765048839)) (node (lf 99517816152213) (lf 17046683768) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526963769429) (lf 6789140484234552836104) (lf 66526963769429) (lf 66526963769429)) (lf 14093884496544902398014)) (node (node (lf 1187857) (lf 117655797940291) (lf 1187857) (lf 1187857)) (node (lf 4094009373) (lf 7822284274044454305838) (lf 4094009373) (lf 4094009373)) (node (lf 1990885) (lf 140753863868454) (lf 1990885) (lf 1990885)) (lf 3522881)) (node (node (lf 10478164998020038606868) (lf 8855337954478412857360) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 118210990497927) (lf 1130522262853320712) (lf 118210990497927) (lf 118210990497927)) (lf 68726792478765) (lf 3539321)) (node (node (lf 15772000427) (lf 11677958190) (lf 15772000427) (lf 15772000427)) (node (lf 1974417) (lf 107762541953062) (lf 1974417) (lf 1974417)) (lf 2007157) (lf 12886237248))) (node (node (node (lf 109960827576452) (lf 819754092724666420) (lf 109960827576452) (lf 109960827576452)) (node (lf 93696104730989123407855654) (lf 7822338307344378200092) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810587) (lf 1153022668803866632) (lf 1810587) (lf 1810587)) (lf 3195139)) (node (node (lf 3422740499) (lf 100065222246416) (lf 3422740499) (lf 3422740499)) (node (lf 12953575583) (lf 9371810779537410097204) (lf 12953575583) (lf 12953575583)) (node (lf 7852564549) (lf 1153040265016705092) (lf 7852564549) (lf 7852564549)) (lf 3490125)) (node (node (lf 12953297041) (lf 100066027552796) (lf 12953297041) (lf 12953297041)) (node (lf 12101532535098123534404) (lf 137998104838156) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 1957999) (lf 131954482479139)) (node (node (lf 1433647) (lf 116560447045686) (lf 1433647) (lf 1433647)) (node (lf 48933972254741) (lf 17181925414) (lf 48933972254741) (lf 48933972254741)) (lf 1103514964915290292) (lf 16107724912))))) (node (node (node (node (node (lf 286727) (lf 1335420) (lf 286727) (lf 286727)) (node (lf 7449468943) (lf 12214829110) (lf 7449468943) (lf 7449468943)) (node (lf 119311307530389) (lf 1044936279022436408) (lf 119311307530389) (lf 119311307530389)) (lf 66528440148023)) (node (node (lf 11476787339) (lf 963869282075697204) (lf 11476787339) (lf 11476787339)) (node (lf 855785096552530070) (lf 6420241643651337650206) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 2056403) (lf 7969885227341442498568) (lf 2056403) (lf 2056403)) (lf 3293443)) (node (node (lf 1220629) (lf 117657408552976) (lf 1220629) (lf 1220629)) (node (lf 12819226783) (lf 9371810780636921724982) (lf 12819226783) (lf 12819226783)) (node (lf 15638241477) (lf 1153049061244076102) (lf 15638241477) (lf 15638241477)) (lf 3424599)) (node (node (lf 319523) (lf 117658213859356) (lf 319523) (lf 319523)) (node (lf 128107668906183) (lf 1130531059214909452) (lf 128107668906183) (lf 128107668906183)) (lf 69826438324271) (lf 878287698908119056))) (node (node (node (lf 1597579) (lf 878296495940796446) (lf 1597579) (lf 1597579)) (node (lf 7583834159) (lf 13422788680) (lf 7583834159) (lf 7583834159)) (node (lf 65426781003799) (lf 1130531063107223622) (lf 65426781003799) (lf 65426781003799)) (lf 66528440393833)) (node (node (lf 112711552868493) (lf 105561438314560) (lf 112711552868493) (lf 112711552868493)) (node (lf 106115288719541) (lf 8855401012569777553438) (lf 106115288719541) (lf 106115288719541)) (node (lf 14832803997) (lf 1153052356020912142) (lf 14832803997) (lf 14832803997)) (lf 3211543)) (node (node (lf 30238650327059) (lf 7084324422609508073488) (lf 30238650327059) (lf 30238650327059)) (node (lf 1663171) (lf 954875279510765644) (lf 1663171) (lf 1663171)) (lf 6912794663) (lf 3228003)) (node (node (lf 88859811120685952352403462) (lf 131951999451166) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1679437) (lf 1130504671472320532) (lf 1679437) (lf 1679437)) (lf 16040911023) (lf 1080971122617221136))) (node (node (node (lf 11074183301) (lf 1144001175226966046) (lf 11074183301) (lf 11074183301)) (node (lf 12148170899) (lf 14362280022) (lf 12148170899) (lf 12148170899)) (node (lf 8191327264458147414166) (lf 1130537662727225452) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1007723)) (node (node (lf 96217938927759) (lf 112163273277516) (lf 96217938927759) (lf 96217938927759)) (node (lf 2056371) (lf 918828888426643500) (lf 2056371) (lf 2056371)) (node (lf 1585320401457348696) (lf 1153049058962374692) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3195187)) (node (node (lf 963870386419851410) (lf 9371756716550672252944) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8412670172896167502018) (lf 738675560167014408) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 131957033566408) (lf 3482023)) (node (node (lf 7046733833) (lf 139649520484396) (lf 7046733833) (lf 7046733833)) (node (lf 1630351) (lf 137999715450916) (lf 1630351) (lf 1630351)) (lf 16175177961) (lf 13087637548))) (node (node (node (lf 13355835527) (lf 918829992434565166) (lf 13355835527) (lf 13355835527)) (node (lf 828761849185206420) (lf 9371657643955939688476) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14564376788) (lf 1153011673687425032) (lf 14564376788) (lf 14564376788)) (lf 9445881521099733975230)) (node (node (lf 9731956877) (lf 131949449314339) (lf 9731956877) (lf 9731956877)) (node (lf 4362592303) (lf 954858786836348974) (lf 4362592303) (lf 4362592303)) (node (lf 1990891) (lf 9076770962947600744504) (lf 1990891) (lf 1990891)) (lf 3293509)) (node (node (lf 990878240020267148) (lf 954842293893496848) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1646665) (lf 1071941932593037320) (lf 1646665) (lf 1646665)) (lf 68726792233005) (lf 3416479)) (node (node (lf 3020201997) (lf 112162266251316) (lf 3020201997) (lf 3020201997)) (node (lf 131955087179920) (lf 138003205521446) (lf 131955087179920) (lf 131955087179920)) (lf 66528306044981) (lf 13423370312)))) (node (node (node (node (lf 77978150488493595035746308) (lf 17046986878) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130853629149326) (lf 116561118134336) (lf 130853629149326) (lf 130853629149326)) (node (lf 121510330671253) (lf 140754334187576) (lf 121510330671253) (lf 121510330671253)) (lf 113039213253971786519593014)) (node (node (lf 42333143965709) (lf 878307492667850806) (lf 42333143965709) (lf 42333143965709)) (node (lf 1107989974287310998) (lf 7527046288075924013086) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 9224371956932425629850) (lf 1153040260990173192) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3449251)) (node (node (lf 10182981059645083369476) (lf 9664692240) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4362575929) (lf 954868682440998976) (lf 4362575929) (lf 4362575929)) (node (lf 15906676901) (lf 1153051261475323992) (lf 15906676901) (lf 15906676901)) (lf 3391835)) (node (node (lf 1400995) (lf 10469998620) (lf 1400995) (lf 1400995)) (node (lf 15638143177) (lf 140754333827084) (lf 15638143177) (lf 15638143177)) (lf 16175194347) (lf 878297594512916496))) (node (node (node (lf 4630585349) (lf 878307491057238046) (lf 4630585349) (lf 4630585349)) (node (lf 925741) (lf 13690994764) (lf 925741) (lf 925741)) (node (lf 119311441748167) (lf 1044953871208480856) (lf 119311441748167) (lf 119311441748167)) (lf 66528440295481)) (node (node (lf 6346382602072256233604) (lf 954873085252239432) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12886417588) (lf 1144001175227400222) (lf 12886417588) (lf 12886417588)) (node (lf 6510338135) (lf 1153056754604359702) (lf 6510338135) (lf 6510338135)) (lf 3391773)) (node (node (lf 47832447049751) (lf 6641611572038928285712) (lf 47832447049751) (lf 47832447049751)) (node (lf 55530505150469) (lf 1080980467123880020) (lf 55530505150469) (lf 55530505150469)) (lf 16577847527) (lf 3457381)) (node (node (lf 7046750245) (lf 95669054717996) (lf 7046750245) (lf 7046750245)) (node (lf 12249052438445024641036) (lf 1130531059751780372) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 62129856946281) (lf 107212048400400))) (node (node (node (lf 1105927) (lf 900827139401121836) (lf 1105927) (lf 1105927)) (node (lf 8929043885775664726162) (lf 983136) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9076798001593970114710) (lf 140753998405750) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 14020088513050675347548)) (node (node (lf 10671480971) (lf 963886881576763476) (lf 10671480971) (lf 10671480971)) (node (lf 4362575925) (lf 1144008871808827436) (lf 4362575925) (lf 4362575925)) (node (lf 193520556818520) (lf 1044936275599491110) (lf 193520556818520) (lf 193520556818520)) (lf 3359035)) (node (node (lf 237595) (lf 9371765723749927010320) (lf 237595) (lf 237595)) (node (lf 8412670172895966150788) (lf 828747552714588168) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16040960235) (lf 3211639)) (node (node (lf 7046897673) (lf 109962840309806) (lf 7046897673) (lf 7046897673)) (node (lf 14966907023) (lf 1130531060825522212) (lf 14966907023) (lf 14966907023)) (lf 7986913395) (lf 13087653934))) (node (node (node (lf 9740205138888510980100) (lf 963865983540813870) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1098979476296204436) (lf 7527046286976412385308) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 778323) (lf 1044909887320277000) (lf 778323) (lf 778323)) (lf 17249059056)) (node (node (lf 9731940489) (lf 139648916504700) (lf 9731940489) (lf 9731940489)) (node (lf 4228309023) (lf 95665834098734) (lf 4228309023) (lf 4228309023)) (node (lf 8929278100447367282850) (lf 9003083065844430651448) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3260743)) (node (node (lf 10551960982613777399822) (lf 79173159682064) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 57730333745223) (lf 1107970729612066824) (lf 57730333745223) (lf 57730333745223)) (lf 132507057823917) (lf 3539325)) (node (node (lf 95119232770189) (lf 131953475846196) (lf 95119232770189) (lf 95119232770189)) (node (lf 16309199059) (lf 138004547862566) (lf 16309199059) (lf 16309199059)) (lf 112434676557187077582389332) (lf 14227767363)))) (node (node (node (node (lf 1335429) (lf 878296495806578716) (lf 1335429) (lf 1335429)) (node (lf 385069) (lf 12885884992) (lf 385069) (lf 385069)) (node (lf 9003002018649834406036) (lf 1130531062973005892) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 140204310323415)) (node (node (lf 81000834017446539126980612) (lf 107214598537270) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 66524279136309) (lf 6715398556030482104350) (lf 66524279136309) (lf 66524279136309)) (node (lf 8389402717) (lf 1153056753664835592) (lf 8389402717) (lf 8389402717)) (lf 3383707)) (node (node (lf 99516339626117) (lf 6641539514444890226704) (lf 99516339626117) (lf 99516339626117)) (node (lf 17248559289) (lf 954873080219074632) (lf 17248559289) (lf 17248559289)) (node (lf 1892455) (lf 9076861061328427384936) (lf 1892455) (lf 1892455)) (lf 3408225)) (node (node (lf 125906229502117) (lf 98966650126366) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663051) (lf 1130531059349127182) (lf 1663051) (lf 1663051)) (lf 17114734831) (lf 918813493921603600))) (node (node (node (lf 4630814725) (lf 954849988058832926) (lf 4630814725) (lf 4630814725)) (node (lf 532497) (lf 139651667968076) (lf 532497) (lf 532497)) (node (lf 122610110881943) (lf 1130538760896692312) (lf 122610110881943) (lf 122610110881943)) (lf 66528305946681)) (node (node (lf 7527046286980976582788) (lf 109964250021960) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1007679) (lf 7527055302971760164908) (lf 1007679) (lf 1007679)) (node (lf 6376054815) (lf 1044925280483065892) (lf 6376054815) (lf 6376054815)) (lf 3359007)) (node (node (lf 118208171532435) (lf 7527055287578597376016) (lf 118208171532435) (lf 118208171532435)) (node (lf 97926681115941660810297348) (lf 698134917183275016) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 8121098345) (lf 3244397)) (node (node (lf 3825524745) (lf 109962706092076) (lf 3825524745) (lf 3825524745)) (node (lf 13758931085) (lf 85222217793558) (lf 13758931085) (lf 13758931085)) (lf 1657386792662171752) (lf 10469531676))) (node (node (node (lf 1543626759) (lf 954870334929666092) (lf 1543626759) (lf 1543626759)) (node (lf 64325255864341) (lf 16107143280) (lf 64325255864341) (lf 64325255864341)) (node (lf 53332287348809) (lf 7969633025762309292040) (lf 53332287348809) (lf 53332287348809)) (lf 114852565098911132447113276)) (node (node (lf 11745222791) (lf 117654187327555) (lf 11745222791) (lf 11745222791)) (node (lf 4094074925) (lf 7896026214343152943150) (lf 4094074925) (lf 4094074925)) (node (lf 106994141370981130044981282) (lf 140753058463782) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375425)) (node (node (lf 1269907) (lf 864770301614358544) (lf 1269907) (lf 1269907)) (node (lf 98531217821732469624815622) (lf 891797947497889800) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1941613) (lf 3424633)) (node (node (lf 90068884478223274941366282) (lf 11677728814) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1679505) (lf 140754334023716) (lf 1679505) (lf 1679505)) (lf 16577880243) (lf 12214255651))) (node (node (node (lf 900799099506311300) (lf 107214061666350) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 65424767508503) (lf 8855220867485170778140) (lf 65424767508503) (lf 65424767508503)) (node (lf 1810643) (lf 7969822176946659196936) (lf 1810643) (lf 1810643)) (lf 17248944320)) (node (node (lf 1204243) (lf 94567664025616) (lf 1204243) (lf 1204243)) (node (lf 8523341855) (lf 7822284277342989189172) (lf 8523341855) (lf 8523341855)) (node (lf 7047258181) (lf 8560181070686570725444) (lf 7047258181) (lf 7047258181)) (lf 3244363)) (node (node (lf 10671595665) (lf 94568469331996) (lf 10671595665) (lf 10671595665)) (node (lf 48933166948361) (lf 698139315498287116) (lf 48933166948361) (lf 48933166948361)) (lf 1080994218402152620) (lf 3441023)) (node (node (lf 129753983303820) (lf 105565330604086) (lf 129753983303820) (lf 129753983303820)) (node (lf 8929188018558074372242) (lf 138005084799014) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 134706416615636) (lf 1597536)))) (node (node (node (node (lf 1335431) (lf 1080971123422527516) (lf 1335431) (lf 1335431)) (node (lf 532527) (lf 116561655005256) (lf 532527) (lf 532527)) (node (lf 1761367) (lf 1130537660042870852) (lf 1761367) (lf 1761367)) (lf 1144050111280365750)) (node (node (lf 112710479093899) (lf 954870336271843392) (lf 112710479093899) (lf 112710479093899)) (node (lf 4362543157) (lf 810734802398773278) (lf 4362543157) (lf 4362543157)) (node (lf 8389369933) (lf 1153030365653811212) (lf 8389369933) (lf 8389369933)) (lf 3162383)) (node (node (lf 810733704834072708) (lf 711647914015047696) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 614467) (lf 1080973869785677896) (lf 614467) (lf 614467)) (lf 7986864231) (lf 3514795)) (node (node (lf 1026919682631049378) (lf 112160789856286) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1679563) (lf 140747018035214) (lf 1679563) (lf 1679563)) (lf 140203773485231) (lf 963849490866397200))) (node (node (node (lf 13221568645) (lf 1080971123556745246) (lf 13221568645) (lf 13221568645)) (node (lf 1466419) (lf 14228095060) (lf 1466419) (lf 1466419)) (node (lf 135804116164807) (lf 1130537662458789992) (lf 135804116164807) (lf 135804116164807)) (lf 13872496543862660726840)) (node (node (lf 25840603750407) (lf 1080976068271767587) (lf 25840603750407) (lf 25840603750407)) (node (lf 1564827) (lf 810742499248603180) (lf 1564827) (lf 1564827)) (node (lf 14967038111) (lf 7969822192339821985828) (lf 14967038111) (lf 14967038111)) (lf 3227943)) (node (node (lf 118209782210711) (lf 7084360451406527102992) (lf 118209782210711) (lf 118209782210711)) (node (lf 125907571875973) (lf 698139315229851656) (lf 125907571875973) (lf 125907571875973)) (lf 131957033582820) (lf 3244399)) (node (node (lf 303113) (lf 11543511084) (lf 303113) (lf 303113)) (node (lf 1958091) (lf 1044920335768289302) (lf 1958091) (lf 1958091)) (lf 141303419363561) (lf 13087522846))) (node (node (node (lf 9597689991) (lf 107213927415852) (lf 9597689991) (lf 9597689991)) (node (lf 101716973625493) (lf 17046683772) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526963769417) (lf 7231862342004387381256) (lf 66526963769417) (lf 66526963769417)) (lf 14093884496544365527102)) (node (node (lf 9346855575561) (lf 117660831416406) (lf 9346855575561) (lf 9346855575561)) (node (lf 8389107757) (lf 864786794288775214) (lf 8389107757) (lf 8389107757)) (node (lf 1876163) (lf 8560172056890246201400) (lf 1876163) (lf 1876163)) (lf 3547567)) (node (node (lf 10478164998020038606860) (lf 900799098364952592) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 15503909063) (lf 1044920334828765192) (lf 15503909063) (lf 15503909063)) (lf 68727060930637) (lf 3187075)) (node (node (lf 11745452171) (lf 139649654702126) (lf 11745452171) (lf 11745452171)) (node (lf 16174915785) (lf 138001863180326) (lf 16174915785) (lf 16174915785)) (lf 66528306159669) (lf 12885450816))) (node (node (node (lf 1006739467) (lf 864790088998453300) (lf 1006739467) (lf 1006739467)) (node (lf 93696104730989123407855638) (lf 7896125283639350624284) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827027) (lf 7305793433487435923464) (lf 1827027) (lf 1827027)) (lf 3219847)) (node (node (lf 10134659219) (lf 105562780467216) (lf 10134659219) (lf 10134659219)) (node (lf 17114341567) (lf 7822320306140008218676) (lf 17114341567) (lf 17114341567)) (node (lf 6778560549) (lf 1153049061109858372) (lf 6778560549) (lf 6778560549)) (lf 3391829)) (node (node (lf 10604478608) (lf 105563585773596) (lf 10604478608) (lf 10604478608)) (node (lf 13490512069) (lf 882790748511567884) (lf 13490512069) (lf 13490512069)) (lf 69826572574827) (lf 9663963152)) (node (node (lf 3154468879) (lf 117659958689846) (lf 3154468879) (lf 3154468879)) (node (lf 64327403610133) (lf 1130511270958104632) (lf 64327403610133) (lf 64327403610133)) (lf 134705476960436) (lf 983075))))) (node (node (node (node (node (lf 548871) (lf 1015875) (lf 548871) (lf 548871)) (node (lf 61026049777679) (lf 139650191573046) (lf 61026049777679) (lf 61026049777679)) (node (lf 117112149942421) (lf 1130531062167699512) (lf 117112149942421) (lf 117112149942421)) (lf 69826975260759)) (node (node (lf 7453250302387237781643) (lf 107214464090164) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1107989974287311026) (lf 6715389548831227346974) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 1728667) (lf 8560181037701221892104) (lf 1728667) (lf 1728667)) (lf 3318163)) (node (node (lf 29139004465171) (lf 9664462864) (lf 29139004465171) (lf 29139004465171)) (node (lf 17114325167) (lf 918834387595395126) (lf 17114325167) (lf 17114325167)) (node (lf 15638241445) (lf 9003056061838852423768) (lf 15638241445) (lf 15638241445)) (lf 3490135)) (node (node (lf 352291) (lf 10469769244) (lf 352291) (lf 352291)) (node (lf 14564270277) (lf 1062934733606715404) (lf 14564270277) (lf 14564270277)) (lf 69826438291503) (lf 711647910458277904))) (node (node (node (lf 1597587) (lf 878300893987373086) (lf 1597587) (lf 1597587)) (node (lf 7583686673) (lf 139651399532616) (lf 7583686673) (lf 7583686673)) (node (lf 65426780905495) (lf 1130533262130511942) (lf 65426780905495) (lf 65426780905495)) (lf 66528440393817)) (node (node (lf 95118293049477) (lf 107215269625920) (lf 95118293049477) (lf 95118293049477)) (node (lf 105565532897460) (lf 963857189998084126) (lf 105565532897460) (lf 105565532897460)) (node (lf 14832738461) (lf 1153040261795479572) (lf 14832738461) (lf 14832738461)) (lf 3293463)) (node (node (lf 47830836371475) (lf 7527046280379342618640) (lf 47830836371475) (lf 47830836371475)) (node (lf 1728707) (lf 963882478765523020) (lf 1728707) (lf 1728707)) (lf 16040927463) (lf 3260771)) (node (node (lf 319525) (lf 10604183582) (lf 319525) (lf 319525)) (node (lf 59928551710789) (lf 1130511268542185492) (lf 59928551710789) (lf 59928551710789)) (lf 17114718383) (lf 79172890812432))) (node (node (node (lf 13221666949) (lf 1144021518340046878) (lf 13221666949) (lf 13221666949)) (node (lf 16308936883) (lf 14362312790) (lf 16308936883) (lf 16308936883)) (node (lf 9076798002144061571222) (lf 140754334613612) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2089211)) (node (node (lf 10671497359) (lf 1144026466477916236) (lf 10671497359) (lf 10671497359)) (node (lf 1400987) (lf 8855355984270085161004) (lf 1400987) (lf 1400987)) (node (lf 1585320401457348696) (lf 1153056755543883812) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3277107)) (node (node (lf 963870385950048390) (lf 7084369458605781860368) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 7822338331541218279556) (lf 1130493675550572552) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7449976939) (lf 3195253)) (node (node (lf 466953) (lf 98967723868206) (lf 466953) (lf 466953)) (node (lf 1958111) (lf 882795697320525860) (lf 1958111) (lf 1958111)) (lf 17248952557) (lf 11677319203))) (node (node (node (lf 13355901063) (lf 918841538044854318) (lf 13355901063) (lf 13355901063)) (node (lf 1098979476296319140) (lf 6420241642551826022428) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14564376776) (lf 828737101985267720) (lf 14564376776) (lf 14564376776)) (lf 9445881521099197104318)) (node (node (lf 9731956877) (lf 131954482544752) (lf 9731956877) (lf 9731956877)) (node (lf 4362592287) (lf 9371900848231422787630) (lf 4362592287) (lf 4362592287)) (node (lf 1925315) (lf 1153040264211398712) (lf 1925315) (lf 1925315)) (lf 3162439)) (node (node (lf 1302559) (lf 954842294161932304) (lf 1302559) (lf 1302559)) (node (lf 48933166964805) (lf 1130534357481406472) (lf 48933166964805) (lf 48933166964805)) (lf 110016382146554406048989228) (lf 3441021)) (node (node (lf 7315234853) (lf 116560312827956) (lf 7315234853) (lf 7315234853)) (node (lf 5839167571) (lf 127553751547942) (lf 5839167571) (lf 5839167571)) (lf 66528305913909) (lf 13690830883)))) (node (node (node (node (lf 1106053) (lf 17046683715) (lf 1106053) (lf 1106053)) (node (lf 1071961176664260750) (lf 117660629778496) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134704470204565) (lf 1130512371275055172) (lf 134704470204565) (lf 134704470204565)) (lf 113038991888536552793096246)) (node (node (lf 42334217707533) (lf 918841538581725238) (lf 42334217707533) (lf 42334217707533)) (node (lf 1107989974220161174) (lf 8855211861385427648542) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1810525) (lf 1153049057083326472) (lf 1810525) (lf 1810525)) (lf 3482023)) (node (node (lf 99516339626131) (lf 139647641436176) (lf 99516339626131) (lf 99516339626131)) (node (lf 1441187619047702584) (lf 105561438748736) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443547845) (lf 9076897081329353392216) (lf 16443547845) (lf 16443547845)) (lf 3440987)) (node (node (lf 1466531) (lf 139648446742556) (lf 1466531) (lf 1466531)) (node (lf 14564270217) (lf 85221680922638) (lf 14564270217) (lf 14564270217)) (lf 132507192090799) (lf 810727102260609040))) (node (node (node (lf 1409392645) (lf 900827138461597726) (lf 1409392645) (lf 1409392645)) (node (lf 4362444817) (lf 131955086458956) (lf 4362444817) (lf 4362444817)) (node (lf 135804250415315) (lf 1130531064315183192) (lf 135804250415315) (lf 135804250415315)) (lf 66528440164409)) (node (node (lf 7526974222789667537028) (lf 963880284506996808) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 516157) (lf 1144001175227432990) (lf 516157) (lf 516157)) (node (lf 8523620447) (lf 828752495148056612) (lf 8523620447) (lf 8523620447)) (lf 3473693)) (node (node (lf 10256632915856606773254) (lf 6715398548333900709904) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 97926681115943860034904130) (lf 1080981566635507798) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 16040911047) (lf 3178857)) (node (node (lf 466983) (lf 98967589650476) (lf 466983) (lf 466983)) (node (lf 12249124504285601153036) (lf 1130533258775068692) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 7584211053) (lf 1143993478645571600))) (node (node (node (lf 1543577607) (lf 918828887084204067) (lf 1543577607) (lf 1543577607)) (node (lf 1482805) (lf 1015904) (lf 1482805) (lf 1482805)) (node (lf 1777753) (lf 140754334695542) (lf 1777753) (lf 1777753)) (lf 14020088513050675347516)) (node (node (lf 11745222795) (lf 1080980471888609364) (lf 11745222795) (lf 11745222795)) (node (lf 4362575917) (lf 7084360467899201519662) (lf 4362575917) (lf 4362575917)) (node (lf 193520556802136) (lf 1098979471933243430) (lf 193520556802136) (lf 193520556802136)) (lf 3391803)) (node (node (lf 253979) (lf 7527136352371890192400) (lf 253979) (lf 253979)) (node (lf 1630279) (lf 1130504670667014152) (lf 1630279) (lf 1630279)) (lf 15906726091) (lf 3252619)) (node (node (lf 1400875) (lf 112161863598126) (lf 1400875) (lf 1400875)) (node (lf 1071978770662473870) (lf 1062939682415673380) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 7852679219) (lf 12080021539))) (node (node (node (lf 110510650499205) (lf 95668451147822) (lf 110510650499205) (lf 110510650499205)) (node (lf 1499191) (lf 774704905868115996) (lf 1499191) (lf 1499191)) (node (lf 778315) (lf 1098953083654029320) (lf 778315) (lf 778315)) (lf 17249059008)) (node (node (lf 9731940489) (lf 139651063988348) (lf 9731940489) (lf 9731940489)) (node (lf 8523341879) (lf 1144009971320422446) (lf 8523341879) (lf 8523341879)) (node (lf 1876069) (lf 9076897063737167347768) (lf 1876069) (lf 1876069)) (lf 3293511)) (node (node (lf 10671546511) (lf 1143993478646005776) (lf 10671546511) (lf 10671546511)) (node (lf 48933166964745) (lf 1130538755527983112) (lf 48933166964745) (lf 48933166964745)) (lf 132507057627309) (lf 3359103)) (node (node (lf 130303739076749) (lf 12080578612) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916691) (lf 130852286480422) (lf 14295916691) (lf 14295916691)) (lf 112434528969722038816768052) (lf 14228676692)))) (node (node (node (node (lf 1597573) (lf 878301993364799516) (lf 1597573) (lf 1597573)) (node (lf 4362461229) (lf 12885917760) (lf 4362461229) (lf 4362461229)) (node (lf 9002984002601856041108) (lf 1130533261996294212) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 140204310323383)) (node (node (lf 81000834017453136398098442) (lf 1144014371850010678) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 4362543159) (lf 7379481342685233922078) (lf 4362543159) (lf 4362543159)) (node (lf 6510321693) (lf 7969633027961332547596) (lf 6510321693) (lf 6510321693)) (lf 3178761)) (node (node (lf 117108525670533) (lf 6715326490739862650896) (lf 117108525670533) (lf 117108525670533)) (node (lf 140750441922744) (lf 954873080487510088) (lf 140750441922744) (lf 140750441922744)) (lf 7449944167) (lf 3440993)) (node (node (lf 125905692565637) (lf 100066161770526) (lf 125905692565637) (lf 125905692565637)) (node (lf 7181279307) (lf 1130533258372415502) (lf 7181279307) (lf 7181279307)) (lf 140203907735727) (lf 918841536031588368))) (node (node (node (lf 9463472261) (lf 954870333990141982) (lf 9463472261) (lf 9463472261)) (node (lf 925761) (lf 117661971955796) (lf 925761) (lf 925761)) (node (lf 135804250415303) (lf 140754334449752) (lf 135804250415303) (lf 135804250415303)) (lf 66527500640313)) (node (node (lf 1171471) (lf 1144024269602144328) (lf 1171471) (lf 1171471)) (node (lf 94905178124558540946620442) (lf 783720901215895596) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8523603999) (lf 1098968476816818212) (lf 8523603999) (lf 8523603999)) (lf 3408159)) (node (node (lf 118209782145171) (lf 783705508053106704) (lf 118209782145171) (lf 118209782145171)) (node (lf 97926681115943859833552900) (lf 1130480481410842632) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7584161865) (lf 3309933)) (node (node (lf 7046897703) (lf 112161729380396) (lf 7046897703) (lf 7046897703)) (node (lf 15906480269) (lf 137998775926806) (lf 15906480269) (lf 15906480269)) (lf 132507192107241) (lf 13087506460))) (node (node (node (lf 4764852231) (lf 963864884029186092) (lf 4764852231) (lf 4764852231)) (node (lf 64324987297813) (lf 139654083887216) (lf 64324987297813) (lf 64324987297813)) (node (lf 66526963769431) (lf 1152999579059339272) (lf 66526963769431) (lf 66526963769431)) (lf 2089087)) (node (node (lf 11745353871) (lf 1080981565829988419) (lf 11745353871) (lf 11745353871)) (node (lf 4094074909) (lf 9371765740242601426990) (lf 4094074909) (lf 4094074909)) (node (lf 1892581) (lf 1108015258624950310) (lf 1892581) (lf 1892581)) (lf 3408193)) (node (node (lf 1269899) (lf 9371810759746200797200) (lf 1269899) (lf 1269899)) (node (lf 12027736550504384708614) (lf 1130512367248523272) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 62129722712141) (lf 3449251)) (node (node (lf 11745468587) (lf 131953073193006) (lf 11745468587) (lf 11745468587)) (node (lf 1974473) (lf 101165472088102) (lf 1974473) (lf 1974473)) (lf 16309182643) (lf 12214362166))) (node (node (node (lf 109960357789828) (lf 1144009973803499566) (lf 109960357789828) (lf 109960357789828)) (node (lf 65424633258007) (lf 783712105391308828) (lf 65424633258007) (lf 65424633258007)) (node (lf 1810635) (lf 8560117987306438590472) (lf 1810635) (lf 1810635)) (lf 3162371)) (node (node (lf 1543675923) (lf 95667175669776) (lf 1543675923) (lf 1543675923)) (node (lf 12953575607) (lf 864790092555223092) (lf 12953575607) (lf 12953575607)) (node (lf 7852630117) (lf 1153030369411907652) (lf 7852630117) (lf 7852630117)) (lf 3391821)) (node (node (lf 12953313437) (lf 95667980976156) (lf 12953313437) (lf 12953313437)) (node (lf 57729259970569) (lf 738675560435449868) (lf 57729259970569) (lf 57729259970569)) (lf 8855504637150434525356) (lf 3506559)) (node (node (lf 1062944631225090188) (lf 109963377180726) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1744981) (lf 138005219033126) (lf 1744981) (lf 1744981)) (lf 134706416615604) (lf 16107044899)))) (node (node (node (node (lf 1597575) (lf 107212853706780) (lf 1597575) (lf 1597575)) (node (lf 385041) (lf 117661166649416) (lf 385041) (lf 385041)) (node (lf 65426915254343) (lf 140754334285892) (lf 65426915254343) (lf 65426915254343)) (lf 1144050111280234678)) (node (node (lf 95117487743109) (lf 963875879145463872) (lf 95117487743109) (lf 95117487743109)) (node (lf 66524816023605) (lf 819742001653530654) (lf 66524816023605) (lf 66524816023605)) (node (lf 6241755165) (lf 1153040261258608652) (lf 6241755165) (lf 6241755165)) (lf 3211535)) (node (node (lf 954848892909928580) (lf 711647914283483152) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 680003) (lf 9372026963314640552008) (lf 680003) (lf 680003)) (lf 7449927751) (lf 3539297)) (node (node (lf 1026915284114751620) (lf 116558836432926) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13758980235) (lf 140754333843470) (lf 13758980235) (lf 13758980235)) (lf 16040943791) (lf 963877532305375248))) (node (node (node (lf 10000375941) (lf 86869472206878) (lf 10000375941) (lf 10000375941)) (node (lf 3691421747) (lf 139652204838996) (lf 3691421747) (lf 3691421747)) (node (lf 118211661586583) (lf 1130538761970434152) (lf 118211661586583) (lf 118211661586583)) (lf 13872496542763149099064)) (node (node (lf 9961376916589078724614) (lf 1080976073842098252) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 2056383) (lf 819749698503360556) (lf 2056383) (lf 2056383)) (node (lf 2089183) (lf 8560118002699601379364) (lf 2089183) (lf 2089183)) (lf 3326247)) (node (node (lf 118209782145159) (lf 7822230214356251344912) (lf 118209782145159) (lf 118209782145159)) (node (lf 125908377247941) (lf 1130484879457419272) (lf 125908377247941) (lf 125908377247941)) (lf 1080992019110461640) (lf 3285391)) (node (node (lf 860197) (lf 131952938975276) (lf 860197) (lf 860197)) (node (lf 1663119) (lf 1130531059885998102) (lf 1663119) (lf 1663119)) (lf 16175194345) (lf 11543085091))) (node (node (node (lf 10134560903) (lf 107213927448620) (lf 10134560903) (lf 10134560903)) (node (lf 134702591025317) (lf 6420178592157042720796) (lf 134702591025317) (lf 134702591025317)) (node (lf 12691900403601495457864) (lf 7969732104954111623176) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 141304358953199)) (node (node (lf 1140973581) (lf 1144031961552699459) (lf 1140973581) (lf 1140973581)) (node (lf 8389107741) (lf 9371810776238875213870) (lf 8389107741) (lf 8389107741)) (node (lf 1876131) (lf 8560181064089500958776) (lf 1876131) (lf 1876131)) (lf 3178821)) (node (node (lf 10537312397) (lf 7822338300747308433424) (lf 10537312397) (lf 10537312397)) (node (lf 14430036103) (lf 1130531058946473992) (lf 14430036103) (lf 14430036103)) (lf 68727060930605) (lf 3219847)) (node (node (lf 15772016811) (lf 100067638165556) (lf 15772016811) (lf 15772016811)) (node (lf 13758963857) (lf 108862053597222) (lf 13758963857) (lf 13758963857)) (lf 68727329415253) (lf 13087801408))) (node (node (node (lf 5033287691) (lf 878307492533633076) (lf 5033287691) (lf 5033287691)) (node (lf 101717107957911) (lf 918820094212669468) (lf 101717107957911) (lf 101717107957911)) (node (lf 2056415) (lf 7969876220142187741192) (lf 2056415) (lf 2056415)) (lf 3227907)) (node (node (lf 12013707411) (lf 109960827043856) (lf 12013707411) (lf 12013707411)) (node (lf 12819292335) (lf 7822338320538517733428) (lf 12819292335) (lf 12819292335)) (node (lf 107598678076773038304034852) (lf 1153051260133146692) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3424597)) (node (node (lf 12886196380) (lf 109961632350236) (lf 12886196380) (lf 12886196380)) (node (lf 14564270279) (lf 972862741059141644) (lf 14564270279) (lf 14564270279)) (lf 62129856929839) (lf 10939924496)) (node (node (lf 7449468971) (lf 12214599734) (lf 7449468971) (lf 7449468971)) (node (lf 64327135043605) (lf 1130512370469748792) (lf 64327135043605) (lf 64327135043605)) (lf 2023543) (lf 983107))))) (node (node (node (node (node (lf 286739) (lf 1597564) (lf 286739) (lf 286739)) (node (lf 104465350082702) (lf 109964048269376) (lf 104465350082702) (lf 104465350082702)) (node (lf 121510599237829) (lf 1130537659237564472) (lf 121510599237829) (lf 121510599237829)) (lf 69826975162455)) (node (node (lf 1155085) (lf 1144013272338382900) (lf 1155085) (lf 1155085)) (node (lf 9076653869361651925142) (lf 7084324430306089467934) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056395) (lf 1153030365385375752) (lf 2056395) (lf 2056395)) (lf 3326211)) (node (node (lf 29139004465157) (lf 131951059927056) (lf 29139004465157) (lf 29139004465157)) (node (lf 17114325151) (lf 918839885421969472) (lf 17114325151) (lf 17114325151)) (node (lf 16443613413) (lf 1153049062452035672) (lf 16443613413) (lf 16443613413)) (lf 3277145)) (node (node (lf 417827) (lf 131951865233436) (lf 417827) (lf 417827)) (node (lf 15638012101) (lf 1071941932861472780) (lf 15638012101) (lf 15638012101)) (lf 13503584177088541573222) (lf 878288798419763216))) (node (node (node (lf 7158066364012550996100) (lf 878301993499017246) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 532525) (lf 116561923440716) (lf 532525) (lf 532525)) (node (lf 103367511432038939215151174) (lf 1130534361642156102) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 66528440393785)) (node (node (lf 112710479093893) (lf 1144021520621748288) (lf 112710479093893) (lf 112710479093893)) (node (lf 12416630964) (lf 9371909846634584522782) (lf 12416630964) (lf 12416630964)) (node (lf 121510263619740) (lf 1153051256911921172) (lf 121510263619740) (lf 121510263619740)) (lf 3326231)) (node (node (lf 30238650327047) (lf 8855211853688846254096) (lf 30238650327047) (lf 30238650327047)) (node (lf 1613893) (lf 963886876543598676) (lf 1613893) (lf 1613893)) (lf 16577798375) (lf 3309923)) (node (node (lf 3825524773) (lf 10604216350) (lf 3825524773) (lf 3825524773)) (node (lf 59928551661581) (lf 1130522263658627092) (lf 59928551661581) (lf 59928551661581)) (lf 9372026984762366017710) (lf 107212048367632))) (node (node (node (lf 13221798021) (lf 783720904101576748) (lf 13221798021) (lf 13221798021)) (node (lf 12282388627) (lf 139652339056726) (lf 12282388627) (lf 12282388627)) (node (lf 9076770979996205891734) (lf 140754334629998) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2056435)) (node (node (lf 11745239183) (lf 1144026463994478659) (lf 11745239183) (lf 11745239183)) (node (lf 2056363) (lf 8855401020266358947884) (lf 2056363) (lf 2056363)) (node (lf 1585320401457348696) (lf 882806686598234150) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3359031)) (node (node (lf 963870386419851398) (lf 819734305072136208) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8412634141899923931268) (lf 85221278269448) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7315742795) (lf 3277173)) (node (node (lf 860217) (lf 100067235512366) (lf 860217) (lf 860217)) (node (lf 1958031) (lf 1130511269615927332) (lf 1958031) (lf 1958031)) (lf 17248952553) (lf 11678277678))) (node (node (node (lf 891795199122014343) (lf 954858784151855150) (lf 891795199122014343) (lf 891795199122014343)) (node (lf 1098979476296319124) (lf 6641602571436743295004) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14564360392) (lf 882780298319020040) (lf 14564360392) (lf 14564360392)) (lf 9408965512754617893054)) (node (node (lf 9731956873) (lf 131954482577520) (lf 9731956873) (lf 9731956873)) (node (lf 8523358271) (lf 963865986091106350) (lf 8523358271) (lf 8523358271)) (node (lf 1925283) (lf 1153049060304551992) (lf 1925283) (lf 1925283)) (lf 3211591)) (node (node (lf 10551960965571011592206) (lf 1080943083460100112) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 57729259987013) (lf 1098963530357309448) (lf 57729259987013) (lf 57729259987013)) (lf 132507057873069) (lf 3473789)) (node (node (lf 7315234829) (lf 117659824472116) (lf 7315234829) (lf 7315234829)) (node (lf 5704933395) (lf 138004279394342) (lf 5704933395) (lf 5704933395)) (lf 68727329300533) (lf 13690830915)))) (node (node (node (node (lf 1138821) (lf 17047249022) (lf 1138821) (lf 1138821)) (node (lf 130854635823246) (lf 12885688384) (lf 130854635823246) (lf 130854635823246)) (node (lf 9003002018649834406084) (lf 1130522266879852612) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 140204310421719)) (node (node (lf 42333143932933) (lf 1080963977066709046) (lf 42333143932933) (lf 42333143932933)) (node (lf 1515577) (lf 774706005379743774) (lf 1515577) (lf 1515577)) (node (lf 6510321749) (lf 9076861008551869251592) (lf 6510321749) (lf 6510321749)) (lf 3514795)) (node (node (lf 117108525670547) (lf 9371648630159615164432) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953575609) (lf 1144019866925072448) (lf 12953575609) (lf 12953575609)) (node (lf 16443547813) (lf 1153055659521900632) (lf 16443547813) (lf 16443547813)) (lf 3318163)) (node (node (lf 55528894275589) (lf 94568603549726) (lf 55528894275589) (lf 55528894275589)) (node (lf 15638012041) (lf 137998239055886) (lf 15638012041) (lf 15638012041)) (lf 16175194343) (lf 878301992559493136))) (node (node (node (lf 4630618117) (lf 918821190502998046) (lf 4630618117) (lf 4630618117)) (node (lf 7583834157) (lf 13691191372) (lf 7583834157) (lf 7583834157)) (node (lf 119311441748119) (lf 1130533263338471512) (lf 119311441748119) (lf 119311441748119)) (lf 66528306077785)) (node (node (lf 7527046280383705464964) (lf 1080973874818842696) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 499739) (lf 6641611587432091074604) (lf 499739) (lf 499739)) (node (lf 6510338079) (lf 882795691481808932) (lf 6510338079) (lf 6510338079)) (lf 3490077)) (node (node (lf 10256777044238822162438) (lf 7084333429808762830864) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 97926090784102505085681668) (lf 131949717815408) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 16577781959) (lf 3211625)) (node (node (lf 319497) (lf 100067101294636) (lf 319497) (lf 319497)) (node (lf 112713566560397) (lf 1130537656821645332) (lf 112713566560397) (lf 112713566560397)) (lf 7584211049) (lf 1144021517400522768))) (node (node (node (lf 2617319431) (lf 918828892922937388) (lf 2617319431) (lf 2617319431)) (node (lf 64325255864371) (lf 17046683744) (lf 64325255864371) (lf 64325255864371)) (node (lf 53332287348821) (lf 7969624018563054534664) (lf 53332287348821) (lf 53332287348821)) (lf 14020088513050675216444)) (node (node (lf 96217938911367) (lf 116561319788628) (lf 96217938911367) (lf 96217938911367)) (node (lf 4362575901) (lf 7084369475098456277038) (lf 4362575901) (lf 4362575901)) (node (lf 843843) (lf 140749836845094) (lf 843843) (lf 843843)) (lf 3522875)) (node (node (lf 1286299) (lf 8855301925681393827856) (lf 1286299) (lf 1286299)) (node (lf 56630687899719) (lf 882790748243132424) (lf 56630687899719) (lf 56630687899719)) (lf 16040943787) (lf 3309943)) (node (node (lf 3154485291) (lf 116559910174766) (lf 3154485291) (lf 3154485291)) (node (lf 1679561) (lf 1130533259848810532) (lf 1679561) (lf 1679561)) (lf 16577896691) (lf 12080144436))) (node (node (node (lf 79174032212100) (lf 107214061633582) (lf 79174032212100) (lf 79174032212100)) (node (lf 31339772796951) (lf 774704906136551452) (lf 31339772796951) (lf 31339772796951)) (node (lf 104576584825608356753915930) (lf 140746615472136) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 141304291786944)) (node (node (lf 1187981) (lf 85771570872336) (lf 1187981) (lf 1187981)) (node (lf 4228243487) (lf 1144009971320455214) (lf 4228243487) (lf 4228243487)) (node (lf 7315726437) (lf 1153055657374416952) (lf 7315726437) (lf 7315726437)) (lf 3457353)) (node (node (lf 14966579351) (lf 1143993478646038544) (lf 14966579351) (lf 14966579351)) (node (lf 57729259986953) (lf 140754333794312) (lf 57729259986953) (lf 57729259986953)) (lf 130307497500845) (lf 3383707)) (node (node (lf 95119165653132) (lf 12080611380) (lf 95119165653132) (lf 95119165653132)) (node (lf 16309215443) (lf 138004682096678) (lf 16309215443) (lf 16309215443)) (lf 134706483601589) (lf 14362001475)))) (node (node (node (node (lf 1138823) (lf 900827138327379996) (lf 1138823) (lf 1138823)) (node (lf 3154485265) (lf 139650862661696) (lf 3154485265) (lf 3154485265)) (node (lf 9003002017000365523092) (lf 1071964473856475204) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 140204310192311)) (node (node (lf 95117487743115) (lf 900827140743299136) (lf 95117487743115) (lf 95117487743115)) (node (lf 66524816023607) (lf 7895990176750040891422) (lf 66524816023607) (lf 66524816023607)) (node (lf 8389369941) (lf 1152999579327774732) (lf 8389369941) (lf 8389369941)) (lf 3178765)) (node (node (lf 117110136348821) (lf 7084261372214724771856) (lf 117110136348821) (lf 117110136348821)) (node (lf 565315) (lf 8855401035659521736776) (lf 565315) (lf 565315)) (lf 7047274567) (lf 3473761)) (node (node (lf 125906229436549) (lf 105563719991326) (lf 125906229436549) (lf 125906229436549)) (node (lf 5167996939) (lf 1071941932995690510) (lf 5167996939) (lf 5167996939)) (lf 16175194287) (lf 954842291477438480))) (node (node (node (lf 10000343173) (lf 963857187447791646) (lf 10000343173) (lf 10000343173)) (node (lf 925713) (lf 131955623329876) (lf 925713) (lf 925713)) (node (lf 119311441649815) (lf 1130533264412213352) (lf 119311441649815) (lf 119311441649815)) (lf 13872496543863466164312)) (node (node (lf 25840603766799) (lf 954875276826345507) (lf 25840603766799) (lf 25840603766799)) (node (lf 1564851) (lf 783720901484331052) (lf 1564851) (lf 1564851)) (node (lf 1827031) (lf 140748494520356) (lf 1827031) (lf 1827031)) (lf 3490079)) (node (node (lf 100615985488007) (lf 783705508321542160) (lf 100615985488007) (lf 100615985488007)) (node (lf 117111747322053) (lf 698136016694919176) (lf 117111747322053) (lf 117111747322053)) (lf 108807751488355205487820872) (lf 3162479)) (node (node (lf 7046750217) (lf 116559775957036) (lf 7046750217) (lf 7046750217)) (node (lf 8707854107422429315212) (lf 1130511268676403222) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 141303419363565) (lf 10940039198))) (node (node (node (lf 4764917767) (lf 1080958479508570156) (lf 4764917767) (lf 4764917767)) (node (lf 101716973740197) (lf 1015928) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332287332425) (lf 738665108229881864) (lf 53332287332425) (lf 53332287332425)) (lf 14093884496544902529118)) (node (node (lf 6420178585566483398790) (lf 1080981571400237142) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8389107765) (lf 7379562416274619760686) (lf 8389107765) (lf 8389107765)) (node (lf 1925349) (lf 140753461166118) (lf 1925349) (lf 1925349)) (lf 3506497)) (node (node (lf 1286173) (lf 7822320286348798918672) (lf 1286173) (lf 1286173)) (node (lf 14430052551) (lf 972862740790706184) (lf 14430052551) (lf 14430052551)) (lf 68726792478797) (lf 3506553)) (node (node (lf 11611234443) (lf 11677925422) (lf 11611234443) (lf 11611234443)) (node (lf 1646737) (lf 138001057775654) (lf 1646737) (lf 1646737)) (lf 9224480056519836713138) (lf 12885426211))) (node (node (node (lf 109960827576454) (lf 1144021519413788718) (lf 109960827576454) (lf 109960827576454)) (node (lf 65424633159703) (lf 9371729701549977747484) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056413) (lf 9002839845076273135624) (lf 2056413) (lf 2056413)) (lf 3187075)) (node (node (lf 3422724115) (lf 98965710602256) (lf 3422724115) (lf 3422724115)) (node (lf 12953575599) (lf 864790092823658548) (lf 12953575599) (lf 12953575599)) (node (lf 7315693637) (lf 8560262135479863541828) (lf 7315693637) (lf 7315693637)) (lf 3457357)) (node (node (lf 12953313425) (lf 98966515908636) (lf 12953313425) (lf 12953313425)) (node (lf 57730333745161) (lf 85221546704908) (lf 57730333745161) (lf 57730333745161)) (lf 1067481769849749676) (lf 3539327)) (node (node (lf 129753983254668) (lf 112162400469046) (lf 129753983254668) (lf 129753983254668)) (node (lf 64327403610181) (lf 17181138982) (lf 64327403610181) (lf 64327403610181)) (lf 134706416484532) (lf 16107044931)))) (node (node (node (node (lf 1204363) (lf 1144003926019784732) (lf 1204363) (lf 1204363)) (node (lf 925743) (lf 131954818023496) (lf 925743) (lf 925743)) (node (lf 48934106488855) (lf 1130522267014070342) (lf 48934106488855) (lf 48934106488855)) (lf 1112522164304265398)) (node (node (lf 95118293082253) (lf 107215269396544) (lf 95118293082253) (lf 95118293082253)) (node (lf 8120639541) (lf 918821193724297246) (lf 8120639541) (lf 8120639541)) (node (lf 8389369885) (lf 140747018125326) (lf 8389369885) (lf 8389369885)) (lf 3244303)) (node (node (lf 954862087049461892) (lf 9371657637358869921808) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1614019) (lf 109959485259848) (lf 1614019) (lf 1614019)) (lf 7449927719) (lf 3162467)) (node (node (lf 1026919682161262724) (lf 117658348077086) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1925323) (lf 85222083575828) (lf 1925323) (lf 1925323)) (lf 17114718439) (lf 107212048171024))) (node (node (node (lf 11074117765) (lf 107212987891742) (lf 11074117765) (lf 11074117765)) (node (lf 92487031301390908245950482) (lf 14362083414) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 135804116066455) (lf 140754334580840) (lf 135804116066455) (lf 135804116066455)) (lf 1024123)) (node (node (lf 9961448974183116652550) (lf 112161125761100) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1466539) (lf 7527172396562072010796) (lf 1466539) (lf 1466539)) (node (lf 1826975) (lf 9002839860469435924516) (lf 1826975) (lf 1826975)) (lf 3195179)) (node (node (lf 819742003734659206) (lf 810727105817378832) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 117111747289221) (lf 698140414741495816) (lf 117111747289221) (lf 117111747289221)) (lf 128108541542600) (lf 3309935)) (node (node (lf 3825508361) (lf 11543707692) (lf 3825508361) (lf 3825508361)) (node (lf 1827015) (lf 1130533258909286422) (lf 1827015) (lf 1827015)) (lf 17248952559) (lf 11544059948))) (node (node (node (lf 13355786375) (lf 1144021519279570988) (lf 13355786375) (lf 13355786375)) (node (lf 134702591025301) (lf 7526983236581629083676) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441764553) (lf 8560027915313891016712) (lf 119311441764553) (lf 119311441764553)) (lf 140204310388959)) (node (node (lf 1140973577) (lf 131952334995552) (lf 1140973577) (lf 1140973577)) (node (lf 1564735) (lf 8855337970971087274030) (lf 1564735) (lf 1564735)) (node (lf 1990887) (lf 9002902921859335503928) (lf 1990887) (lf 1990887)) (lf 3195205)) (node (node (lf 14832345237) (lf 918813497142902800) (lf 14832345237) (lf 14832345237)) (node (lf 15503777927) (lf 1062934733338279944) (lf 15503777927) (lf 15503777927)) (lf 62129722466349) (lf 3375485)) (node (node (lf 8633859947400709554314) (lf 105565196386356) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16174915729) (lf 138001997414438) (lf 16174915729) (lf 16174915729)) (lf 68727597867093) (lf 13422362659))) (node (node (node (lf 9597722763) (lf 900827139937992756) (lf 9597722763) (lf 9597722763)) (node (lf 135802102669463) (lf 9371864809538799108124) (lf 135802102669463) (lf 135802102669463)) (node (lf 1826971) (lf 8560172030501967134728) (lf 1826971) (lf 1826971)) (lf 3260675)) (node (node (lf 12013723795) (lf 112159850332176) (lf 12013723795) (lf 12013723795)) (node (lf 12819292319) (lf 7822284278442500816950) (lf 12819292319) (lf 12819292319)) (node (lf 15906709733) (lf 8560262136579375169606) (lf 15906709733) (lf 15906709733)) (lf 3539285)) (node (node (lf 12886196368) (lf 112160655638556) (lf 12886196368) (lf 12886196368)) (node (lf 15638012103) (lf 1130522263121756172) (lf 15638012103) (lf 15638012103)) (lf 69826572574823) (lf 9664225296)) (node (node (lf 3154436111) (lf 131953610063926) (lf 3154436111) (lf 3154436111)) (node (lf 102762974726248130400632900) (lf 972878680487821339) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 69827109511255) (lf 1597560))))))
set_option maxRecDepth 524288 in
private def p22261 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b6c35846f78e361c62368c71b0df11a1e36886868d071c3c34146ed8e1e1bb2352c70f0d4913f63a184fc8deb1d0c37b46ef8e861bba361c7630d850ad63b182b48de71d8c37a45498ede1522237c76f08dd1b1e3b786c68cff1cf433f43998e9a0e6211fc75d047d074e3ae81d28d7f1d6c35f46758eb619d22a4c7310a9113f639584fc89a71ca426946f18e4e134a366c72509a51b1639184d288df1c2423746c38e1611ba1ccc6f307311afe3788398856b1b3415a423f8d8608fa33fc6c5047d074e35f81d2801719fc005467d8cfa002a33ac67500151a0e341800a8d0f1a1c005451d80aa14726e5c05d1b6936561b68d948baf191c2eb4ce380b2338a33dc6450cf50df6032837c8203054c08041df8316077a330c6450cc1198e32286628ccb1914332419f8312067a0cdc189033506760c4819c868b0c7c1a2434b863e0d2a2a8c6490aa10d8619083608497063412543f3864a0fca0ccc189033105c60a881708e3f0b7438f4347863e0d1a1a1c31f068536ee25e8dba8e7314bc39c4d878602361a059c645016535d618f8d7487670ecc1a34dc9857e0ae41424dc78b5614da6e2c07b017d348617e8d208d7b1b4435e4dc38902112a386c7130df71d8c37d440b86321c32202c40b08090cce18b83329b83141c6a743518a2e0d423aac0cd004d1c3620f83528e07109c23787030eaa1c326dfc313055536f62a6848a9b7716946bd44038806122a1e5c3cb09151ce61908065087e0d82390c58909a61ce43ae87209aff12b46bf4db988ae28e2003c51b000d367627c83fd0bd91a6e3ad869a8e771d3439d475183ce13dc1d38db08e9700dc03a46cb82da0502353c4bd1a4d18363b786cb0569001e2a2860d0e961d443ae86d10e421a9c2698007025d11761fd845c8833367405f4415882a11cc20c4349863e0d226dbc3a71b57079c4da46df8dbe1d7402c8daa9b6b00d4075806e9b6700d4075807084ff09fc1544db18a8a15926d7c4b70915147628e83509b5b057401e80ac9b2b01446ca46e38eba1c84269443d887a1b8a6d5c6e719c515d62a585749b530c5c01583329b4f369c2b841dd83ba0b22224c02b0891365618c8521083a0d4a271c52b0cba3654219c4e30b4d10be219842f0915369e27185f288930c5c27c83f70665111e223847b089136961f484449b47119c1ab84628db30c7c36c4d8f807a05746c74da18a4210941a9428b80ba01d2144c289056e0a2a6cfc03900be01d26cec6bb0d3f1d3434f4d9b8022003409f4d53829a190425682f30cb21adc0b445fb896e0d5c2204147860a354a0a1c1470032050a2fbc5fb09b217da360c7430d812c2e2f085e516151016202848a80ff01fc0554d9985fa0a0a6cbc07f01ad1886322866c8c3b187426f86208eef0bdc6ad47738eee1b3e15a86db0d9d1b263b987550d91180e30185ff14093656295865d0c35364e0f881f703ae02b26c8c27f0885363e03f80ac8baf0fac2eb47458eba1d12686c18b03ae009a676c01b09d5338e291835186320d4231ac6350c6218bc671463599da18d46864941863201641a947478e7a1d1a49ec24105911b9637289410bbe24f2372c5e10bca259234ac6e50eb61a526c6c1d5040d1bf61ff87650eaa1bf23b0c5250a751a263b086890e26131a3a9c7650c721a2e34587529b17124c3254331862e0cc26c4c75b0dc9193631f864c8c9718fc325408383aa020c06b40b389820c1c33240b18162003c0594d878c8a12e430b86629b0b19042ff86569b070b6c2b186509b031c6438d86d68cf70bec3324079831200e4287825d033d01de03c800d00ed19e6005867b0cf135fe264865b1afb1db43884d7b860a199a1bec32106f9092612482c89af309041424707808a047a340c6810e0e11720b1c14f02c535de07d81448ccf19143334749863e1d225ccc31f0312011c013474986960f3c1a447378942122a342c5890e5a1d6c39b443d8d0a1d221dfc3b9077e10f42454b9797322e5c2454d758a22011c1a34d738e1e1b8a6b8c16d027e007c06b437d886e0df41b04d6f87f2286a6b6c0fd059102160aa80849a8b1cf438346b39a8a1aca6b0cd610d6535ae2bc820c8d271acc3498d698e2213226b3c0ff027d35962d28d6381aa08326b0c76f0e21357e08a810f004d357606a8d5b83aa08326acc4a10821355e1e7897c9aab351c2644d538c8a12f42d286649aa31b8434cc74d0d311a8639e86a08e671d343994d4f8b9e17ca6a6c75d0dbd352e399874d0dc11c06388876f0e01352635587129a8f34643894d458ede1d7a382c71b0e09350e34587029a8326a469fca1702ea263256bc2e705e22b5a69ec5e105ae193a69dc1d50411150e26a861a8a83150426a85429a7313343b44d37810e34d62a98d2e8e8314ac30d468d8d1a1d02691c2d91a4534ce3b6875e9a5b0b546964d31831606341644d2f83aa07ca38fc63f0e3d34b631f849f0bc2193a695cd1b061934a636a86ab8ec61aaa693c323064a122a692c1030bb2104a691c49f0aba1942690c2411a3f07541644d1d8296127c0ac4d1b9a321b5238fc49f0c9d1b6628683488d231a4436c46778cee1c7c2694d198ec61d8268bc6d31a2b1dbc35946b78eea1c6c35b476d8ede1db2357c08703e51a3e3b6876f0da5133634786ae8997053425782e502d111a626684690995) (ReplayFast.packedGroup 6 0x348a424c2c50576082442447358e6a35cc198425587fa095455c473f8e7e011c01d8b428e7f2d3c01c8bc48ddb1bb439f484f895e3942424c84f109239b2427c849109e2dd40d28b76909f11e4244884700760edc16281f310922e140f1803b0b5a2e1c4278bc4970f00ec0d289b5074e2f625c2cbd1034a2fb25b8c3a71369212616281f30912054c23c815517320edc4248c171b6e2e1a424c479091205540a98b99076e211c01c82c503e621245998857835e2dda424c5ad03ce2124427c3a715662b1410e83d9124921265a781af17b1211e16281f31ce6212416281f305762dc410481e3108e2e144278c4104022fa2427c847109e0e9c42b8b8c972f0c841e6485782a605540a880d707b20f5c5e6802709ba215c1a38b96979b0c7c42c8b978b5a305a5c2c847170e08045bb41e383c639a45c24b7190920b140f982bb041239ac5c6884703c62dc45c241e383c6079c5e64b8d971a080c0ff8bec971b122423f8479090a2e341008b969cd705540a883d301ad212616281f3057621241e382071cd52dc65bb8b7116ea07fc0f288469cd7054c0aa8e7503ce211c10f8e731cd639dc01385bd10ad39de2de88589ce7054c0aa8e729ceb2ddc0d281b116ea37645c04e73833a062426d80269ce30b94186484f82a605544278851004d39b67368e6f834a06ec5a34e6d978206bc5a14e6b9cd606f40d88bc09cd72f240d28be49093054c0aa8be91092009c0c48e6a90930b140f98be9109239ae0d28bcc9093136c0ce484782a605544248847004d39a60f28b74833709740cd4e678122056a4adc45708b2256a732c5090a0e103a731c4931a561942730c1330272009a72fc4ad0c82052c24a86c29cbb111c22583e908cd396e25687651cb335f42634e57892a39223b2c2ed0ec9395624a8e491a92131a1e5c4951c92352426443498a1a0f2c1a48e53814e058a728c16b1c9f35842634e4d8eda34541798e3b02d615e405a83cc9b8712dc6e183cc9c970fa425b835708be17ec2218d538bfa04846a94e4985b202240ad45758b7215d2723c4b706ba0f32107c5a50417083c15c820a9c8b031c2cb820c8e171244344870a9c87165418286649c8317842f28b149c7f124c36d4e3d87e2040271dc2f3096a196a71cc4b90cf5137e1d0808484f3040c13c443389be10ca71bc49b0ca11dce3208601047a1dcc32c4d6b816a35aa71ac4bd0cf50a1632e82849c67123c22c84c29c63040c2004765895a1d92717c5630936194a378c49b0e15114622885df0c7103061d080c101091a0e34186f09c5b15ac2b384ea9c3312c470c4e2b85ce1962714c2d70bd2193a3abc6f70ead388e04e8e229c4f075406385a5060a0832712c5810cb5388e04b80268da317f409082888d9312d46fa43a98da20ea213dc27b0d921962710c595060a082270fc76d0cb538761238e1b87da040237fc6b10dfd1d6634887589c3317fc32c4e1783de142c0cf4e1587d2110a13cc5d904cd06860d082789c2715b405181f29c230bc41798a949c1f11542344e0d85e61964705c6b702d538262a981f29c0f1dc4702cd190db5380e1348e01857e07c26ffc2b903e137f624b85df0c9d37ee23683ac9bf3177c38f4d339a66193a6fbc6090cb137d617687658c021962128c23d0c1907a612881e887570eac37a86ac8e0b1c143ba46d18da21da231ec7650d1618f2684c5df1a111d9e3b386f5075937ce0f781d90ae137c60218198850f04842fe82869bdf141401c819c81fb03f41254ded8b7a14f239ec3fd0e7937ae288838507651d862de87609bd300fc0ce4de5808637926f3c0430a1e09840cf434b8a22011c1a5443181f6096c08f442b886210ac245450386f60eca206c503070e0eca1e5c04508190ece02083b287930f241e5407f82ba038c03f4de58a0a378e12d819e9a27140429c44fb89f60cc266ac241050d323e1c58540870714a41c1853e8d2b344c64781af19a901ae34a806a9bc30e346ee4ddf8cea1a5c0494ddd81e201da1aac41b06a9376e07880709bb314140ce4d1381e2344a6d7c3e91b5d375e0ae817a9a2701dc1c78d13036233526eac03500e1374e01c81f69ba314440cf4dcf842a23ca6e6c38d00ed1a06288819c8817102c20f86810dd5368625b8440881300e403744038812100a205c0570815361617a83149b07131c36187129ae31cbc29b4d51897e05c22a7c54f0102077a69eca5108aa2902691c4f700f600bc0f380931aa20cc2671c52509fe16d62da853a943b1404293853a8edf0c04164476380ba01ba3aec5090695097e12f840e8eb71154481475184e610844fd474d9b12338a3a1c11102011cf627c83328e6312fc17f81708833148c0ff84188cfb19f405f472b84860402394c24702011a863508cbd036232b233ec69f0cf91b663968536881b103436c4727898205c2392c39d01091c8e22a8a1c8a5b14b41b046a1838e06b465944198832068a005c6a100151c6e0308d7087670c7c1d947198b5a1d42387c3191b411c2e31f8d828e1312c46c24159829605620b5c14d02d5194e31f865282b7052c0ad432d862e0cb2197c317065d0cd618b833482d305340b44167829a059a0d1c18303450d4e18c83528cb3190432c46578c82195a37cc63f1a451b6e31f8d3c8c9f18fc327435586320d52328c63f0ca1196e320865a8d63)) (q (ReplayFast.packedGroup 6 0x9a5a9c4a502c5187e2ec82688ba318545a9443b8c8a35ec245852f0ba210ec30f4b73848a0b225b8c0b702d5136626c84d50c3d163e2c7826896d7349c6864b67803e05125b1c5d109d52d7e12b82c896b71304183866696af045c0b145a18b4213aa5a9c61109d52d3e1708d2a96971a441864b47896605aa5a1c6ab08f12cfe05481f296770bfc1644b37825612cc0b44b33822e02a40b14b318ab638da569c49f1c912b1637c849f1a7239222c7c2bf03e9162e2c5858f09d516460c981d503e116362c6859109d52b0e3208d7e95830dcc6b74ab985a2398a1a4c50d06912a2e1788e2486ff14541bf433584420cd2391c0dd15711b2e03086ca8c87116c39145498c86152233fc1870cfd08fe0c3823e83a706140e9439986360e62535c2d91515249e25a8a6a89f70bb4493448985ba1222019c03309f51cf624b8e2888930dcc224470f80621cf231ac2db1c5d015e02b870e8c5318d4311862b0c523382433c4bf10cd1a060238680957f0bcc68a876d096a29ac0b485fd02421112559c49109912a2e24e8e66822b04540b14a6b85e6196213cc2dd093e1aac68c815904f21c7a493c4b11bed0d261a184a50691249625a8d150eda05a4139865888f3127423c4867860603540b84857895a131a426c6690cf521263398146908f053c04f8d2108ee058a39fc4ab092a131a398cb7f16fa122a393c13b0e61002e03d802d00151ba62578641099235fc38885791a2a1ddc05a816a8d7f131c33acd7d0cb119c617e82068b73130418386628aeb164c05944ff85a237f2244c49f02b512160ad86b10ed6194223fc69302d511e6045815a87cf0c1c39343b181c6363a1bfc4ef1b8d0dee250839b1b5d0d5602e8d768577141c6d3425f803a33b20f3c37b0291078e6aa865082930ec46ba410b83c600ee0a48355029200ec0858b5b023a079a0a4c14909fe0dfa0a4c25f057611fc292866708f2047401d810b02920f9c2e083130ce10f9e23c803b023a0f9c0854149835e052212fc4ff04bd047601f811c88f300ec736443d887a367208ec50b03da067201dc03b071e377201dc11d0076300c0d68be4823b00ec0e381b117a900ee244847f0076047402d805f00ba2ecc0d88bbb19c60f3208ecdb5005100ee01d800d006a00a201dc0f10076048423f8479090a01dc1c6838f0702110c08e84110b7206c46088ba9184215d461545b9890a11e4208847f0242110c5f08bdd17b22e7c2bac41f07f228d20f1cbe903c606bc5af40b1858a053c0aa80ad016200fc0f84419896a05aa1fdc49f05ba19421f3c1af17ed0e0e68b830c86ab06bc0e48be4829307145ea410b805200340a482c507ce0524014810b166e018c03084ff168e0b1415d8ce316c60824100835506ff149c12f414982922d6a1aacb3f168e2d4c23f82bb058212145b5828d0896109413b8ad282172d1c08581b116b5042e014835516a6019415d80b5058a081c5a381ff0706060c59f8b3300f6012c006841909fe0dfc0f7810b033d0e0e5a381ad1695042e1268479090a0e0c6f2825d16ae2cec2098b6707f603d401688670017002c085441980520b1400683e783e60dfe6ec8e6c86ab0d34599807b016a01a4014804b02a22d1c03381ff0a46106405f826d0d3e050c374835484bf170c29d4069829e03642ba403b8a1200ec1c480688053078c01442558b2e08220cdc4b51c1900a60cd825f0b720954244847f005214a41e640298b72095401485c309fe0f9c1bf853c8b730554162825505760544074820901ad16d60a7857582a205ea1f3c48908fe0f3219ac2150446249a12ac0290b7209541f383348a8f0d8c29c43e789fe15d429283cf0a710cd60cd825f866a2d6a12ac19b04be095419ac1af17c9095601482c504aa07ba12fc19b00520b140f78b5b04ab149428585b483cf06f45a1405180a20d4a0cdc1c9029306c45a3411d82a6053c23c8485023a097c08d406b80d61c3a036c509070a01a61d88346805300a403481e316bd01a601481af17d100a642382c503e6122423c884900d2066c014803b076e052403681e70e7e0e3c0de8c1083cf079c1d38925043a08dc55985971589052623c803b09120edc0cd81e716e200ec39f81bd182216f42a04029858a07cc423884900d2066c01483a710ad00a60348849108e0b140f9819b005205241e08b5316ae079c12a8856812701ec06e809284ab122423c832706ca0edc55f4149908e212403482c503e6066c244847904aa0c9c1d383b70291095639f8b4f070e06f45ad4149908e212403482c503e636ac0cd402980d20b140f988471092078c598844d0336079c01484890292053c23c815115820c9c18b84f7074e0edc4268a6b15160f1c5618b37095e1254262807b01ba1c4404986970d320f043708b53066a095433a83e708de151c35f4ac1908e01a40f188579cde1cfa12ac055078e2cda0f1c14f02a203c40bd419b966600ec01c803703c62dd40de8b81033614941c785bd1a25066e5b98b7516f611e41608485171209a420b825480d3215c424884700d2066c56081c9078e2e42560c1c91582304402381bb17912b0607083691571066e1e081c9184101a60348e6d03ce211c16281f30912054c23c848502aa2e640218505076e07145bb819b082e06bc5ec8b9f17e20e9c1fe8ac096ef06bc5ea4ab9874e) (q (ReplayFast.packedGroup 6 0x3bc67768eef843623d2776c221045a26aa775c3e702620e841e683d50e71109e25584269d03164c74081730cd23b9a3abc75708d139ce21f8e731cc12d9e00b8b669dd323e44858901121213fc2ef8459052e1d4a773c9b11392085c47d4ee58eda34540ea82fd17c13b4e0bc89049bef3b4c5248df71dce0bdc7724ee7843e274a772c0c71b193b4e524822b1375168e2d1820a979b0b743558d1909122f340438ed29bef3b8448245d38a1e17d2140ced70ba613aa00cc0191bed03fe2518410803f0a0407f4019803e006406b4b639a4e2d8c24545d384be008c06b40ff81fe092e2e9824a9dc70a4c67741158946029408a4ee1846e29225b8c2f116e1369625d8da49d7b0bf475e4abf896e2afa76fc13b10cd3b7609c8edb86ba019a76cc2d10ca137562518dae815f02bc6ea4b3f8ada2cfa754c4b71d513b5e010801b01ad3b5623184391d913b4e2a981f684a30ba41284eb585ba3ad22eac5d507e2092a768c2911d6d3aee17b8eba9d9f0bf435b4ecd85fa34ea765cd150eda2f825a5ceb91a721cf2129c25316953b261e38d509d8f13542d34ec585ce305e14e830c8ee71b4c3b68e1883371804176814d096a066c3b980b5039a081a2f1c301182d176e2ed85e309a53b0e29484ea8ce319c41058285857e0a126ccc16702420a246cc865d1719094e16e82528d0f0414083868697cb19a45f24ec1807e14140cf4ebf8cd2051a75ecd150eda0a1c15f8be09d77075469b87710d6a2f8275cc2d5093204240ac4eb785c20c3269bc2dd093e1aac68c8d369ba30bdc6e84be185e62f8275ace671a722cc259bc2eb166d3ace2f08ad29d631d7c36d4dd18b4a34ea69bc4891a6e194268ec0471ba1094e3558d191a3a094c38f4eaf8a0217d2329c49f05ba194c2444ead837631d2755c325063e103a6b2c03f007a098a2d0c3031ac9166e2cd85a09d530f341ab83e28a9b15341e64ea784ce010c1324ea58a56082a73dc15d1cf53a8e17b8314815f005c00680ae9d4312d41798168924b0bcc492441985e6106274fc4a1076e120420b4e9d836a31ba74dc4c101aa219c2d28dbb1d3338941e787389d2f076c04d872499db33b45074e9581aa3a42749c579016a082a748c59704153a3e22f83e9066e3562746c19704d53a2e0c582089d133664030820a9d0f0e7c6d74e858972199a741cb57022e39ea705ce3b05e612d47054b7f96fe08a44dd4e5384c639e40ce459d8a1615ca0eec64903b909d62ce85a309d504de3b68e530c820bac0a68d150eda106413a80b50c1a07341064131826e04c4013427585da12d4493827502d13a0606a820a96e7191c5b94bb3894a2eca2a1c5cf0a8617ca382c705084d39fe1f8848a9cfb17f431b4e7b9cf237a41314287896a0bcc68a876d050d39e6131850f04cd39de2fe844a9ceb0f542334e7387420f3259dc241167539be16d8dfc9cd70c5417c817a9bef018409f4b9f85f61992569cb9f15a5194e358865298af0bec6fb41c198ca315c0e08c6a9bff120c23b84109bef19a43324dd98982349a6bfc5251bed34a6694830c80df01bc01a8d7e82df05bc09b813116d5016e02d820687630ec41034d7b9bfe0c526aec1911ab92dfe5bf8dd905ee0c0c6bd4e6981320212733c2dd08f1398e0e281c9035e332a729c5791c75366e16e8d1c8aa338b42a884ea97e30bcc25a8bf11c752dfe5bf8d9b1cc60a8c6ec8d3b0b4a394a731cdd9062a34ec2d285970cd5394e7298a4e8d6f0bcc35b4e5393fa268417586b69b3737640ea8d9a8c3f0b7430f448585ba127c24246538ed6194a037c03500dd39265c28d509c6f05d44c24e2f969a071c5ae4e2988e211d41e64e2587360f32706c487079937de29386668107020c6cb81f29bb308744e94d179a2e31ba599c4a31665371e6058c3f03962dba6dbc05b00de003c06b43f387e6122a259c4b305e613ec0958bf09ac70bbc6b14dab85e238626d3c259059136766678c6f037e32da219c52b0866186a5bfcb7f141d366e06a82069b1f018404146b783aa081c69d80b50af21adc20c405d80ba1d8c00881449aff005c0564d638b022dc435bc6b71c752dfe1848d6316fd35ee06c817e9ae7366c3b14d6f83aa300a6b5c3031a3d16462b585909ac703646a581d502fe300e1818c029abb02940f74d55857e098a6a5c22113a52d5e2518b569a4712dc180861718211b6633b86d89a2f318c0d58c8c9a2703640c0461f9a3a1c7c081861e99db0a544fe4c4187aa01da615c2bf04d13086168864e982f185c3334c118b26199a601c5971ac519962c9866497ef0adc5c64bf18d6e05a2143c927050e05a25f6c47309020eda5f4c18d16e92f962ca80b297b30b9c5ec4be19c7635ac20c4b778b4a2dda5eec64903b20b225b8c4b516e12f663af876b17ab24945a54bd180b601ca5a9c0a916a5199625e8664970b03445c24bcd893e19425e4c2ef02d51d560698754978b054c1218d1e9777127c16e8b9f02b1032606780c89767044c7294ba9816e0bbc5a34b9f9a721c7a5ccc4a31a4d2e5e2f982668acb352c2b24b91821a044c0134b8d857e08225c4c2bf04b207ba5c3c11703012e1606580269703021c2444b7f847229225bec2bf04c90326064802691c30c8c5cb443d887a1c3a46fc8df11c213aa5bdc5a502fe2dde1828d5c8aa30e7c2a84b758486) (ReplayFast.packedGroup 6 0x2f9c13b82c7057a0f041e18c3904222e4c10289c681b714bc15e82c30519013e2978c3d0ba630ec2e584f9062e0c9c032837d086e14b428983c317ce30e45c98183009e08146bb826d03461ae435d86e30d3e151461b811d1706036c6e24d7788ee120c6bb841708c12c4e60281b317cd155e1fb8b128003155c00086e29e8f010c218452f8c8e19142974f4586ce1c3a297c52f086a18627a1c4f306ea36a2036c047058e01b22e9c64704ba174a6f5c3130c4101b66f5806d03e5140e2888f430a062e0a7a1c2c7010e079c0f94f419e6e30a279fc5c71e693cf62e38b6e9d87192432383211d853cee1b7837518193ce6616836f16b13cde60e836916dd3cd6322866a989b302c3158c4c87670ecc0f9474d8e9a2f9a5fecbfd00b22f5a5c7cf3503622e3a79acd8903622fbc28e8bde9e67308c609836916b913c627984f118353cc62ad81e281fb096407e4f2f857e081a75bcd811d6d215e173849310ad3cb62c08ac29b6702dc6d94f2b85b615740f14db3895e124c23f4d9d895e078a65fc2971d6d1cde1cd8736997300ac27b833292830e346d947358e6a25046434c639b3a06cc0d38c62928333d41b98d008e6b1cd4645836919f11cd61b2836d1901148e29189408e330e9c01787350e31329668783fd194931de65f8cb907ee32ea4adc4ad12b638aa638cc7107ee31da794c10308293c9e25784c91afa249a792c4ad0ce9399624f84c31a8e1c7a6dece650ae219246de485785a2215c35f87130e3a34643488f239842189c1864bf78ea630821d2c4590bbe126c31f83e5095638cc38887130df634641ff864f0c960abc1d2846e848b091413a8bf69e433bcc36b4f1f892a23ba78ec2f31c31305e1658c169e3712ac22a84c69e330b540ac4f1785e21afa78ac5c50cd538261628e0902151ba617986e89c9b12d472641e38926078a694c2cf1a51387e2568e1f098d336e21b8cda95ab0b9c17182e115a93c4e4d28455133d36e622d8db89e230b6c3274f0f8926125440e48cb919622b422788aa9197114c22b88ca9a5334a40ad4aa7895a12bc2558aa69e1b02dc7284f0b895a12bc48f4bc99a721bc2357c6ab04f2122415f86ae959702dc5e44a719596399c5384e79896e110a66ec47b1cf1336e0328360996732cc2644c958e261322629c413082217c40208346989f0bcc5614be994b2116c51248fd989e314c0708c948aa32fa447e434599b60da466e4045808a0d120ecc4eb03b21542641cc7d19063222627c0dd01be313a4adc95b0ee919d633a84c89c3f387c3884f09898e1c042144f07895a38aa781c1891e053c161738ac29c030bdc69d4d65815a06447008d649ac3358447e474387da1d0a385c8ff121a242c256870b11e52cee0a88b3a9c5f38bc0e281c918093c06780831319ff171c6324cf7895a1322678ccf119ee0da467f4f03831607c2780c4510cd93bfe6788c7d19070d9c6414cf186de0dd46784efd8926123c4674be988a6240a5cbcb9117d22e5a4aec491091e257277dc5010a0a099277cca0b089e283277bc4931cc7123c51d4c759a8e193a494c929127208544aa4045808e011235fc4ad0d7d31967318c750362071c6324c759cc631ac0d68c7487e7090c161824507e53bd677a8c69034a317277ac1bb035e32c2756c2f305d62812727c2ef1959059e257869302cd358622d89088e87090c3a14cbd895e393c0b34a7d892612542488a7c92bf124c248895e84c31a042088261081d003e007800d01ad1d6e3ad89089503124c24a848f15011bb6154826a88a30f6422845098d5629aa1a1c5090685161e376858680e7017c01c8072996735840b44cad895e393c0b44c5f88b2260262ccef508aa116451a476f80722f422c7c64504821dba0e1c4ab098d07060b681008357163c62f8c590356070c0e04c5f8b1e072c0da81c098b331640db8cac8b1f163c75681a7037e07022c7ccbd196606cc62f4045808201142c74ef59486113c51c4ef185520992615c5050a02364c0fb81f1007a30aa228c4510cd20602775c49318413b9e7788ee6960f124c2488b0696eb053c6988b750591256e37b84c892af256c4b1845b12ad3ba64d2845913392b3e17782eb159d3a0627f82d11a5539ce25782e508fd0e0e1c1816a9ca30bbc42748239062208c3788840950f245c10b8a8683430ba40d04b23892612442478b229c37027c0bf445188a219a46e0c3d902fd2e5e0b1802708e6040239cca0b08b2284a308c9bf08aa26e226cc4af05ca3942228c14f0b2612f4322830716b634c47408dc108a22e5c08b84a316a6349c30883e71ce6136470d83d5068e1ce42088e7989020f3270dc3d508c92e5e74084510cd2164c5ad8b7702e617f45cb88fb043a27225cbc2331dd12dae3218a4308a628822e7c2670b9e1d5a308c16d170a090c70d44519b823a04322814f060e34c42c98b5b097a090430886151dd60b245ee80d11dea11445b587579cf22e5a228c4bd1a4619140a783071a623a04120859316b6184430a82c917ba3bd45bb85fd02e619a41478ef7142a284c5068a0b08aa1d5c2284ef784663bba5b5c14f021a057c5b54ef5829e045c5ab84a303d6349c13485f109d53bce37b84689b833a042c98b5b0226064408a80a503de0afc1348dc103ed3a0674a8e809dd7164c5ad84bd11c23baa740ce8102e6)))) (q (q (ReplayFast.packedGroup 6 0x12c0d185d300a2304c03284f10a6e1cb46c48057176e00bc08ecb51036e2f6a028c5d3009606d4017811d03060fd47a381e707ea13cc2d485210c460ff429b872d1b122cf4028841b08c1060e08e85a9036a00bc2e985210632012c23b8483000203a420b8a1a8003012c28581e709e6172c31185370e5e35343a28f4306660cb42f5800116c1047606081b5005e174c2908319009611dc2418c3b16ba13e42e582110dba097c50d841701d2142c61b8be7030619dc2a2811d1871097e1fa83fd1e8e2eaa108c4f900961c3c6d48bab07ea3d1a0dac47d0bfa120c1a6844b08c9068e00185a9018230b403c807503922d6203cc0c100f230b40cfc1c7180104762df8c3e80f301e40608093980a06b45f3407980f2000c06084f30b52148402580fb0c5606d429b872d1b12015c0498e2e81f706c45eb4093805e2ed203ccbfb0182071c60940039e6a000a03ac039181e13cc290804b08ee120c03c840f1862188c29b872f0e5a35346c48f4500ae2e9c2188bb8805f00e41c6828a8007000c29080c1009630fc6238c1d09e600bc62280750b6214dc3968d89078e0d4402a8b9c80eb17f40d185d3189900be279804b0c92047428585710b3a2e2c1d181e1005e0cc4370869901260f1c5ce400380ea16bc060800309aa01d479a8c350096067c2e980fb16360e346e3419f8a420304025821109e22c6c29b838d0e5e371c6a680e901e7312460e8f45176103a60218de280eb03040cf400381821924323818901e6000c275807501d2067e79a8c3e81f717f479a8c4c81d3174c060804b1c5e0e342d788ae80eb0624323864909d6097c0608075018208442d788e480eb084400a819f049a012c6098c3b0b9610f45d5825b1c5e0e3403a40038a16000c2d680c10b5e30da001c0c10a1e084428584ed0a42012c0018c37182a310c29b872f0e5a35346c48f4500ae14745d68bbf172a03ec03080e90d96102420d805116c1000e2a280c101e6143c10884ed0a420c6402580031e6a2c6c4718b2f08be2ca461f8c490bba1b62108cf35034730fc3118c488007143c27680f30182012c32280030cd630fa001c5450a420c6432285370e5a362400186770b96068c3028b1d071a079e5b481b717e5068e58b8051071a2da2001c5210a6e1cb46c4800306a103ce29085fd01820d3418c804b08fa120c6168c0f088213cc079850b0a1e30bc61885ab0a8a172c31185370e5e238c37140f389e6012c32484870c8e11f423b86450906062427580f3185e04742b88731074600bc2d7833111d2235c6a685ff1ae103ce2d585450ef223a446b85ff0c0a1b62060c1e707ae079c1c580c106be0844060804b083a365437386eb1a9a35140e280f30c4a112422e8bfb1bca2e92079c0c10422079c1c585fd0a0a01b40e28d950dce35340258c1b180e03cc6f283f9175d03ce0158cb9065e03cc1d181a28423030410881af17b508460f3838b090611dc282806d081e030432482c70c8e0af40c482110a4e13ac29d85bd04120d7c19381af17e50d7e0d78be2864f0fdc3cc821d10d1084606081af17e903ce2418477081e11f41a684411886305461780f30d2901b63238de700d9079e06081e7042214140cc804b058e0af4193820906be24c411b8ade86bf19145128581043a2562193c5c7035e2fe2108c505033203040d78bee83cf03a40f340c18a0a03040d185c3079e1502060c0c10a0a0d34243847d071e37bc0cc80730ede0f320f3c47d069a14140cc8e0c80e70b1c03940c18a0a0d3423e847709062d4479e80c116d2150429d838b0a4e103c5ac844116da03ce1fb8625083a2c9a060c5050c8e379c647806d9bfe17ca025c36300da03040798d7500963cfc79b41a38c92170c2b8404b809603040cecf3f185106662928dec81e703041b1854101e6103406083630a8201b402585c71e8103ce243847701e61a042e183b681e70b1c2b681f281830304036804b1e662d74611836d009e3ce2076cf3b16aa0d9c5a840c1809601b40608b5506d60d9c5ac804f16a10306025837506de0ddc606804f183d01ce07681f280db0d8c6ee404f80da1a02025c3630096367c027404b8096036c0e48c1301b6140c34040658c56188c5fd85d31835017e60a8f151839013e0258b5106c61a0428882c703ce0eca025c3210c92191c0c4804b09d60d7c025804f06ea0d8c02f81b11691017e0c48321058e0b0c241803900e60674145874b0202009c71180c08097013c1b8837506c6143c28584f3062e0f0c079804b00ca017c5a08b4916b22d845b48b390a320f045b28545040a06642978b6c8333060c2e5827709a61af40d140f389aa0f0c287850b09e60c5c193848708ee120c1b083c101e600e4021803f032e2d645b08b6916722d9459e841702c62cd41db8cdb086a14542a283fd074e01ec5a08b6d14f22bf445b80530b961a1c26940f389aa0d841e083c30a1e142c279832706420b1c243847d057a062403a8b5916c22da45b28cdb086a16ac28a8b4102e22db42e580f3042202140bd8b9703e60662108c4d50786336c15e847d02e2143c23b848302f6057420b846681e72ce4029854506420f641e980ef16720c5c1638487166a021401783a700f6009c45d80f30d05013e06d804f16ba0d8c6cf40db83121414761404f86e60d8c6168b13009e036c5de852f187a) (q (ReplayFast.packedGroup 6 0x2f4c0d28bf8865f0b9c35f4015864230a418f801d002a376c79b432d894a02a41db432789260c9c45583298e26346439e4327915a232c0e1428b809e208212fc8c90de2217a108c001179e06f461b41e781de00a20dac8b3009e205a0cfc19f117a158c42c419f8ab6157442841998f06013c3d540f385ee363205ec69b017901c607980f100e1060e180867080e300541b1801d00e203ce18f832101e6060c0cf819883473bcc3b4411b804a005418f83250236047a0ccc4db063e0c8407981990305067e2e38734830733c41b6837706e633ca079c1830346171c079819e83470c7c190873481e70c8418f80f306ca0dac63f411b881e128c08d419f86420c7c641419989c2151a0c1c4db09c20d8c0c1831f06423bfc29c8c888307136c2708363064206641b283710305067619083251b41066618f84db09c20d8c63e832118f60dac29c8c7e81e731ec1b88c8481b712bc1758cb280bf3adc23440598a8a1592027c04f0fe501465e48a6a809f013c028801502ae008c02c80ad01b60d8c1f1805f03321fa406d82dd01e611e4389846908b61e9a0ccc0db06421aac35887130ed611a41fd837108b60d9446083a71932171c64d405f81b6127c02f871308d2132422d846d11821e9c060c0c11ccd01ce00e801500e101661ec807307b203c4027819900a31fb4250805900a2113438984688333036c0cc871301e61fa20ccc36309c2136c190846906e20dcc1b281838a7232120a4c185030e0ad2039c7f907a601cc3f4404f81b6013c22b84690e26346416e8dfd0ffd01ae1778db280bf1e043558e670fd1013e0278b4b01b6139427084db09d201ac078805f07b2237a03cc49f07520fea02fc5a909d2136c27084e511be0d8c190831f0a7a14d411a8cfb18fe227c0e283130689013e5a580db0652017c027871308d201ac1e988b880b30c7c1928d5900b201e208ec617027d036e06d87e901f70f3c3f140f38d56346424483a707f5036e3f183d507ae1fe475a87808183022c1d5407989423aaa03ac3cf0f2901ce16e849f1e622cc42ad846d075101b6173830c80d71e7c5bf888480cb1fb422c87fe80bf1aac68c8d9b07fa1c7a02cc5d902062eea028c31f064a1aac68c8d9b0e3e040c2ec8416809f0fdc1fc8bba809b0134035404b85b615742498650808f152c7638570800300042888681058e013c000838707123474023825d1c5d011e000804b00a2144407484770906104c023874880a300040288387071238ba028c0010a221a04163804f82920eca025c04f000100be16e8d2b07f5000600080510aa6012c02f8059005e308a02cc50501b62d541c78def033201cc02c8c2680bf012c000805f184600040ce405f8096036c0c14059807215e4243847d17a20f32025c04b0002017a028c00100a2309402c8c2300bf06c45ef40598b8601645aa81af17bd01661c7854080a3036c0258be7035e00be0178b5c809706c40e48b49005f0e046cf400385e2124c35f400180021134060834d00060e440178c1316ba012c6f38dff15822eaa025c051018200bc6098003000211341a68391009611dc241840f0aae30ea028c0c1005e304c000844d069a000c1c8804b08ee120c02c840f1876390431983f715f6301412d8074805f000c000844d005e18bc02c81e6805f000c08e80c10002113400186471c5e00bc2878de704ba37fc2fc402f800211342418477081e0304001834d0722012c2ab81e68007000422680590002113406084770906103c0178c13187601440018bbc80a30fdc226834d08fa120c090841f088628d2017c051005e000402585170c5e06c45ed83f7081500c60d881c717ad00be00181b11769000e01c80f10ec500060018031033e00041c68003018238ba000c0310002012c322802f16322c8458f8517092612b426187110e261db468c86590cae0ab417886510b561514342837e805f00bc01880030c6203ea02bc701098900c60608003012500be00180010182012c32382bd0c8a0b0c02b8c13185a301461d8c3d0a1e379c5d585f300620fd402f8c3709ee0ccc36e8d8917ce06cc2918b5d083600ba02fc6451e2a30fa02bc64500ae13cc277805e80af015c61880598a1e01b202bc00300ae379c28780030002012c32381c718122fec5d180310be60fd419986dd1b12145c1a6804b057a19141618bfd17ae0d4c0db841b169a00be30e802f0505015e0e38c06800703042e98003187601460d88bf28007000c060804b00b201445f38065175603a412d8df10a16015c0d78b5c80cb019460940518ba60d3402584f103622f6c0288ba10e1e1b745fc85c50b7e2fac5f7871903922e3c5bc8b4901ca3732028c25b1b7e014202ccf3517f2000c02580c11e6a014403a85d31e6a016402583510dce3534079407598262eac032c70f0e9a1b72028c0c101d2096c6f8850b00ae01440c18b5c80af0e34039807680a32dbc0db8bf8800700041a6804b0c8e11f43228483181e30cc2e98c3100062e9c07484d50c32364430d400397c61b7c387400181820d3400185a900f201440008c2d00ea0e42000c05100f2000c2d4852101820c6402585d3071a01940d18b5d16d213cc31185370e5e1cb46a68d891e8a015c59e8b4101d23d1c1fa8000834703040e48183835e2f9a032c0c118260e3408e405180f2000c2d485210182) (ReplayFast.packedGroup 6 0x5403a83270af20ff440387dd101e12b408d84f902ea107a08dc7d105ae0c7c3b887751a321bdc39e864f09861fb42ec844d0236105209fc3d5116902de1768ac280eb0f4400a404d99020134643404f816a382a026c367191900ae21b84c2804b067c473885d0abe230a00ac345009e05d40bc802b002a0d1432284bd07660f8c1c687f3029e349c25184db09d217cc1fe85a5009e11341908025003a0c940a0865d036a112c09f8121009a11a43898d1900ea21cc42087ab016e059a03ac0751bfa1cf40af82ad04ce32b441241b58946118a0a0c14f0c8a349c3f982fb089a198c2fe88070946013426d84e90be611a438a868b00ea177c31c8cd903663242026c04d106901d63d3886f00d620fa027c3450ce6013c0bf814f002a191425e8d27094600ac1eb8466809f005401584310b72128c1838ed4802b0fe41e2802b002a013c1b183e307661fcc226857906420c8c19284690e221db414584ad1c9a196c16f82ed07560544764873708c204ec20f8892809f00541fc83c5009e0f8c1d981b4809f005427284e1078a169c0158579079e01d41e787f3089a139426d84690e221c4c3b68d190ae2013c0a781751a4e05040b08d2e809f0a2c02784ad0cb6206c40c881d055a2cc203ac0150fe60f1427084e50b4e00ac226857908d21c44389876d1a321fcc1fe84e509b615c41c88381029e349c0b08d2f04be067c256865b055a194200ac7f307f20f14272802b0af2136c1638001002a19bc1b0839100ea0ff42b8841c802b1fcc190831f002a3cfc1af84d386c601cc076435f8fe6005479f831306be0f8c03a81b486bf0e347174015889a139426d801506c206d41e78571009e04741af4361864230a418f836300e63cda00ac361079e005403a436189ca136c2b8836081db03b479943f989ca13841e383c50b4e00ac2bc83d307ae1fcc22684e509b603bc1fc817708d215c4697814087f31fcc1fe844d0fe611a43898d1907f223a445388c909a623b21fcc44d0fe611a4388832106462b0c1768e4d05ce20ac445872708c90e460da83d70301013e0278391051622cc46184ad15860f5c26482ad0f562d0c389402b80560d121b2c46909921164257883e85170a2c476402b8fe601c42bc802b078a01d41fe836502ea1eec627880e86cb053c01583c509aa349c25187f30af201c4272807507fa136c2b8831f0cde0e043ee82d109da067c685836519fa0fe446884ad03c513b63f9802b078a01c427284e10b4e01d40a784d51a4e058426d85711a5d13563f9802b078a15e403884e500ea0ff426d8571058e00041b0866f083b31141c081f1033d0e064528f0511d90d861fe8175023a0504264819d895a12bc42241418e221c4c3b68d19104638ec12f88ec823b000416381f080eb0f3c1d988af116622d41638001095a3cac42580a903dd00ae015817902ea1fcc322814f09b60c84012801d09d20c941e285a51a4e0ecc1c084a30be613cc25784c90e2234540268075023a067203ac3e30fe601c40a084ed00ea1eac1d2879c8283139426d85710fe60d840a088e511ae0e9445e436191b62ea443941418fe601ac43784d509dd013643481410f3100ae3f98645029e01c426d84e9063e19cc1e285a51a4e128c0af87dd0be600ac0268cf9194a0d82026c04d083a08e4472414180d6233a026c4ed08b21e62015c14f0c8a19cc1e28d2702c2128c1e387f300e20364078817309da1074322807109ca136c18f8ca119f2322c64e87231a1600ac1d9857080570c7c67c802b064234040388025003a12e432f81411a22013465444f98f7638ec40744f389ca136c2b887f3107620fc4188841106a156c27744f189463aaa277c4591a1113b645883d70f4d047608e8442886b0ddc21a44d590ca156c43944d385a22cc2262c0c303010286191831f014212941db855303c51236038843587ae1f8a20fc04f0f6910360a78b98870312341c8814f1a4d0c9e20f8645064e12f41d9432787fa107c0a786450d4e0c9c21a437786c60dda193c41f029e191419384bd07aa349c45884a306ed0c9e20f814f06420c8c192840d09820e042518593079a0f54228816d08ce01c422188b3064e21fa206c40d09890dce1828372881b10341908323097a164c1e680b51ce513162068321003a0c8c0118841097a164c1e683d907aa114406b882d104a36ec22d845d853a17842fe8bf6886b11c47218321003a0c8c011843488933604186443d88a2199221bc5090e2510d62c983cd07b215d406b443182a20e0220fc40d06120f640c0441d88b21fb21d5c3ab102110361ec8321003a0c8c01184bd0b260f341ea884d07a2225c44c80710922113420680d71056051c257845109862284452887d1c0a1c4a206c4bd0b2621341ea889700e211341e88899092215d422888a1114a21f4205c1a30db50ff6249849111850ece0a784a51a4d0eae02788408723125424888188713027c69743818c8a37621bfceb90dfe10021bec6450d4d0dde2338070865b0c8c18f856d06590dce2ca820c86e3346c738436b85ce0daa07fc31f064a03fa1b6c2a31b090dae16587731d890d960af8ca686c31e6443482211135099e12082a304cd0d7e40c881d1026068c378428384820a8c17a828286a73524234435185e2387a1a6c3311a4e053c1a2c7b50667013c40343318002))) (q (ReplayFast.packedGroup 6 0x110422185fd024209ea0f6c405076d044630b8dba81df184c19340ad85fa363201ec5950ccd005600a8e0901de16d400ac2f7007a347c69881d5015a07c40c98014815b04441da80ad022207b4135850704b20bdc01e8d1f0ae2152c5c6425985ee07545b9803d1a6216440de820882ab34dc389411183aa07bc17b803d1a5e142c5b98d3104ea3802056c1d5007a0bdc0568b891c120b22056c2f703aa02b40f8803d04b20b2408880a302a2375a088c2f703aa02b40f8803d04b20b240aa815d01de3592056c2f703aa0ed41d8403d85ee00f418a864506ee19aa01ec2c30002098c163864505ee0c54056803d041a16fc33540ad8c8a0bdc18a866b0586000413182650c8e02b401b81190be63bec71740ad8586000413182650c8e02b408885f31df6039a056c2f7062a02b4161800104ca0b1c323837f0be62d5c0bd837d0703083474580c886ff0bdc16182c7090e137477d8e2f00b6009c066808486fb00042dd80e686ef0b1c08e85b7041102b617b83150c8a0f643354017802e0034056408b893a022c694436788a611a21b2c73d06c3351c719435f8a02353a1a6c5a50eed09162558244868f184c307819c868b12bc5654333895a123c344873c865b0d5c73c432789721982137c6ab1a32366c692864e847f178414e8bf682131264084837e825f167c2cc819c81f303e4137823f0d4604ba122c48f098d002e6cd800b0911005600a824483b300540ec4325802a2e5a191c01516e90c8600a8b90826300540984275802a09d218fc0150b350a2e00a858a85030054724425f802a1d52108c0151709032600a80c883cb00542e841c9802a38b20dec0150b1906d600a8e60836300546af41a5802a34320cec01509d5009e00a802682bf124c25686bf098e0ab463a407f892612b40af403d807a01fa049c2f109263cb2018c19d0062024a0cfc6911da1024e0498f3f0661024e049819d9bd60cc20ccc001037a06c45e140ff837a06945f340d782c6104420980410a1a0ebc1a340a185f63a1203acef9141d01c61478ebc80cb0b3c65f401d8bfe38aa00ac7f306661ed400a844d003a13c4032401d802a113400e8065022e03fa00ec4db09d217d200ac01d0fba01c403a801504721fe2038c7ff10ae201a00ac0150f0101b625d817e804b030c1818d5a802b1fcc00a8435003a00940be8645097a103200ac4bf00290096012844d0919009600e83d307fa1f741ec80250ff2203c0368806804b0f640ce801d02fa2104012883a802b00541908323018a0f32036c2e505a2387c2d68d9c804b0b4479880a10fd1008e167806c803b0d140bc819f003a05d40cc401d833e066400e819f0f0e01c43d180250fe6053c252837d0f5e0bcc3d584930dd23cb43c5401d833e1e1c00e8023039206d406b41c98fe6067c3ca849100e21e8c012801506420c8c3bb83cd0f1612f41778f2d0f5d067e1a28175033e06d600a8e010049067e038801509ca138426d8321064613a414083cd097a067a072c2f501c9067e3fc880f0f76358c3e54141895a2a2a09fc2f11e5903ee04f81ee81db345c0a081c9198501c61a287f3064e203c01287f301f605d409f8327033a1324388876d1a2a01c40ea82f7002a2f8441f8df51d9a209a038c7f3002a139427084db06420c8c2748281079a0f5425b846500e203b44588e111c3222b209fc0250fe60ff41968f0e81f705e41a24025804a0d12072c2a319a900963f980e5004a3bf41bb8175027e1c4c68c83d5109622cc4588e6f115503960bc8175004a0ddc3f98efd027e1c4c68c80fb10ba212c429885b0bbe03946c540fb8fe6009477e80fb027f13241b284af106903ee3898d1901f61eac11888e681f7012c16d88cd1bfa2392019c5df1e21009607d814f004a128c693813f0fe60ff425484c90e2634641ea84b70066119403841678bfe3c9a07dc14f004a128c69383cf096e119403880fa827f1fcc25487c30ff23cac40340ed864e04fa073c6a1037206f40d28cca80e735f471940598db611543444033909622a437888b2804b1914073803300e21fcc01283cf109622cc02c88b4804b039c27284db0ae601cc012821081cf0f541e8803300e222cc425807309ca136c2bb88a90ac60842072c3cf004901ce03986450cd611f423b834c80e70f5401980710002191442588b3116a01cc2e385c317a6079462240738fe601662568f2b115d00ce23e847700663cfc1a6403380e6139426d803307a215ca019c07302ce11dc1908323063e0edc072821109a60e8c0008015063e00cc60c8bc7182616ac0f2885907b6212a019c01501ce13dc0008c39179616b401981e500b1039e00e8001037a07244a08b4480e7059c0cf84e509b615dc0da825f01ce03b4717838d00e503b60cf801509ca136c2bb825f06261722073c321063e039c1f080ed1152212c2b188b284bf138426d838b0a7d06d610885c71889067e27284db0aee009479a8c4482cf11f400a88e082bf1a243284141837606940de8c6a802b00543f9411b823e058a03ac327101d005600a832700ea0504453859707b221dc11087ae80eb046c03a80150b7e0ff4193857906da203c2568ac309920ab417982ed0e26209c44686ab02ee05d43c78479102905062bc8075002a0ff456182f10b2e1f2a08dc01500ea0c9c2bc811b0fd2203c2488f048237) (q (ReplayFast.packedGroup 6 0x1caa02bc4af00ad09b61688cbe838716e421c843f1a0104b622e878c80af053418d831d0c7e124c361871306f900163d987f1000a124c402400982ea1f6a002c7f106320c7400284271a861c540e14005900a00143ea87f109560c7418c8057085204ac13987b902ea0acc3ed4005862e18fc3f884ab063a0c6c13684e909da18fc3f884d10012001418e84cf0636059409681750d4a131c6c187db0e9e1c4c15782b30c163464313864e80af015c3f844e989d21fc218bc3170ff913b63dc814d1b050ace24982d105650ebe24983af0db513ae275873685670c7418d802105620acc6c144eb87da0842274c319063a12ac78444d782ea05e43c24317862e0ac426b44b182ea20da18bc641063a0c6418d84b10bfe1c0a060c31706360302210c421124d139e3d2879706ea1ea226ec2d109360ea226dc13b0c2e3692084c5e50211135e18e8319096217fc3828e1889ab1aac5c0407980f21f9a1d4c3170636156c1d48b3087ff127c18b831d07fe177c3fe4079862e0c6c03c449785a239c223dc55b07f501e62ad807886eb0c5c18e85df092e1bf427f433185a20b9479142818976385212ec4bd182107ae0f58264806b0bfc5ab817502e600d423d40818bde067201ac1750482045c5ab84a305fe053c0ee83311676348404082630be217bc12e819d06ea00d426a828d050205b4336820b0a4a03b226ac6150a4e19b407643758946045c5ab824102ea053c17f81dd06622cec04085ef0be206741ba8743051a0324752447b89ba135477343318c420cc220bc0c902e10dd626d813084c72d5c08b8e8303d6098a040c08105fe0904134803f03d61a040988375082e1d0c26b847b004e077c067817089cb0594270c1571a810a065ad82810a9d135605284d489bb2d5c26d8131014a05cc0ba8ee689b705b45ab817302ea0bfc04c8081040e3b9a26ac74304bd0dd61208de904d10dbe6738c8d0366334a0f8c1d5048e07c4697803f004d0da61b78cfb06d2340a1b7c37506de33d2269c4a30362105a25fc435095335241fc449d893633da24cc2dd03c5123614b829313bd11f64f68291142511e62498e070ec9118617382d110ae124c186862d0c6634cc783444988d2132425684af155611645504435892233da218c49316d6131a13bccd104ee32a220fc41f18e606a465d441f834e06cc62e441d8186082a20ac609065d06362a5854c8027004c0c6412f802604ba1a3c013068d076600981d8864b004c192432180262d8a18fc013064104c6009813084eb004c13a428180260c7a12fc0130501089e009825e8423004c10840c9802603220f2c01303c9072600981c8837b004c0de41b5802606d20d8c01303610676009819c804f004c013401b818a0602009c01b082a004a00dc7d9044e006a20ac1e10035104e2288574881b318c6678cc1035231e2202c4af1e550f863b68d15096a0f840b443f39a663c721f5c1211ced0f86368892686ef034c105434380a601ec33e430b848e38f20a2c3eb0e6d004624985e10ea61b6a006c011001a0512162c29d00410a161808284803b12b400e42c182a235aa14dc0370ec500f6182803c851700045e9416f858a05ba022c3430089076614581d884f70b041f9426580022d7a12ac0d11db9063625c83470cc5062e1f4845f0659062678e8775009f1bdc707402983aa2cfa010c449098d006e3df801b004200a201dc199194607fc66b40219e06154c085818d031606240f7804f013e02a4010803b10e2218443a886305ae126c32887690dee33dc436403b843a1df2010c04f0f8e062c0c481ef0152027c01081751b5a3b5c1f0830f062600ec5fc81ff173906360c5818d0c8a0bec164404f9006062c0c481ef010e3c0c2a984850f6100a63df8f0300361efc3ec818b031207bc04385530052062c0c480fb0f6212144014029843608cc3c4401b80361efc01487d880371efc27384dd0316062412a828f0616013c3d88f0303de154c054857104f6200c00d875f1a2a1db4405839104ca1eda12ac255009f055c02783090301095627384dd031606243d88f0303de02a42b8825509ce13743d88f03031606240f780a90ae209ec2a983030f6e0a6c1688802809f062c0c480fb0f620b3c1bb804f0f6d0ff618282c8878b038c0f7429b9ce20f1436a88c511d6346424d8ed884cb062c601401b831a06243268ed90bb2126c132801a809f06240c580fb1c4e013c0c4829b103e39c436a8bcd11d50a6e0c48295035a06e414d889517862f046908886809f08d40c4804f078a0bf41478295035a06e478180e7111e170465b43c5878a39c2027c18b0412081c2bc804e807700ec00943f985aa11e2109c531042500a670082f71e0600ec671802887c306340c48262879b00c41e443c58da60ed668a876d07210ece14883b185a22d3c327437185a20a741b886da875f351c78d43ab88aa32b21c8c4191d2638ea1bfcd191c7d0df624984c686ef062c181826a84f70c1412ac18b04a9084e18687590c75080625782db1e61004e00982f70f8e084c3df41998406080464f40ff88b6396a00dc01b1101004e018801281d712b479540298312066407f8bca8027004c13d401b8bc222fa009c18b00360634164814f0052004c01080eb015509ee0c5818d05920624736426b8186081a01dc18b031a3c0c01d82c884b3) (ReplayFast.packedGroup 6 0x1ce4039813b0556219c1488f170bfa0a22039c739054a01cc27784f089f339e4225844d09ef17f419744f599ba39e2279c2cb1da1137604c84dc8663296422c8a3c853312dc73c8d530881001e198876d124e34542658eeb1db2125c2e584f5124a001a148cb2315b62b3414c8ad880bf28f450289f114b2116414882cb00bd01ce33682a515ea17dc03944f1961a2c8c72d8b0089df0934199866d0bee01cc58442998e7a351c67b41a185320682276c913122a11e448d429f853e14cc31e44eb8bc217a451c43a9842204e41b2c1b5034a0ea2039c073160613ac57c4073895a01cc57f8af106ca2c02039c4ad09d61d940398af289d72c2c77144e9895a291a273c57919b91376052802689b712542488a7a89af124409f419f8596067a19ec4f5067912767338d490939133e16a815a89630d1468a8711093f12bc55943438aa62fb219ec3431b61051632284c10e6e0fb40a283070679121e3348e42860b0c1421e446f892613246a386f08397072c74e445d895e1a4c1a2443f8b121cec214424989ea17b43a3838083eb191c12440fd829e02a45a982c901fa07d21a1c733085100160028342801700140054437800a176a218c0050d0d001e00280068853001436243ff800a1b8a1c0c0050d990c660028678858f1764325412d825a0c644818a0d0472290411089d11ade08b44dc42438606165469d416f85fe35440b78131090e0b1c73441c183aa0c0c0a8859116e635740de820d070204345e28243090607020b7c13102de0ea61d08e68825b28fc18c8903148a0ffc09683a917ca29045628b7713710ffe096890313a2315c1128a40825b291c5228319075212b4521849309921c44389876d0d5634646fa8d9b0db61c7c4fd8103025a279a1d4c17513050dd616b8f3086330c640bf4361800a0b6c179849309922b0c38887130eda34644938f110ca2172c28d84f50ab21c8218cc903063208dc520431d8af238020c1c183016a366218cc31918ae291a18cc319147d0c6e2cb8e0086330c6448184ad063a0c6c0ea82f7148a124c4cf8ecb1ad10c6e18d849306c227446b18a4086c32a5c09f8aa2863b0c640bd831d03aa0bdc0148375133e3b2c388836086eb00a417b81d5154a2c94765871108690c76481831d133e27445b88d150e220f441b0c49d14510c764818aa515ce2dc468a8711086a0f445924319947e0c642568a4513723cac520431b954a2b9c6b18b2c86330c64522899f076a12b438883d508610c6648189b9042e2742158c58f054607940c98b7c855f0d846fe42938b5a3c120e1cd8108c1022e05c80798d56346402bc00505ba127c6cd815b166203d40168dde80371c445594011886e2aca002c0110ffa015c1578151003611bc322837b0022113426d87f10ffa116c03c80050fb61f543f087e7052e0b8404583d70efd006e3f8837500231ff4157846f060e01e43f8837d0bfa0ac4255801b1146227430b8889038610f443d82930021070e3f882b1095601e400d889d08de0abc0028157063219cc0e183a880371fc400d82b1800a1fc424a814b063a0c6c2678d82803712ac158801b0fdd0ac600282cf0fe23c8465f401b8faa0abc03c800502ae006c39340c18602185c1be4079887e203400288050c7e1fc424a814b05621914060807908b90abe25887b8818303043f88005100a1fac234870d07fd03063f88005092a0c7418d88050c7e052c6c184b1087e0abc421842902a205dc3d680c1118e1346018837a855f1fc40028495063a0c6c402863f0296360c3228078818300143f88495018101e63f884ab100a12c421f8005055e1fbc3dc815106f601e2258c4b1099f18fc40244b1800a052c3f88495095e0ac2237c43f101911761ba87f080af015c3f8443f8fe212b40028495063a0c6c72f8c9488531fc425584ad11b9102e2cc801287630fa455f43a980360f9a19fc61700790cf619e833f025e13ac12f8e9916b50df625e842885670fc4108425d897606d40b840058fe200143d940a78136029c0134005800a201202bc4550fdd001612e80050566053c40687b902ea1f6c02b84550ff9015e02b83758fd611643fe40578fde0b44322849306f61f9c1d487f70aea114469187fd0f9e015c3ea83178bc20ec2159c4af0c7e124c0a682b186360c742378d68855f203462b87f684cf0d64140425d800a12b4249863f063a0c6c26487110e261db42378d1905620abc32786590c4a1ff2002c7b3000a1fc4402825d09261904159877f0f7205d43ed8221045a08e43e487c11ade1fda12ec4930c8205cc15987b8825b176413340098792112a002c0050f6600244024057853a1f3a004c00911a62364096889d00ae12c2096c8d300ae0df446e88d300ae20dc18383170816235421e8882801320343f880570c8a1fc4249814f00120dd418381730f4a135c3c884e706f61e4c26e87a104ba10f409643758f0a135c1ba83d910710dd641e882906ea20cc322814f09ba0dec4174009887e00243dc443f8ffa1fc4205843f051e0a5c3ea86170602117466a87ce88bb04ec3dc443f84723c841688309097232fc18682df0852185c448843d10f110a633186670b2619ca205c4930815109e01e867286fb20dc0b9879a862f015c41b84690e263464025822110aa2ddc43542b3863a0c6c0a684af1b0509ce1f88133021a))))) (q (q (q (ReplayFast.packedGroup 6 0x159c2b58347002616dc5ad404785ce1c445ea871c808b12b42fe8674806f017c0228047006e01b46b0895f0091017e0bf806308be0fa40228047006e257c25d872700f6017c05e894312de25b44a585e1076502f625682e7017a251c49f81c1047a0d5c12c40bd91ee242c23c88f880f7128c1398b8716ae0edc13384dc80c70114023803712be018c036c72702fd018e04a8049921a12b4263871d0d22242472d894508c22522022c049029e01141f484a3079901163368047012a01ec23380bd008e00dc4af80b5012a01b403d846702da0124031827309ba04340898044821b257c05a8095042201b205ec5f7121a046c687407b86ae01260248037008e05fc0b68281021a02f2036cf0b098e1c443898d151a3201b426c841912a901b648c8917123613fc48e4049889a01ec05a8047006e257c23383e90092081411f828d0bfa01b4225423f847e0cbc4a98951075224ea11fc95512de25b411f8942840b04542518163021e0812024c04916ad01ee12a807b006e011c13b80bd8cda257404a85f7121a02f4687817f02761b9422384f712a1095603d810d821a095413bc17f02da0a0212ac0a5016a00dc023895d012a0a340bf844704e6032413b4095812a2402086c17f097605b4139844308e6058c089821080f702d401b8047089a117c4ae810d014a0a3412a815d02fe257425d807b0566112a03dc90d089a17f4216807b065e0324394805e851b011c09083b7197a245c48d891d10ae247a12ac10d00930294024410d808e00dc22f895d021a058c0bf847308e205b448684f911f5046e372896b127e0ccc4b1410d82fe0954433817f097609540868047006e117c4ae844d00f617f4225811b00860f544ae81f70aa611a43898d19051a3b64485428d92aa253c4a9893b129a12b41ba41c1891a11f2086c047006e117c4ae844d021a058c0bf847308e205b4139844b038209de2fe807a821b04340898205842205fa0cec241051901ee486832f1e2e24ba01bc03702fd01562b78569033900de03d8055006e12ec5a980a9094a053c0188205077e0d6a102c03100aa12940a7839b085502f615285f71a1e3394372847d128d025622c890880f7015401b872709762d4c054804716662ecc08682bd023e05c415c82df0e4a0c7c1ac8957034a19b4486846719421afc70f8cd104ee08144964055806e059405483a3008e055c0f0866d079e358415d8c9d1942340403d809500aa02f434b42bb829e134423341a58926123c4b24037806e05fa02fc95512a625444a28479127500de25d83cf00622d4c12a805f015212940a7866d034a00dc0a7846708060e740d8425582da05fa0d2c0d102fd017e5a9817f17660434108404782fe12ec02f8273008e02a45a98bb3057a06940b882b90e4a0c7c1ae82548397072c1b74255808e2d4c02f80a9034a05fc25d827317660af40b882b90e4a0c7c19083cf008d069602f8047176601260bf82730421011e0bf805f04e60da40d2804702ba026405280270422097c15b872706ba12ec15487570b9e0fbc2254047834a0da40bf805f04e609540238211032201141b28466808b06440b18473065a011403b8048808f12ec13981c102c61c9c0b882b70572137c15d84671b4638a41ea80468577058c2398443088a0d742a18325032209a20e0c16308ee053c0e0811f1a42064415d81f684ab06941b4817f00be09cc089834908ce084412f82b909be0c7c1c6825487e3177c200434982fe017c1398113042205fc25d81a500be1c9c0b882b909be0c7c1ae8447088633741f78740808b0d2402243c984ca07ba1c2c0011b4d011e02381f286cb0e341c2804885770aec37641a580be05fc139816d076e06940b18475010a064409d8d5d055235520d2c05f02fe05b41b24085827206d40d2808486cb044c1b243b7813213c21b4c17f00be09cc2518115170e2d5c04c81b5004e099c22f821106ba0c8603b806684cf0fa41338c5280e7053c268405f80e605fc190833100be219c0b281571a8211a43898d1904420da2190c05f10ce053c1f484a3022a035c22680311b5e11a41d087130e3a346434883b706421c9c068821103621ca21dbcaf9161e38fc58840d789460fa40a78281065a0d740188daf074206c406b405f827605b41b2811502ca055c02f8d4086cb04e40998364823711cc1f8811a86d32bb457284ff15dd0c8656a8a59182e27c208fc303082d01ce0bf814f00e612940548b5307a219bc08f803709a20f3c233404d86d2013201bc39b097600dc1f88031091500de25d835b09a20e6c1088707006e010c1db83c30ade15a401884470642149c076435b89a20e6c018848b07de0fc438383b70ade15a40ce835b1c4a14ac223411f89a20e6c25d813302da047c38383cf006e0edc01883bf0ade10bc2458e250e6a0fbc2bc827515ae2b0c249848f16290ea62f0815e857b04e40b681b5034a1c92039c0730523124c2488a3080e701cc08a817f052204cc1d4429180e6045425183e902fe12ec0a7829102e20adc15e82df09160e84161835d004e06c408042c387d212ec140844b089a17f435f429180e6045425183e902fe12ec0a788670196034410881b102020b0c1488009079217f4140844d1e2e2722039cb2300e513c605281b489df088411c89d485570ee46e14291879213e2039c17f0466) (q (ReplayFast.packedGroup 6 0xf1c7004017802603cc007c00f07a2020a007c013001e039c1b680bd002e006403b8d7306ae36dc6f084f48033003c05e817b00d2006401c83d5077a00c407f4039817a05ec0098019001e039c1b684b700d2005c71c80dd07aa057409985c3031a14a429380391cb90066009800f01ce0db425b80bd02f6055c00b8e39061204d400c83e303160d5c5918449077a1c441338e4d047d04d605e817b0026003c00b8e3901ce01a406e8ea907c605740b08481077204cc1c5838709ea037c2088121039504ce0df81b681cf039c1ea808281cf00c403b80bd02f601a400780e7077a03fe6ea8b2308ce028412c40e780ee003c06e82df054e076201cc12100720a440cc828d04ce03fc07340bd81060f54007801302ea005c71c80bd06da04ca05ec01302ea003c09a816d0976005c71c83c31cba17f453e81b3035202f469c830a8367276c0d3c9cd02e325d424e89d8826b004c393800f010605d400b8e3907aa04ce53e821d13b6275c4e580ff81fe271a037c19104ae096c71e8210802f0f1c00b4039852209dc13382f1016e0bcc5494017801e004c0998e6b05660a9c00b8ce318561d8200bc133002e01bc03b83d5071a0f0400780131cd60a9c09a803903261d8c0d08433088d04d60078013026639ac153801700ee0f5425b81ef03ee0afc15c817b02e20a6c13485070501005e09981a7002e04d40d941bf837e03b20d9c1a7001e004c0998e6b00d20a9c0d981bf861e07aa0d9c00f01d9069e00780dc83430bec205418d8a7e14142808d7b1c060b7c153413985ea07d2099c0830026003c0ba806907aa0eec01880771baa2c8c23380a101bd02c624886e880ab154c058400f80aa004c00780fd863619aa02ac00f1b76184c3078013069a034c05a811103aa16843348645096e0bdc18985b502f6005416480550342359c12580fd03160cb4591844d08d21c4c68c83bd00f605846978553026604e403682ad05d619445014139934e1b6c6c585df153104ce52b8651055a0b5c4278a9a81fb004c0888dbb0c8a0bdc0ea85a102f6184c307805507c502860d380a0810708dc10e89d4801f03f41ea800f0cd5018652c89d7027e2942007c0130c8a03f41e783d506ae12dc18883130b6a01841f4845f031617ec007865d1d5238a41cf8dbd068e020c19c8c65143a103a030c01301fa0f3c25b831106262c8c0308133016a0f1c2f1821d1322271c175806c826704e407e801306260c4403083cf1646069c23487131a320634099861719aa08740d9418d879e0f541ab84b7037e0af430b8dc9031906fe1ea84b71ae631941c58d7f0a76141477a41a788b23ba422e89ce827303f40098313062201841e78b2301cd04ce1ea81bf071a0e2c63240e793ae11744d240a19dd211744eb40618b6a19141e783d5096e004c0ba84a700c204e41e383bd01a2032c050807b0916009c309842d01ce319429d835f032a04ca09cc3cf07aa12dc1f3813901ce31946bf853b0a0a0e2c2808133834e04ca073c38f0812039a099ca27130228dc75a8a3a810b3544099825d07420212041cdcb1ba61d8a007c16d001d01861a582b70eba364a007c00f0e36363c030893d0106365c70b40fd80ee004c1898cff0a82004c18980fc8617263452d89f11a5a296216fc2bd1db604d215ec13d026907ce4ba848913b1072e1988ee90532139c5f841bf86ae111c19684e319b904d6393817b09ba057409a830a8367276436d89c4835312b41788674834f06a40d981f3037e069c63383f718d906fe63083f718b506ce0df81b3196a32c41fb8cae835331dc0e5841f035231c20e5cccd19920fdc66341b786de072c63c81b7199d0aee20481ee856f010419d828085671c9c0bd428d952a036c568415382a635b2140cdf303ed09de5618267935211744ed425f85e203860cc8ac281bb037462a80e1192d037e64580df1941037606f80dd18a1096664581af19a109564e78457139507ce20f8c68831b08140f9818d0ae106b60d68c6e847f350411ec991027e268a074c1ef040a03a211dc05b1b6908160f9850b03dd07662068ec118c906d625689a88343120c2ea82c8825f124c2488ae0816702cc2dc860f025d046e03d822681df12dc2c98451087a03bc2f18327056e183c0ec81930be23bc2089c46b1c6504066fc84590345035e25c833e817b28cc4f883f9131901ee0a98e7e8027004c0c040378c8a07541fe401382fe00dc0098b771dde23ea036c4af08fd004e009817e80c7018c03640138026053c01b864509720fa4251848b022a01ec22683a1036a035a03dc037060e004c0a7864509720fa4251848b022a2ddc1d0837d036a17f430b825f021e040411d823308d21c4450989c913e61b1c0d0401382fe02f401b801300f6348c15283d5021b171c07ec07718c902f60098575006d01ee0098037082605fa009c17f00261ce401b8b7700f608e41108ae880f7116411c8a3680c707040314013802605fa031ca01053a2772009c2330025017e11c89fe80ab015407e4013806e0c1c02f806306fa185c009806d838227ca009c30706fa185c15285f70caa106c0368ce1199a19cc32e84671b4616a40098ceb06c6337c67485450a3e161c291406d9b0e0a94677406380c62bd458685e91611018e5858af70bbe2bca02fc037060e2ddc21e89c9009308945084013860e) (ReplayFast.packedGroup 6 0x36bc203804d0fbe25f450f8a230456015a01dc0e1000e06fc0bb849102f207640d782ef1c9e01b409080b5096e00ec219808481c3001c24881bf1b0e018423487131a3205dc1b6817903b204e4177806d016a038418541d988d21c4c68c8491047a298c556847b155106fe0038541037d072e0e5845b1332036c4fa41cb934a036c50041c18be2046474641bf862603c463241bd92e611ec4e041b7937a1bc452941b384322a220d7c469035b1c4c68c81388353272c22d89d680c305dc0d48a2508b601820d4c0f9089a12b42648711076208f20d0c531040616ca0cac76d1a2a12dc7268ea1124e12041f5418b88ba268a0afca8d14d629820aec2f113210516078825881f336e45108459143503be0a78dd481d3068471a40e382a20512062c44f0489025e15f826280df0bd449e4017801e04b2009c49305a20082003c017083601bc0098097025e001a04fc55b1db1001e4ec89db13220b9c2568f0512b639cc26487110e261c7468a8d190d2205a40298006812f2724009c291002e01bc04b8013083611740628a5b0316242a009c99b1352124409f89a3042a004c4c7409780de005c5048a17132e124409f845d14220f6447d406f80de025c04f84af025e132438e869113b2275c1508496813f025c037841b013e0a440628a30813f124404f40c585ca12bc26487111a2a05a438e86910e26346473980bb029a18fc168864f092e07ec36785cd049e03e2009c3d90025027e0378097095e117404f83d901d1027e264871d0d2219cc6c380e30446294c1368a50813b03d40024097802e266c00b899100de005c04b82e3042a263c4d289a7092203044ca809d052e03bc740899c813b26940e083171325025e11189a280df2724583801700de003c54384af08ba02744a6406f81822c1c04b82ef095e01bc26480bb01721c4468a8169141203141ec809e818b12bc059409f960e078425784c90e26346406c87d7142a284403c855b06ea25ec6c589df013e2d5c50585df1425025e00b8996810b0f5c1e08e5c805f2484499815d1271005e042802f002d0216017800f010a08846e7402f810a025c062817313b20f643938975139a271c4ea82e10ab60a540174097812e057c04280c50e4e065411183d905a218fc171866f14aa27fc2568f0512b613240fe82030e221c745cd86910c1a09c4186419594b6062e09f83d914a5025e04280c507ce0c1c1be843907b219cc04b822314a2116c1eb8a1e810b02144e440ff88de1bc42b1846d0ecd02ce5048a1508de26c2042c0850315029610b89b0810b2c1c0628727010a285c17880a4812f03fc650408587b205cc5048a1512f6284c0428101141502160628a1502e625ec02889b1060e025c04282dd07ce0df421c8673142202cc598819506821da40fb84cd0a0e3ca46cd4017802e23d20ccc215137906361eb8a248317005c47d4161843226c20afc17314f90576256846e827325d44ec847b13a904d677688f4826726ac5358974821b088c52a410b844628b2071c22313fd02764a9846f1245025e183809d012e038c12e40ff8b7202d41f3843903fe334207ec223130d03a60078dcf11e9029679289f30c02284a00bc0a5001e005a05ec9bf0eca26ba052c00f1dd901be0368e73159d005e4d882171391003e009806f014a003c2da82f701e60c5476f80cd01a600c400b400f802601bc17b81d5017a035406680d302f6003c6ae80310645003e009806f014a03540a382f7001e243448586b709d902f603780f30025029600980a500de19a407e40a5802601bc6e8866a80ab042c02a8e0880df004c05e80e900de029407f836d07d2003c5cf88f51216124c099844d1ac2243447883570531029603780ff002602f4074800f173e2434052818b1ac1029600780bd002603fc5cf806f121a057c78584c70e221c4c3b68d19026a05740b082f30272213a037c0bd07aa003c00980bd01fe0be418a810d01d22e7c1b681751e3e3584234871303321c6c03781a9014a06320d4c96f179a243a0ccc90d014a097c79289350c0224b2086c0bd07aa004c05e80ff173e003c07481751e3e043409d82b3121a358425684c70e2634640b082f1031b0f0c161410d802602f407f8b9f001e05d478f890d1ac2242472d88f881ff03fc05e8c411e0103fe074800f017a004c07f8669121a057c086818b9c9623c20afc3d112bd043600780bd0026358433480ff121a043478584c70e221c4c68c815f02b9058649a89371c7e24aa0afc2f306260f820aec91b122638fc48e40ff81d2043409d818b002602f40ba810d062604ec0078669121a3c7c6b082890bfa3c5c07f8935126e1784495410d817a0f5405e82a7021904ce4868133014a213c70f8139816a0662074c00f017a03a404a83d50271029617680a48273119c03b82588267246c72d891481d302f462080e91e0202f2074c0bd0b8e003c00980bd034a0254074890d12121b9407f85fd0bee0c4c73a8132826b387c71d82f1122104ce3148d0481ff3c5c0af893681d3004c62b80bc81cf039c66781af18f1039e0e281ac817b003c47a821f120d0296178892c810716041a840698c923a1a02dc1bd041100e65a980a901d100660ea805b0031005e0ea813905ee0b2400b8e01040a09d200cc1d504760aea00bc17b014a13741918247054d003e009800f002e))) (q (ReplayFast.packedGroup 6 0x29aa0d7c0bd000e00140208edf0222013404680d5092212b421a83cb0e26261c4bc80af8de6157c05780b6809b2434256801111de05d402688fa817b00140038edf008202f2088c0071d2a001205ec00f138610d4388876d017901361178906808300140038303018605cc0bb872707b2363442484910082013408884c9095a08bc52a41118e261aac0de8104809b25cc4d789c302960b3c17080b70c8212b44ad857909920834389871d039a1a4415a82710045010650b897b136212b4008403d81aa083a017c02f0d5900160028041132e00f400788f1045a263a01ec1af007a00144d18041132e001c4d28e27131e0b3402681111b760f5c4ca85fd13320b8414b8212807b06bc0028007134a01044cb80d7132a0a5c17089a7007a2ae42b1898e835f001402089a9134e12444cb89a501c312b40e184c880830014070800f11e2263c4d3808d0081038600289a7000a001c070813d134606bc4c7804b0ed21bdc0268468835f001c71380e1800a26a425680e1001e06bc4c741b5801e263c4d1823111e106be23789a681c300144d4800701c200144c78005095a00440d140e19352269407087110eda1d940a28994834705e44b840058346001424884af09921c4c68c800f036e06bc007823711e506be23780b38462242a002c005034606bc0da80b2820f041c4b940b3892212bc26487131a3202cc0db822f013e27020dac1b5000906be25781b5092213243898d19035d06d671380068347001c00284af027a035c0da800f034506d6002800701ae04f4257803d0347124426480b30e3a1a440d1846f059a295c65f8a02834727044df826d135d00f600384b9007a184c307813d034605f20d9c9bf14d62622002c005036a06cc50b823514a906fe1478ebd135d06f65358107845e25ea023c22f008e27fa082c9bd14d6261a004c579041500160da8005001e0024079ca55121a08c44e14009836a00142578491099206ac3884005895e001455987130d56002400380050922051450282eb00da02d40794005893e1c4400387130d560bdc76581d50eda345420c8ea101b205e424881f9000a29ac1158986800b249c2fe81210f7a02f44b980e5135a133c78c8107020a00120d7c1b702f206bc0de41b587b2003c25781b314b611bc4e141b3800e12441798ac31d2601b20d7c491099211bc3898509131506ae04283e2809b0f5c02640e1892203820d1c1c9071103ee423838501f5057e0638e90828b031c056413d8972121a09dc2a3002903c67658eb081230bdc0ea8e44801300244e1405785b6158c31f8a6b01221aa435686530c1a1b040f4400994d605e44c64007801227341488057001e002400388ff136a04ec516845d133603c45628a308277002402b800f136a23fc0038c57146603fc4bf845d02ea266a07fc4ad079502ee0d1804a80af00244e6805701de001a02bc00702ee00244cd8009145e015c22d83d71431015e0048a31095e131c3898d190d56394405d80b91c9e002400383d9145a1f9406c804b00ae0112078c17512fd03be0bc8a7c81d3116c50c404582f225fa01dc1790546090413c8a5e80130024022803b011a01044ec40af8af20eb41c98ea88083124407f403b808a002401d8007008224da022c0090076003c4d5403f82ea269a004c0070076002401f82170089028610c8a52808b00fc00789c1092211740228175131d01be4df8459136d01164b98eb5137900fe01f890b0083014423784af11e205d4477403f801e23ca017c6f51bf50026004800700ce002401d800f0922001c32a84ad09921c443898d19005e010401f846f13b100fe3b68765156e00fc5588e3f05ea2abc1518241050e05d4541404195d61bc455a403f94ca127455b402f805e24da004c03b001e12440038c57001201bc01f804500820f545f4404189220bc421a8f250e221c4c2fe876d02ea010410b80bc808b12dc6b08095121a0d5c1f482f1008a110201fc06f000e315c01d803e80df00240038c570076124403780af014211741f4804d135217ec1788044815f358404a88f11c962432037c00718ae00ec007849102be1174034c217131d00260038c5700761134004803f82ea11a438986ab001e051401f821714e100fe234871309223c5c2fe8041042e00fa020c13b01ca085c0208a6f097e2aea020cd190d56399c5368e3f14cd00fe248803f093a2af472d8ac8807f29b472d8a688013113423487131a32001c62b803b001e12440d7845d01e20bc45618579089a124401d800f000e315c23487131a3206bc22e80f11e2e17f40748009042e2a3c72d8a848013001c17a814f096e003c73a83e90946117c034803101de0e840ef806f03ea0b2401f8009055500fe12384a307d2003c09e827d004e06c40b180af007e01042698eaf035506be226800718ae057e01d8145801e1c2a078caad0de22a42074c03b02f503860da84c8810b0d5c0ca403b87ae00ea033cc5713b501864d386f1131d01364d2845b133100ee1ec8491000e06fc0bb80e10076113407c806103960fa425c867b02420f04221403b8076001c17d81bf097219ec07084690e261aac2a0849102f20c5415381af0782019c0bb80f101d203b46ba8193009a06cc0af4067878211a43898d190d56150401880d905de393c0368121016a02ec05c83bb01e20514033846703ce) (q (ReplayFast.packedGroup 6 0x1aac72a8e67013103fe1788005092a04fc52080ff1e4903ce0028495121a28cc52384ab09921c4c3558e6714b502662568495098e1c4c68c8e1f0c82052c16e807f0c9e052419e409587a2025404c890d044a295204cc49505e202640798c591c3e3c5c2c080ff002e2b1a07fc5ff14a103ce1fa82f1095a190424a814b025a03cc70f8f17098e160c2c285810bfe18143898d19165e0b7403f864f02920922079c12d092a114c09f83cf143d026617884ad092a04b40798e1f013239542c0896881e703fc1e78550812b0544268800f01e6003c24a82f1012a01bc70f85811379025617884ad092a074407f809483a3395470f8581120d04ce22a8a5681ef113c51e409985e219040e782d9092a052c39f8e1f1e2e01fc38887130e3a160c30485610c1a1aac0a4809901ee0562032c3531cad007600e80651389001e22a8006817b088c4f54065803a074411183d913d500760e8821b03d607a41e98157000a07c44e889cd0e7e1c44389871d0eda1aac348801d026601944ed89c7017a27620f8c45513a107ae10d89d683d305cc4ba41e788aa260a0f2c2231481077e70c84ad08aa39620ecc103010e038c74f41d183a208cc47a41d18442074447b41d787a200120e8c22105c6074400b800f09561d6c484890b0542004a0e8c22106122424485849301c20cd42098928839b182479241cb844224320e4c8f7038708b44d640c7818e09d410541bd87a6008a0d8c29d0705061e1ca857d0aaa07442a44185830a061c306415d85e605720d7c5e105ae0fca0d5c971025625e20cec6091401066616e82db12e5064e16b82dd12ed06461f283f082c3177c1f28e3081e303c40cc8a1081e3088c0b04091931217fc4c1408d94ae17fc522405185ba09ba011c02300a202346b78023032201440468a4d1456126c048890516fe27a40ea82f713423afc52780f1149502360c88a2b149a02345258177120a2dfc4f4849b0db61da42668e671c6d02365158a4d0936274c0c88023134202344828b7f13d2315c5278b710d6a346436d8a4a811b0f6401140579bf2002a028c0230326008c0c88051137628ac526805702ee2414525808d0ac617843298e3680af26ec52689a11496178431a875f1a2a1db462b8391149d01464dd89d300a226840c88177042e2412028c9d3137606445158a4d00ae27a45bf80511209015e4dd82ef029a073c02b8985042e3b4a0c9c9e916fe0f644824191941e28ac0118a4b07b224145bf89e90322293424d83710bc21b6c11689a107661da44dd89fd099a016c1fc89848323283c01183d91a962412083c3031b19023e117808e81eb272415089d68197032c4e484ef11e9032e111822511f5014602881791309008e6fb8023141e2924111884913a5027607a800a806f053c01b408f847223ca011ca4f149a283c0118a4904722412011ca0f1492008c515817305ce08bc1688b310ebe088c3b58691061a0a3c04789a1019627f2047c9d303263af44d040238046023c50b8a33131a295452d80511d6a270c4868223028a276a047c02314922934047809d0322282204ec239045e23cc11188f51d9e02b406a88f0811f283c51582d105ce156c598822f0ebe1da43b58223099a1a44186828f0326023c4b881071d9e25d2047c49b090a0564047809c8327274c06180ad1375027668a80d9013a3af40a2898e813b26443e28ea1013a1062011ca2b149e29345248985141e11ec3b5869119da008a0c8c8fb1d6a25ea0c1ca4502df296c2598a028197126c1688bd9013d02f612080bd0195026632082f11e2e1b3c3028607013105b60bc812c80b70bfc0a881d500b5056e744831e827b386c5ab411d8b2a1072088c30703aa09aa074c0050259035e17d81831d450346063820e819f075471040cb9a321aac30f40bd8c8a2cec0eb8301048205445ee819303220794098819c815f0c04120814f17ba0a8c1588d78813319fc1c0405b813207d42b5805a8133075417f814f1a5e047404c82c9040e033c0f8404d822a128c0b7816d01a2032c10881b11c39010659882ad1c3100f627d8a931b562a72003c5ff1e2d0016002802d141201041ec8005145a00b45048045000e389c01e4045845e26d201ec005007a28ca020c00f11fe08b44da403d800a28c4148802d14120384517402f9b0e035c339402d805e00145168007005a28cc020800f136a28c479584af007a266a020c005008226d40bb899b095e00bc5168f2b14610106002802d000e389c519402d800a28bc01784ad005a003c47f89b5079625fc0ba899b03561c4402080e908d100b60028045000a001c0bb899b05e6036425687e503f2125437484c900da26d4388871305b23454355815902b63a84016809c808312b40028e4b1c66289a01dc37f0e2500be003813d000a28cc01d8175095a00bc0078005136a23fc1e5897e8077001c09e800514660014017800f0b52001c0fc84ad0fca266c5188361136900be0038177027a00145198a2f000a266c17984af14620a4400384c91e4a1c4c3008d1913ee38fc4f187130e220a8c75e803b153d00160028007007a00140208165022202f4026802f02ae02bc1168d40815f0014003802f02ea02f40208edf0222013404680d5092208b421a8a1113e602bc389402f817a00140208111009a023424881af14aa26342af83cb005e) (ReplayFast.packedGroup 6 0x241c48588ef0252022a057c9a704f225c204ac2a3029e025404b858e81231c443898d151a322ea448380911215025615182410956106c62c814b0e221c4c68a86fb012a0bbc5d481691212242c0d289010242064407281030b9d02564d289a7024e058201ec04b005a004c00380f5007a04cc177816f092605e404a83f5015e12cc09583ab14b104ce4d28995134e26a41748132807b001c009802d01ea057468a876d027200f44d440f58096315c07a804b005a004c00383d3052205c417781a307ea05e406d80ae834705e404a41718956268c4d3899b1e620b740d140af8fa62804501897908aa124c0574095883631640a58a81195a1c4c0d5812b1a32025450140f58096315c003802d002605643888d15027203d20b0c99d074a266a082ca57020a24220aec71102b312ac70784c90926295a0a5c0c50956106c62c84c7092628ea09ccb37068a23e2093c4ab134626944d3845509263cac234898f0e262ccc5a986fb02c2267206dc12b01b5012e0038dc10095020e09e817c80eb27cc2598a1680cf12440ef404b805a004c003804b043612ac4cb8a110fae285403588fb00ea25ec03382dd08a63cc450383dd141101d64cb8a1509260bbc20d813d141601d40628cad01061c540958a170d1627cc1808a1306fa177c2998e7c81e328444d88f2b142901e64fb84b31465012e0788012805b012c0038013005a01e462b8aa7133e0bbc0938a291486291c00d8d150eda05a449386c9024217f407289fa824f0f7c0964079800e00b40258127002e267c2578139148229142ad849900f104e600b83d31451049e009804b13720864520407982f2260a025c07900de012a091ca5b147a26346fc8a588097004c0eb804a82030f3c07c404b800a16d42688005001e12bc0808493079e03e478684c70e263464479804b1e2225842ef8966820300141e780f91cc63c3448540f5934608944784079800e075c03781b4805b01e401683d9025902be16e84af109e32b42638d4900ad01e6002807907a604b203cc07900090276249848f165501e600383d302fd019e24a82ef095e32b442784c700a602e43898d190df201e2016c013005a01bc0f28a0c80af014c04e815880272714003801300ce015c4eb80af12ea125407a89db02ba077c4e883df000903d60098c5700ad02be0bc806680af001c0098991095e019c0bc8057139a06b4559405780ae0f3c0d4405792ea12540038991095e275c00984c70e26052c24a8007132212bc26387131a321aac3e282eb195a213c091812700ae2762033c0af132203d407489d70312019a07ac3d1015f0404074899113ae27544e684ab156612440c487110e26276c68a8d19166e271c4ec80f50272156c16380ae820305ec4eb8101001e005c5998b5303e212ac00e8103098e1c4c37d89d90322273a080c99101ff12bc07ac9d513563cac4ec401d8926123c5714013800e00b44e480ff000a27444c884ab003a0b944ec80f5002503fe1ef89c9046a2752016c00702fd007620d81f113ad001e00e8007005a05dc4e4402d800e271401680ff000e0402075ca7714e629940758a74820304044ed89d7095a05d44ba849509921c44389876d0eca052e4e38241054609e44ec410193ae040400289cd13a207c424884ab09861c4c68c8175027104064ea89d711ea05d44ec897502022b144e789ab001e005c0f884ab1c1e126473287130aa6176435581f303b2366a07fc0ff18ae03fc003801d08262b3207fc0ff02ee00b207fc007005a271407f89cd11ea276c0ba817081ff27640a5812d0956124c4eb89db03e205d44ba80ff0ada1cfc72d8713138e0a8c357414b82a205d44ec800f13ae276c0cc84ad09a20abc4e740ff91ea25d472a89aa805b001c00e89c8800f001c0bb802d003a277a003c02d11ee00b400e800713be315c07f41338926077a001c4550bfe000a07fc22513d5012638980c4805b00b400e804902ee05cc4bd84951426104c508806f141a3c6c3898d1907a6282423d8a1480df0f4c002404980de00b40248175043a23bc20989071e3e005c255800f0eb6242426387130d56346448584c10c8a05446fc848908f60fec480808711fe154c39b80e317d9028624984990992154c38984d517d901be016841300de03fc483406f809200b4209817500de02844e0408d879e288a037c199020a01bc002812d095611540468f2b1e6226d2037c4c10c8a0544249810500de134439b80e3025a3c6c22a871302661aac68c81d080df0414032806f08b2052c62f41d189120fec043834280cb07444e08065131507460828133020226dc0a5cac5146d04ce4b980bb130d041652889bf158a262207fc21911e503ce0828a2c811b261c72a89bc809300b400e8413009223ea019ca15141626c40198a12805b0074046800702ee05cc4bd4007811a00740168a15142e124c50980f3000e04b2079c8fb001e0292048c04b11e500b60a88d3f095a0244016800f02ea25cc4c4898b05b613441578980812305d44c4898b0122079c0014095940237e44fc408d811a007404a817707b212b450881410eea1bdc1e98ab31411026627d89f2812b05dc50b408d812a03cc07f84ad000a04b404688ff00361db46d58908811b023422a8133093a28ba046c5a905e2001424a8e1f1e2e160c2c28605011a12b424a84c70e26)))) (q (q (ReplayFast.packedGroup 6 0x1da468a84cd02d2345431f814d02d6061402b402d84ea089c106402585ca0b3425784c7004200940388710804b0b342578047098d005626084270b710026012824d000600640048015027605f417e81d5029e03ea00ac019004a093400181d5001200540168e13019e00141488aa7006a04f41c485530072011403a818315720b44328875f0ed234543b686f70996131c3a88927012d00e6002899f132e025402a4035802a022a016c025049a000c00c8e27002a19cc0128009007200b4041803480730054339802500320024154817d16660f742a080f908ce341c0e38ce4805b001400a8a0d046a290200ac025049a000c00c81d500120bdc00a81790072384c0678005012218740168313189609941e282068073009400c824d0006389c0128019049a000c0bc8103001219ac01c800502861874048817100de00b40c18713195634dc0d54091800a267c52289831d76291a02ac9a9082a265200cc24d000600940048019027605fa00cc00902fe009412680031ba200941268003002a0bdc0ea809100aa099400b800f0c3a00b41898019198a06ec6494091801205fc012824d0006002401cc1d505ee005401c817b014638241e44025804a093400183050121026e0028f12812302440028009154e027c308809b08aa28bc2378a56813702440028009049a000c4cf8a4701360ed43af409f812200140048aa7049a000c14884c70e221c4c3b68d1900c2026c04f83b514661bc44e1409f94ae3c7452d409b9452291437889b88133267c2298998812f03dc5234095933a113c4cf407d829a131c3888d150e260bcc70f86bf08323a840a485450a36181421184291b0601f41cc409187a20092045c00902f9020652989c1045e285203cc00500f228a203bc3d311e101d603a8a0c804b0024012829100ee12ac03787131a3202040788091045e270404f89b481030094148800900ee01bc3898d190e2234540308b3701020904126800305fa12ac151828700ca0094148800900ee01bc3898d190e2234540308b3701020a8c255824d01ae000a040c9f7135e1bc4501406180c2266a03bc005133e28a452089b904022912037c4ab0241011617282eb13e500f60378a40804b0f4c01240278b6a1342012c027049a000c0a38009004e00940bd8117007a01dc5538045025901de22684a107d23a3c13080770a8203b201ec027001205fc1b680250b6a1344096861d079e119401e4027804a00240bd824d000616d479a80270cd501163088d3d08aa3cac52b402796ae026c5d984bd0b4a1cdc1f68377004d00961268003008a051c004817b176605fc18985b5008a093400180250482163c72981db050a056a012c00902f62ecc252817f062616d40228645049a000c25e839b0b4a10ec7128081019a034c0a1827b00490116004817f015e01143358035025901161268003001201140bd84a5176600c4040c4b70736046a022c24d0006082c335836d020215e41e7846700ee037c022406f845e26e2032c9c3146611bc52d405d845a285201cc1d50071012e04c8a16808b243448088f9091e02da01ec02d1a2100d620d861d005a118c62c8d10805b180c0ce8a58801300241268e950005009673d8324801b01145044009804a09340018867049a000c006817500120c0c01a82a9012e081a004c00d02e600b40ba800908360934001846318b200f423487131a32012c05684ab01e2023c048404b8552017467281c5191500f60b9817517663a5c3b1813119160aa40e28ce4801b00f41268003098a0934001800d10cd00ce52b8a511e6228ba006c03d00ca00b4025800d048200cc12680030606168c037827f0416081c0ed8131023202042eb8269032e031a040c5f10bde09d2037c151060609040ee806f0592076c0988ea703820202037c28b0372302a019c291007a00b4004841b049a000c2318c59029630d438982c10d563464079823500650036126800306060aa47978d8d0012106c0068e5306aa039a032c3d30097060401ec24d00060354016824d0006051c126800306063634016824d000605dc1b6800910ce12ac20d805d16ce003405580dd0eb63c7c26387110eda243427d88f8805b093400180d5049a000c107866a801300b40048177025900b60eb800902ee03a4096800902ea05442688017020211a43898d1900ca242c0828901033237f2012c24d01aa000a004c24d000600b4012806f000a28a408e8a0d148e124406180091e09009601e824d000600b4061804b00de136c5068a41045e26e40568025022227ec2bc80b7148d01be1e9802c809701bc016403d82e600b61268003025a00140c0830304e62ecc0648e9704b9002e2278a268007012c01684ab0026001c01e82f504820a8c045809502f2000c17780e507ea056438887131a2a0a1c3558169168e20244c68a5b0252049400540e582961c4438982871a32048a04ac2a304820bd4001809502b9000e4d289a7000626a2057c66b06d9025668a828717522432045c04b18ae00f4025802d0956004c003808b012a02bc08180f501ca048678d8ab3145d039617784ab0e22345407281688207124c24a898a81eb004c016804b007a001c1e9808a81cb048414140af87a605c204ac179011502460db8a2c81170a8c12084ab02b21c443898d15012a02bc1778091175205a45a381e10ef6) (q (ReplayFast.packedGroup 6 0xf2c4e0806b875e26fa008c06b02ee004202cc4ab14a6016452840118022003c03580830172001c11280e6817301ac0038011001e01f409640838022003c096806b000e315c03cc07914a501ae008808302f2003c035808d81ce004a035c011010605e4007812d0956053c0018c570c8a023405080b900d6264c048837505ae26744cd81e309462d4c0548553097a0e6c0f640b982f2003c04a812c8143124c0c58906811b00440418179001e04b44d3890b1752117468a80af0e220d9c046409580fa23da045c00d121500d671f85e1053d004600881750022315c01a808b13aa25d44d58ac502ee23d2045c01102ee00440038035011613040a88645012a25cc4798b4b1d6a26dc4da80e309a21cdc09684ab014102560088007006a0864045cc57137a261c0458177120d022e62b8ad30bc2294201ac01118ae294c4e0823102ee242a008cc570c8a004403b803501fd01de0a78009134a264c4d3898f13460ebc05d80cb02da0dec774403582f2053c004803500ee01ac47b4077895e05e40a782d700ee01ac798890900fa23fc157816d06f6240203bca51120e38fc3598344806b295c485834508ba34540578ef70e2213441e7864308d1004601a801101fd00d600489a51326269c4c789a312e20ebc5628077019500460818009095e0bbc0088193011625dc4d689ed13d61be41578034811700240088193095e022c4de806b1e6223cc1e989b4811712bc10c8a51130e0ebc2f080d115a60f4c4834011895e040c008845d14620f4c4854083801a05ea040c98b14ae011c51d407d92160ebc484406f93160ebc4c44019803223da029c4ab09d1006e0e78250801b0f4c002800d095e006c0628a4500a62904004837513cd006e00d800913c628c41d78a2e8037014c004801b001a12bc03789ef13d63cc40bc819280df006c0bc800d095e014c03e806f004a389c008406f801a12bc02980f7003601f40bc806e80fb0dd403cc3af14a101be00682ef095e014c057806f0e2234540b580b902d204a438a868b0e2e1a3437787130d5620044c58a5714a6133c78c8455030e10c403e83d71445014e0128c57003500464c58011138100f652d83af14b100ae05789e3146628c40d78a2e804b00f400684af000a00940628a4715660ed43884025801a00ac75680790922036c012402b803600340158145007b0f6402980050079014e040801b001a03bc029408187b20034257849100ea01bc17787110e261c5c38a8d150eda1aac377868d0d1605a40b5808114aa29640c38082805705e4015408388aa0f6452a800313e2202400680b90252124400d817901da3c64267843100fa0632040cdab09ae294203ac49113b6059c4eb402b94fa014c0158a59131226fc03a81b280a728cc0b38a2e8057115478d87110eda3c744c6802b1385009650281df1401006e00d800d141212bc1ec8a11001203ec4ef401b80a60094424801a80a7057c012c3d900a60024012405387b2003425780f9044602fc5294025817a004a00dc01b142e00340028a47001227c41658a3309220b9404a8a5880370034179801b14120324010c49103be284a00dc009000a006c01289e28037002400683d9003627ac06689ee80370f640578053001a12bc16580d10106006c04080cd036e00843af4083896605bc06689fe803700342578ee500350096514836b145d00862598071004200940df405380a6276c50b83d90219014e006808b07b203d4029810b1399014e006849101061244079800d095e036400987c513aa0b2c559822f00da2b0c79287110e261c5c2d6857b0afe16bc68a80710996014c010407580ea00aa006c00d0185035e0ef89a4801b05dc00640d1800a290408280c4801b0034061c009132600144cf89a7075e2692006c173001900f60798a46801b05f400483d901ae0c0c061800d13be27ac1178d8d1359003607e800501ba00f406880dd020e03a40068a2c81d312ac0028ab30e261aac53580e8820f25cc1178986820b0dd452240dd8186041a06bc3d901ba035c07eca090192284425580fb86ea285206bca7d000a03ec06b81e513a1035e25580d681f703f44ba40d781ae03e607b89cc81af1324171822301ae294a07bc9d506ea276207aca091392135c50840f3800a274452084d7018903b64bf8975131a135c4c340e99372270c1b589be81cf27444ec83af13ad03964e489db06d6275a06fc4551311037600180071325035e16a871304a61c7206ac2e30129034e25782e50361033e60b8d1b1c7d02fe249863f05ca12bc0a682cb1ce613240fd87130e3a0ad468c86911842093c73840538c82014c0a68423024a18143618397017e1a740e983ff06320ad4195818f049e13f2066c2d1092612bc14981e2819700144cf40c9800a2832063c5a9019503160028a2881170b9404540b79646008a057c2910045000e1268002815b12d41b040ab89921c4c051c6ab1a320744028409f92220f2c52e402b895e12440154097895e3cac22e8360804312b4010409589561154162409186520312010c2e70041022e17982ef15b900e632084530071020e73982031e0901f60d08531074e0de4212834f086e18da03ac6a900e334543b684211d41015e022836b1609015625484c8808f3ae4355871308b2044c084404589f61a3c279403980fe158403e40358ebe) (ReplayFast.packedGroup 6 0x2e008801d0016009400f401d802200744d484e5002228cc2488007000a014c264871d0d2200744d4800913e2000c2798a05004a295402d822d1385009611c8006803f0044270801d829e001c257801d002200244f88a5b05ae036401e8a59025a0abc2688a3c803b12bc008800913e2001c06c8003000a28cc096849109921c4468a8b37140a296c032837514aa003e2cb8ecc80170f4452a4007801a053c0088009121a242400c890b012a12b416b8903055e00c44804003801e009c00e83d10006002c0d34003800605d40018173001e0154001800700160044072400f803a12b4001800b000e007c0178177004a011c00780e6808f26ac1e58974804b000c0bb8024805f002c01389d504722722013c00d004b002c47a401f8016000c4ea8175000605cc063401d80160122009c3cb1381002e00e80d90016004c1788003000e054400f80250062009c25f812d092a077c1e88a2e804f01bc4c1402581b200940138017010213ac5a58ad3136d009e24a81df004e28e2012c9811312123c0ef81d71305007e00e800b00260bc4001800702a2007c0128495097e04fc5168a5109a2077c52040258006001c009800b003e05440088987131203b40a084d10eea013c4c1401f803e2a0409f401f803e294200ec0250016004c00181771e3e007409f8046803b0bc400e40258016344c0098025005e0f4c111804787a2241a017c3d311f500961788011004a0076002801d1205002e0018175008e000c01780d900260544005812d09a2088450583d1091e04fc508400b808e00bc009822107a228441e78141140e002c3ba4047805e011c026402180422822026c2210149011e017800301b200140968013000e011c24880b71412013402b404781b2001409682f103be0884509402f800605d40018173008e00bc02ac1d70259011e00982f1001a00bc1e8801c805f23ec11189068027004401c802f002626340088003000e2d2c51e8151007a134452340398022296a017c013000600540034027805e3ae200ac01500220094002898d146624340298054802b004424a849114fd004e001801102e6072c0ab816500223502001c00d0005002e37b83668007000c4c880030016004c03482f1002e269c24980d68027000c013400b91e2000e0bd800b002a053c0018067008e004c25785a9009201ac1d183db13b2124c16b89cb007226aa035c2f3002604bc4e689d900c610d2033c00f00060232031c2d70c8212bc0a687110e261db403881851a32196c32c807f0c9e181c302805d8a8a179c21f4003829e002c00180468057004401e40038006005402e84b107a20044015405d80060252023c12d00631344002401d9212019c47f400b802a00741e88005025a002c031801280170014005812c803b00541e88005025a000c48088f70122242a005c0b70962002c7864015802a268c02384ad00ba005c00a801d0062027c5414031827e12544b8401d80ba00c4035801c80bb007400a80471322106c0a087750dee11a41e78098808f00540134031802a009c4c8813f091e2672013c0111351007600880151352264426b899a802b01740138047002a01f400b812d003a12bc008808300e603aa00ec4af0022020c07584af05e60074252814f09921c44561857900da02d41cd84b7010a0654723803104aa10ac03d80a702c61d2c47e4083879626aa03ec05d0312009c4eb4063939e02444ec405d8092009e00a8047068a01746b18063013a34543888469004e34f2031c45d008d017602383451a2a1c4400a845d092a018c02e806b00eb00444c6406b829e1344096405d891e0172031c0111c1e296202ec0111479011e47a80471216024c05040478022243200ac015008e2734002812d002201d2024c01113b5011e25880471ac628b2023c4b1002228ca00ac8f50022243448384d711fd0046004800d009200540e4804700222dea024c011002a277a023c00d002a001c03e40378e260cdc051403381f62822017c6ab0091007e4c38047146d006e0478907045a26f200ac00d003601ac01782d7049a00440078017012a12ac1d78091142628e403e80150066090c11080e6802b130408a801114262d4c087822113ae005401b801f023d00be00d802f13b2389c00d802f13b2075452b8011142a0b2c485823914a60dcc05a80d30486269a017c01b002228540068a5705c6305c36b86f70596005c1b380d514460f3c057401b801a006c48489bf002208b4509401b80ba124c00883af0bc204b400d80cf07660b8c09a802f135e08b447c401b80ba38fc03583af025a00143af807d05ae18fc0a7824d002226c474d84d1079e030400d873908ce0a940318bfe80fb00440bf405d9382022c008805c80d7003400881808037272400d89f2802300340088dd100fa01ac62b8083016700244f789ad13d62b140ba89768107002403588f680fb01ac62b8077801227bc4d689eb080a264a035c07700d6004403e812d1d36001203ec4ab02ea020a035c06b00ef005c62b807d046e01e2035c077000a01ac0964077802237440bd814f18ae1914035812d017602cc01d84af00ed00ee2498f2b099200ec4df40b38c8a315c0bd814f00d604b405d80b3138102ee52989a314a20b5c25782af06f628da035cc5700fa01e403580b984622702035c4ab1e5601aa041c07d00de))) (q (ReplayFast.packedGroup 5 0xc74384400b802a124c00584ad098e1c4c68c80010db6262200ac0011315003e00081808017000403a4007802a0006001800700120004007801b13be002c01481c28017002c004800f13de124c00d89df000e03640018005025a08b4782895b135a15e43048ecd13b9006e005800f0012000c000801b13c600a44d689ef0f9a16a40fc80ad004d006e000800305ee002400789ef001612b421a846f0e2226b40ea801b1d96277402d8992801f000400580070006003c00e801f0926008401484ad099208b438e819f135d0086005801d003e124c165800f000216a400380d9000607e4002812d008a1f4c4fb84351e0a256c38986070c0a3464327805d0ca1007e00e800b001e280c00380d9008a04b400283d10001007600e84930002002c256800701b2132402a87110eda0074249800f000216a4005800303f2004427d804b02ea26541798062803b28540078175134e000c17b8a030016006c4e082d30336295a00dc00b05da000400380d90006005c0148609015e3c92007c00b000e003c00d801d0926038411689be803b001c11689c08037003c00580070036007c0ba8493095a13243898d191c7e26fc3fd801c803f006c249800b095a13243898d191c7e284a00ec0971349006e007800704522702007c003001e0006005800701b2000400e801f00be011400b801a803b002c2568007005a03c4018801d14a600b44de87f5001612b4078800303f202b4010401d805a002c256803b00160004003801d000612b401680f105ee03640a789c114060b4c012812d02ea269c2688ef7005d00960058001095a00b4078801100490076256801d01a100b6000800b0012001c06c8017006600b44f789dd09260bb40e64033800e036400b8001001628444ff84b3004100b600380d9002e002c2568003003a02a401682d71a6a078a016c00701b2005c0088a15004b05bc01f401d895a02bc26487110eda13ec501837513ed000600380d90002007c00e801a803f002411c89ea803b000400380d9002e009403c4001801612b4003800101e200c4003800b095a0004078801d14a61fd44de8493012e008200ec007001612b4000803b0171000600e800305fa053c0ea81f516a602a40f782050002010c0a9802c803b002c00380d9000602bc00e8f050af23b3400d401d815e002c256800701b213243898d190e221db4002812d001200d402c801d0066007c0ba8060806b27bc4f589e3008227b200ec00701b2001409680af001612b402c8033003a05d44d289a7013600d2018c0b300ed00be09b8d68804f05d44c9402182ea268a00fc189045626fa00ec00305e6062401080b1145d) (q (ReplayFast.packedGroup 3 0x1e2508495066e02aa002c00b089a003c24a8007095a00140098015025a040425083e914ae014464a4015892a113420d8c5916d6295c250803702b1004e0078007000a12b422a845b002e004c1e785e11ac22b4c4d940138026242a002c005002a04b2007c0011312000406f800f08b6355a00ac75b08aa12fc517400f800a260a003c01117d20f3c003400b801a003c00a800a8007000c00b81550e7d005616a84950006005400d84ad00fe131c2a987130d56346426786db010e24246978e55137d006e01580170022243452c8eb31385005624a8003007212b426387110e261db435584cf1216295c04489c1002e) (ReplayFast.packedGroup 2 0x1800107a2001a000c005000206f2003c0011dc1001600089048007008c000c009001a000400584ad000600140074003800a005c255800100160044001844d089e114c00c89e513c2127400389e2802300144f7400f80320f2c4d64001800a00044bb400b802227c4002c00d0009))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22261 : (runProg 6 (evenMask 217) (s22261,get4 s22261 0) p22261).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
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
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [12] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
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
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6505 := (m.poolC false [27, 43] [12] 0 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  intro h12 h20 h24 h64 h76 h80 h83 h88 h94 h103 h104 h112 h124 h126
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s22261 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4113 u12 12) u76 76) u126 126),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u24 Z1155 24),(R (R (R Z4999 u12 12) u76 76) u124 124),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2159,Z6508,Z2159,Z2159⟩,Z3006⟩,⟨⟨(R u65 Z226 65),Z4434,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1402,(R Z5176 u126 126),Z1402,Z1402⟩,⟨(R u109 Z2322 109),(R Z6847 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3324⟩,⟨⟨Z455,(R (R Z4744 u12 12) u76 76),Z455,Z455⟩,⟨(R u93 Z1592 93),(R Z5661 u126 126),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2550 113),(R Z7781 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3716⟩,⟨⟨(R (R u80 (R Z829 u76 76) 80) u112 112),(R (R Z4914 u12 12) u76 76),(R (R u80 (R Z829 u76 76) 80) u112 112),(R (R u80 (R Z829 u76 76) 80) u112 112)⟩,⟨(R u104 Z1851 104),Z6078,(R u104 Z1851 104),(R u104 Z1851 104)⟩,Z2796,(R (R Z3976 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4188,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z1209 24),(R (R (R Z5018 u12 12) u76 76) u124 124),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2199,Z6578,Z2199,Z2199⟩,(R Z3050 u124 124)⟩,⟨⟨Z288,(R Z4544 u124 124),Z288,Z288⟩,⟨(R u20 Z1431 20),Z5297,(R u20 Z1431 20),(R u20 Z1431 20)⟩,⟨(R u109 Z2360 109),(R Z7157 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3417⟩,⟨⟨Z512,Z4799,Z512,Z512⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5787 u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2589 49),Z3767⟩,⟨⟨(R u20 Z941 20),(R (R (R Z4932 u12 12) u76 76) u112 112),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6184 u83 83),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2831,Z4035⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4248 u126 126),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1281 93),(R (R Z5043 u12 12) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2236,Z6674,Z2236,Z2236⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u103 Z330 103),(R Z4612 u124 124),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u93 Z1494 93),Z5474,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2424 109),(R Z7521 u64 64),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3531⟩,⟨⟨(R Z560 u76 76),(R Z4836 u126 126),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1758,Z5968,Z1758,Z1758⟩,(R (R Z2679 u84 84) u124 124),Z3829⟩,⟨⟨(R u20 Z1004 20),(R (R (R Z4964 u12 12) u76 76) u126 126),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u104 (R u103 Z2009 103) 104),(R Z6350 u83 83),(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,Z2877,(R (R Z4063 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4370,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1353,Z5069,Z1353,Z1353⟩,⟨(R (R Z2290 u76 76) u112 112),Z6803,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,Z3258⟩,⟨⟨(R u24 Z365 24),(R Z4696 u112 112),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u29 Z1554 29),(R Z5557 u126 126),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2513 113),Z7715,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3635⟩,⟨⟨(R u80 Z712 80),Z4885,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1815,Z6012,Z1815,Z1815⟩,Z2752,Z3874⟩,⟨⟨Z1095,(R (R Z4981 u12 12) u76 76),Z1095,Z1095⟩,⟨(R u104 Z2075 104),(R Z6422 u83 83),(R u104 Z2075 104),(R u104 Z2075 104)⟩,Z2959,(R (R Z4083 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4117 u12 12) u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1196 u83 83) u88 88),(R (R Z5003 u12 12) u76 76),(R (R Z1196 u83 83) u88 88),(R (R Z1196 u83 83) u88 88)⟩,⟨Z2175,Z6528,Z2175,Z2175⟩,Z3018⟩,⟨⟨Z261,Z4471,Z261,Z261⟩,⟨(R Z1410 u83 83),Z5212,(R Z1410 u83 83),(R Z1410 u83 83)⟩,⟨(R u109 Z2326 109),Z6863,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3331⟩,⟨⟨Z478,(R (R (R Z4748 u12 12) u76 76) u124 124),Z478,Z478⟩,⟨Z1606,(R Z5735 u124 124),Z1606,Z1606⟩,⟨(R u113 Z2554 113),Z7824,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3733⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4918 u12 12) u76 76) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u104 Z1857 104),Z6090,(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R Z2810 u39 39),Z3994⟩⟩,⟨⟨⟨Z35,Z4211,Z35,Z35⟩,⟨(R u24 (R u20 Z1213 20) 24),(R (R Z5023 u12 12) u76 76),(R u24 (R u20 Z1213 20) 24),(R u24 (R u20 Z1213 20) 24)⟩,⟨Z2211,(R Z6600 u64 64),Z2211,Z2211⟩,Z3060⟩,⟨⟨Z293,Z4556,Z293,Z293⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),Z5309,(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨Z2382,(R Z7382 u64 64),Z2382,Z2382⟩,Z3451⟩,⟨⟨Z530,Z4812,Z530,Z530⟩,⟨Z1723,(R Z5847 u124 124),Z1723,Z1723⟩,(R u113 Z2604 113),Z3774⟩,⟨⟨(R u20 Z992 20),(R (R Z4936 u12 12) u76 76),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1945 u40 40),Z6210,(R Z1945 u40 40),(R Z1945 u40 40)⟩,Z2840,(R Z4043 u126 126)⟩⟩,⟨⟨⟨Z87,Z4316,Z87,Z87⟩,⟨(R u93 Z1293 93),(R (R (R Z5047 u12 12) u76 76) u112 112),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2240,(R Z6708 u64 64),Z2240,Z2240⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z340,Z4620,Z340,Z340⟩,⟨(R (R u93 Z1499 93) u94 94),(R (R Z5506 u124 124) u126 126),(R (R u93 Z1499 93) u94 94),(R (R u93 Z1499 93) u94 94)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z7581 u83 83),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3575⟩,⟨⟨Z618,(R Z4847 u126 126),Z618,Z618⟩,⟨Z1762,(R Z5980 u83 83),Z1762,Z1762⟩,Z2705,Z3848⟩,⟨⟨(R u24 (R u20 Z1008 20) 24),(R (R Z4968 u12 12) u76 76),(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,⟨(R u103 Z2016 103),Z6378,(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R Z2888 u88 88),(R (R Z4067 u12 12) u76 76)⟩⟩,⟨⟨⟨Z141,Z4396,Z141,Z141⟩,⟨(R Z1358 u94 94),Z5090,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u45 Z2297 45),(R Z6811 u83 83),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3299⟩,⟨⟨(R u104 (R u80 Z388 80) 104),Z4720,(R u104 (R u80 Z388 80) 104),(R u104 (R u80 Z388 80) 104)⟩,⟨(R u29 Z1564 29),(R Z5581 u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2518 113),Z7724,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3645⟩,⟨⟨(R Z747 u16 16),(R Z4899 u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1822,Z6020,Z1822,Z1822⟩,Z2770,Z3878⟩,⟨⟨Z1120,(R (R (R Z4986 u12 12) u76 76) u112 112),Z1120,Z1120⟩,⟨(R u109 Z2110 109),(R Z6430 u83 83),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2965,(R (R Z4088 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4124,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1200 u83 83),(R (R Z5008 u12 12) u76 76),(R Z1200 u83 83),(R Z1200 u83 83)⟩,⟨Z2184,Z6546,Z2184,Z2184⟩,Z3038⟩,⟨⟨Z267,Z4499,Z267,Z267⟩,⟨Z1414,Z5221,Z1414,Z1414⟩,⟨(R u45 Z2331 45),(R Z6882 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3339⟩,⟨⟨Z495,Z4770,Z495,Z495⟩,⟨(R u80 Z1642 80),(R Z5752 u126 126),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2558 113),(R Z7832 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3758⟩,⟨⟨Z926,(R (R Z4923 u12 12) u76 76),Z926,Z926⟩,⟨Z1868,Z6146,Z1868,Z1868⟩,Z2820,Z4007⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4220,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z1217 24),(R (R (R Z5027 u12 12) u76 76) u126 126),(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2220,Z6644,Z2220,Z2220⟩,Z3067⟩,⟨⟨Z297,(R Z4580 u124 124),Z297,Z297⟩,⟨(R u29 Z1475 29),Z5419,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2394 45),(R Z7494 u83 83),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3458⟩,⟨⟨Z550,Z4816,Z550,Z550⟩,⟨Z1735,Z5875,Z1735,Z1735⟩,Z2645,Z3801⟩,⟨⟨(R u24 (R u20 Z996 20) 24),(R (R Z4955 u12 12) u76 76),(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,⟨(R u104 Z1962 104),(R Z6232 u64 64),(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R u24 Z2853 24),(R (R Z4050 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4336,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1316,(R (R (R Z5051 u12 12) u76 76) u124 124),Z1316,Z1316⟩,⟨Z2245,(R Z6730 u64 64),Z2245,Z2245⟩,(R Z3182 u64 64)⟩,⟨⟨(R u103 Z344 103),Z4672,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u29 Z1504 29),Z5522,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2502 49),(R (R Z7617 u64 64) u83 83),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3613⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4856 u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1788 u39 39),Z5992,(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z2731,Z3857⟩,⟨⟨(R u29 Z1057 29),(R (R Z4973 u12 12) u76 76),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u104 (R u103 Z2059 103) 104),Z6386,(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,(R u113 Z2933 113),(R (R Z4072 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4414 u126 126),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1364,Z5101,Z1364,Z1364⟩,⟨(R u109 Z2313 109),Z6829,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R (R Z3315 u112 112) u124 124)⟩,⟨⟨(R u104 (R u80 Z397 80) 104),(R (R Z4734 u12 12) u76 76),(R u104 (R u80 Z397 80) 104),(R u104 (R u80 Z397 80) 104)⟩,⟨(R u29 Z1568 29),Z5587,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2524 49),Z7734,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3661⟩,⟨⟨Z776,(R (R Z4904 u12 12) u76 76),Z776,Z776⟩,⟨Z1832,Z6030,Z1832,Z1832⟩,(R Z2781 u126 126),Z3882⟩,⟨⟨(R (R Z1143 u88 88) u94 94),(R (R Z4990 u12 12) u76 76),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R u109 Z2122 109),(R Z6438 u83 83),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2992,(R (R (R Z4103 u12 12) u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4156,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1205 24),(R (R Z5012 u12 12) u76 76),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2188,Z6556,Z2188,Z2188⟩,(R Z3046 u124 124)⟩,⟨⟨Z281,Z4520,Z281,Z281⟩,⟨(R u20 Z1422 20),Z5240,(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨(R u45 Z2336 45),Z7003,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3375⟩,⟨⟨Z505,Z4777,Z505,Z505⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5780 u112 112) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2579 49),Z3762⟩,⟨⟨(R Z930 u84 84),(R (R Z4927 u12 12) u76 76),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1894 u39 39),Z6156,(R Z1894 u39 39),(R Z1894 u39 39)⟩,(R u103 Z2827 103),Z4024⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4239,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1221 24),(R (R (R Z5039 u12 12) u76 76) u124 124),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2225,Z6660,Z2225,Z2225⟩,(R Z3075 u64 64)⟩,⟨⟨Z314,(R Z4604 u112 112),Z314,Z314⟩,⟨(R u93 Z1490 93),Z5436,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2420 109),Z7512,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3500⟩,⟨⟨Z556,Z4825,Z556,Z556⟩,⟨Z1752,Z5960,Z1752,Z1752⟩,(R Z2675 u124 124),Z3820⟩,⟨⟨(R u24 (R u20 Z1000 20) 24),(R (R Z4960 u12 12) u76 76),(R u24 (R u20 Z1000 20) 24),(R u24 (R u20 Z1000 20) 24)⟩,⟨(R u104 (R u103 Z2004 103) 104),Z6268,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,(R u104 Z2869 104),(R (R Z4055 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4356,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1341,(R (R (R Z5055 u12 12) u76 76) u124 124),Z1341,Z1341⟩,⟨Z2254,Z6795,Z2254,Z2254⟩,(R Z3234 u64 64)⟩,⟨⟨Z353,(R Z4683 u124 124),Z353,Z353⟩,⟨(R u29 Z1508 29),Z5535,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2508 113),(R (R Z7631 u64 64) u83 83),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3619⟩,⟨⟨(R Z694 u16 16),Z4864,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1800,Z6004,Z1800,Z1800⟩,Z2743,Z3864⟩,⟨⟨(R u93 Z1077 93),(R (R (R Z4977 u12 12) u76 76) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u104 (R u103 Z2066 103) 104),(R Z6410 u83 83),(R u104 (R u103 Z2066 103) 104),(R u104 (R u103 Z2066 103) 104)⟩,Z2946,(R (R Z4078 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4423,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1382,Z5158,Z1382,Z1382⟩,⟨(R u109 Z2317 109),(R Z6838 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3319⟩,⟨⟨(R u1 Z420 1),(R (R Z4739 u12 12) u76 76),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1582 93),Z5607,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2530 49),(R Z7753 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3677⟩,⟨⟨(R u80 Z817 80),(R (R Z4909 u12 12) u76 76),(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R Z1839 u40 40),(R Z6052 u83 83),(R Z1839 u40 40),(R Z1839 u40 40)⟩,Z2787,Z3958⟩,⟨⟨Z1148,(R (R Z4995 u12 12) u76 76),Z1148,Z1148⟩,⟨Z2151,(R (R Z6448 u64 64) u83 83),Z2151,Z2151⟩,(R Z2997 u126 126),(R (R Z4108 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z4114 u12 12) u76 76) u126 126),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u24 Z1158 24),(R (R (R Z5000 u12 12) u76 76) u126 126),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2166,Z6510,Z2166,Z2166⟩,Z3009⟩,⟨⟨(R u65 Z232 65),Z4447,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1407 u83 83),Z5208,(R Z1407 u83 83),(R Z1407 u83 83)⟩,⟨(R u109 Z2323 109),Z6849,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3325⟩,⟨⟨Z459,(R (R Z4745 u12 12) u76 76),Z459,Z459⟩,⟨(R u93 Z1593 93),Z5662,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2551 113),(R Z7786 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3719⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4915 u12 12) u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1852,Z6080,Z1852,Z1852⟩,Z2802,Z3980⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4196,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z1210 24),(R (R (R Z5019 u12 12) u76 76) u126 126),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2205,Z6580,Z2205,Z2205⟩,Z3054⟩,⟨⟨Z289,(R Z4547 u126 126),Z289,Z289⟩,⟨Z1440,Z5299,Z1440,Z1440⟩,⟨(R u109 Z2362 109),(R Z7169 u64 64),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3424⟩,⟨⟨Z524,Z4802,Z524,Z524⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5800 u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2591 49),Z3769⟩,⟨⟨Z962,(R (R Z4933 u12 12) u76 76),Z962,Z962⟩,⟨Z1924,Z6192,Z1924,Z1924⟩,(R u103 Z2832 103),Z4036⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4251,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1286 93),(R (R (R Z5044 u12 12) u76 76) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2237,Z6680,Z2237,Z2237⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z334,(R Z4616 u126 126),Z334,Z334⟩,⟨(R u93 Z1495 93),(R Z5476 u112 112),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z7556 u64 64),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3555⟩,⟨⟨(R Z561 u76 76),Z4837,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1759,Z5974,Z1759,Z1759⟩,(R (R Z2680 u84 84) u124 124),Z3830⟩,⟨⟨(R u20 Z1005 20),(R (R Z4965 u12 12) u76 76),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u104 (R u103 Z2010 103) 104),(R Z6352 u83 83),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,(R u104 Z2878 104),(R (R Z4064 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4386,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1354 u94 94),Z5072,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R (R (R Z2291 u76 76) u112 112) u124 124),(R Z6805 u64 64),(R (R (R Z2291 u76 76) u112 112) u124 124),(R (R (R Z2291 u76 76) u112 112) u124 124)⟩,Z3260⟩,⟨⟨(R u80 Z381 80),(R Z4709 u124 124),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u29 Z1555 29),(R Z5570 u126 126),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2515 113),Z7716,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3639⟩,⟨⟨(R Z722 u94 94),(R Z4886 u124 124),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1818,Z6014,Z1818,Z1818⟩,Z2754,Z3875⟩,⟨⟨(R u24 Z1107 24),(R (R Z4982 u12 12) u76 76),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R (R u104 Z2082 104) u112 112),(R Z6424 u83 83),(R (R u104 Z2082 104) u112 112),(R (R u104 Z2082 104) u112 112)⟩,Z2961,(R (R Z4084 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4118 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1197 u83 83) u88 88),(R (R Z5005 u12 12) u76 76),(R (R Z1197 u83 83) u88 88),(R (R Z1197 u83 83) u88 88)⟩,⟨Z2180,(R Z6532 u64 64),Z2180,Z2180⟩,Z3021⟩,⟨⟨Z262,Z4472,Z262,Z262⟩,⟨(R Z1411 u83 83),Z5213,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨(R u109 Z2328 109),(R Z6868 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3333⟩,⟨⟨(R Z483 u12 12),(R (R (R Z4749 u12 12) u76 76) u126 126),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u24 Z1617 24),(R Z5736 u126 126),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2555 113),(R Z7826 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3735⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4919 u12 12) u76 76) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u104 Z1861 104),(R Z6100 u64 64),(R u104 Z1861 104),(R u104 Z1861 104)⟩,(R u103 Z2816 103),Z3996⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4212,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 (R u20 Z1214 20) 24),(R (R (R Z5024 u12 12) u76 76) u112 112),(R u24 (R u20 Z1214 20) 24),(R u24 (R u20 Z1214 20) 24)⟩,⟨Z2217,Z6630,Z2217,Z2217⟩,Z3061⟩,⟨⟨Z294,Z4564,Z294,Z294⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R Z5311 u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2383 45),(R Z7397 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3452⟩,⟨⟨Z531,Z4813,Z531,Z531⟩,⟨Z1731,(R Z5848 u126 126),Z1731,Z1731⟩,(R u113 Z2612 113),Z3780⟩,⟨⟨(R u20 Z993 20),(R (R Z4952 u12 12) u76 76),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z1946 u40 40),Z6212,(R Z1946 u40 40),(R Z1946 u40 40)⟩,Z2841,(R Z4044 u126 126)⟩⟩,⟨⟨⟨Z88,Z4332,Z88,Z88⟩,⟨Z1304,(R (R (R (R Z5048 u12 12) u76 76) u112 112) u124 124),Z1304,Z1304⟩,⟨Z2241,(R Z6710 u64 64),Z2241,Z2241⟩,(R Z3179 u64 64)⟩,⟨⟨(R u103 Z341 103),Z4652,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u29 Z1501 29),(R Z5508 u126 126),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z7582 u83 83),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z3589⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4848,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1763,Z5986,Z1763,Z1763⟩,(R u113 Z2708 113),Z3852⟩,⟨⟨(R u20 Z1009 20),(R (R Z4969 u12 12) u76 76),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u103 Z2021 103),Z6380,(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u49 Z2895 49),(R (R Z4068 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4399,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1359 u94 94),Z5093,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u45 Z2302 45),(R Z6812 u83 83),(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R (R (R Z3311 u112 112) u124 124) u126 126)⟩,⟨⟨(R u80 Z390 80),(R Z4730 u126 126),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u29 Z1565 29),(R (R Z5584 u124 124) u126 126),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2521 113),Z7727,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3647⟩,⟨⟨(R Z748 u16 16),(R (R Z4901 u124 124) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1826,Z6022,Z1826,Z1826⟩,Z2773,Z3879⟩,⟨⟨Z1127,(R (R Z4987 u12 12) u76 76),Z1127,Z1127⟩,⟨(R u109 Z2115 109),(R Z6432 u83 83),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2967,(R (R Z4095 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4132,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 (R u20 Z1202 20) 24),(R (R (R Z5009 u12 12) u76 76) u124 124),(R u24 (R u20 Z1202 20) 24),(R u24 (R u20 Z1202 20) 24)⟩,⟨Z2185,Z6548,Z2185,Z2185⟩,Z3042⟩,⟨⟨Z270,(R Z4508 u126 126),Z270,Z270⟩,⟨Z1417,Z5223,Z1417,Z1417⟩,⟨(R u45 Z2332 45),(R Z6883 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3341⟩,⟨⟨Z502,Z4771,Z502,Z502⟩,⟨(R u80 Z1651 80),(R Z5771 u124 124),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2575,Z7835,Z2575,Z2575⟩,Z3759⟩,⟨⟨Z927,(R (R Z4924 u12 12) u76 76),Z927,Z927⟩,⟨Z1871,Z6148,Z1871,Z1871⟩,(R u103 Z2821 103),Z4015⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4227,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 (R u20 Z1218 20) 24),(R (R Z5028 u12 12) u76 76),(R u24 (R u20 Z1218 20) 24),(R u24 (R u20 Z1218 20) 24)⟩,⟨Z2222,Z6648,Z2222,Z2222⟩,Z3068⟩,⟨⟨Z299,(R Z4584 u126 126),Z299,Z299⟩,⟨(R u29 Z1476 29),Z5422,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2395 45),(R Z7495 u83 83),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3460⟩,⟨⟨Z551,Z4817,Z551,Z551⟩,⟨Z1736,Z5954,Z1736,Z1736⟩,(R u20 Z2646 20),Z3813⟩,⟨⟨(R u20 Z997 20),(R (R Z4956 u12 12) u76 76),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u104 Z1963 104),(R Z6242 u83 83),(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R (R Z2861 u40 40) u64 64),(R (R Z4051 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4344,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1323,(R (R (R Z5052 u12 12) u76 76) u126 126),Z1323,Z1323⟩,⟨Z2247,Z6741,Z2247,Z2247⟩,Z3183⟩,⟨⟨(R u103 Z345 103),(R Z4675 u112 112),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u29 Z1505 29),Z5526,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2505 49),(R (R Z7622 u64 64) u83 83),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3614⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4857 u126 126),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1789,Z5994,Z1789,Z1789⟩,Z2734,Z3860⟩,⟨⟨Z1065,(R (R (R Z4974 u12 12) u76 76) u112 112),Z1065,Z1065⟩,⟨(R u104 (R u103 Z2060 103) 104),(R Z6400 u64 64),(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,(R u113 Z2934 113),(R (R Z4073 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4416 u126 126),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1370,Z5111,Z1370,Z1370⟩,⟨(R u109 Z2314 109),Z6832,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R (R (R Z3316 u112 112) u124 124) u126 126)⟩,⟨⟨Z406,(R (R Z4736 u12 12) u76 76),Z406,Z406⟩,⟨(R u29 Z1569 29),Z5601,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2525 49),Z7735,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3665⟩,⟨⟨(R u80 Z805 80),(R (R Z4906 u12 12) u76 76),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1833,Z6034,Z1833,Z1833⟩,(R Z2782 u126 126),Z3883⟩,⟨⟨(R (R Z1145 u88 88) u94 94),(R (R Z4991 u12 12) u76 76),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2133,(R Z6440 u83 83),Z2133,Z2133⟩,(R (R Z2993 u124 124) u126 126),(R (R (R Z4104 u12 12) u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4176,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 (R u20 Z1206 20) 24),(R (R Z5014 u12 12) u76 76),(R u24 (R u20 Z1206 20) 24),(R u24 (R u20 Z1206 20) 24)⟩,⟨Z2189,Z6560,Z2189,Z2189⟩,(R Z3047 u124 124)⟩,⟨⟨Z282,Z4528,Z282,Z282⟩,⟨(R u20 Z1424 20),(R Z5244 u124 124),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u45 Z2337 45),(R Z7008 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3382⟩,⟨⟨(R Z506 u76 76),(R Z4781 u124 124),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5783 u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2586 49),Z3763⟩,⟨⟨(R Z931 u84 84),(R (R Z4928 u12 12) u76 76),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6165 u64 64),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z2828,Z4027⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4240,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1254,(R (R (R Z5040 u12 12) u76 76) u126 126),Z1254,Z1254⟩,⟨Z2229,Z6664,Z2229,Z2229⟩,(R Z3077 u64 64)⟩,⟨⟨Z317,Z4605,Z317,Z317⟩,⟨(R u93 Z1491 93),(R Z5441 u126 126),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2421 109),Z7515,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3501⟩,⟨⟨Z557,Z4827,Z557,Z557⟩,⟨Z1754,Z5962,Z1754,Z1754⟩,(R (R Z2676 u84 84) u124 124),Z3821⟩,⟨⟨(R u24 (R u20 Z1001 20) 24),(R (R (R Z4961 u12 12) u76 76) u112 112),(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,⟨(R u104 (R u103 Z2006 103) 104),Z6270,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,Z2871,(R (R Z4056 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4360 u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1347,(R (R (R Z5056 u12 12) u76 76) u126 126),Z1347,Z1347⟩,⟨Z2259,Z6796,Z2259,Z2259⟩,(R Z3235 u64 64)⟩,⟨⟨Z354,(R Z4688 u126 126),Z354,Z354⟩,⟨(R u29 Z1509 29),(R Z5540 u126 126),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2509 113),Z7691,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3620⟩,⟨⟨(R Z695 u16 16),(R Z4865 u124 124),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u103 Z1808 103),Z6006,(R u103 Z1808 103),(R u103 Z1808 103)⟩,Z2748,Z3866⟩,⟨⟨(R u93 Z1082 93),(R (R Z4978 u12 12) u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u104 Z2068 104),(R Z6412 u83 83),(R u104 Z2068 104),(R u104 Z2068 104)⟩,Z2950,(R (R Z4079 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4427,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1383,Z5159,Z1383,Z1383⟩,⟨(R u109 Z2318 109),Z6839,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3320⟩,⟨⟨(R u65 Z434 65),(R (R Z4740 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1583 93),Z5610,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2532 49),(R Z7758 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3708⟩,⟨⟨(R (R u80 (R Z825 u76 76) 80) u112 112),(R (R Z4910 u12 12) u76 76),(R (R u80 (R Z825 u76 76) 80) u112 112),(R (R u80 (R Z825 u76 76) 80) u112 112)⟩,⟨(R u104 Z1845 104),Z6062,(R u104 Z1845 104),(R u104 Z1845 104)⟩,Z2789,(R (R Z3973 u12 12) u76 76)⟩,⟨⟨(R u24 Z1151 24),(R (R Z4996 u12 12) u76 76),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2152,Z6496,Z2152,Z2152⟩,(R (R Z2998 u124 124) u126 126),(R (R (R Z4109 u12 12) u76 76) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4115 u12 12) u76 76) u126 126),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1167,(R (R Z5001 u12 12) u76 76),Z1167,Z1167⟩,⟨Z2171,Z6512,Z2171,Z2171⟩,Z3011⟩,⟨⟨Z244,(R Z4452 u112 112),Z244,Z244⟩,⟨(R Z1408 u83 83),Z5210,(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨(R u109 Z2324 109),Z6850,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3326⟩,⟨⟨Z465,(R (R (R Z4746 u12 12) u76 76) u112 112),Z465,Z465⟩,⟨(R u93 Z1594 93),(R Z5677 u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2552 113),Z7820,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3722⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4916 u12 12) u76 76) u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u104 Z1855 104),Z6082,(R u104 Z1855 104),(R u104 Z1855 104)⟩,Z2805,Z3983⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4204,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z1211 24),(R (R Z5020 u12 12) u76 76),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z2209,Z6584,Z2209,Z2209⟩,Z3055⟩,⟨⟨Z290,(R Z4548 u126 126),Z290,Z290⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z5301 u126 126),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2364 109),(R Z7277 u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3428⟩,⟨⟨Z525,Z4804,Z525,Z525⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5805 u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2602 113),Z3771⟩,⟨⟨(R u24 (R u20 Z990 20) 24),(R (R (R Z4934 u12 12) u76 76) u124 124),(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,⟨Z1930,Z6196,Z1930,Z1930⟩,(R u103 Z2833 103),(R Z4039 u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4252,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1287 93),(R (R (R Z5045 u12 12) u76 76) u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2238,(R Z6688 u64 64),Z2238,Z2238⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u103 Z335 103),Z4618,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u93 Z1496 93),Z5477,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z7566 u64 64),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3559⟩,⟨⟨(R Z562 u76 76),Z4838,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1760,Z5976,Z1760,Z1760⟩,(R u49 Z2682 49),Z3843⟩,⟨⟨(R u24 (R u20 Z1006 20) 24),(R (R Z4966 u12 12) u76 76),(R u24 (R u20 Z1006 20) 24),(R u24 (R u20 Z1006 20) 24)⟩,⟨(R u104 (R u103 Z2011 103) 104),Z6362,(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,(R u104 Z2880 104),(R (R Z4065 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4388,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1355 u94 94),Z5088,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R (R (R Z2293 u76 76) u112 112) u124 124),(R Z6807 u83 83),(R (R (R Z2293 u76 76) u112 112) u124 124),(R (R (R Z2293 u76 76) u112 112) u124 124)⟩,Z3261⟩,⟨⟨(R u104 Z383 104),(R Z4712 u124 124),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u29 Z1556 29),Z5571,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2516 113),(R Z7717 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3642⟩,⟨⟨Z724,(R Z4887 u126 126),Z724,Z724⟩,⟨Z1820,Z6016,Z1820,Z1820⟩,Z2757,Z3876⟩,⟨⟨(R u24 Z1108 24),(R (R Z4984 u12 12) u76 76),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u45 Z2084 45),(R Z6426 u83 83),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2962,(R (R Z4085 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4119 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1198 u88 88),(R (R Z5006 u12 12) u76 76),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2182,Z6536,Z2182,Z2182⟩,Z3023⟩,⟨⟨Z263,Z4480,Z263,Z263⟩,⟨(R Z1412 u83 83),Z5218,(R Z1412 u83 83),(R Z1412 u83 83)⟩,⟨Z2329,(R Z6873 u64 64),Z2329,Z2329⟩,Z3335⟩,⟨⟨Z491,(R (R Z4750 u12 12) u76 76),Z491,Z491⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5750 u124 124) u126 126),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2556 113),Z7830,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3737⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4920 u12 12) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u104 Z1862 104),(R Z6118 u83 83),(R u104 Z1862 104),(R u104 Z1862 104)⟩,Z2817,Z3999⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4216,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z1215 24),(R (R Z5025 u12 12) u76 76),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2218,Z6632,Z2218,Z2218⟩,Z3062⟩,⟨⟨Z295,Z4568,Z295,Z295⟩,⟨(R u29 Z1468 29),(R Z5312 u126 126),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2385 45),(R Z7490 u83 83),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3455⟩,⟨⟨(R Z533 u12 12),Z4814,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1733,(R Z5858 u126 126),Z1733,Z1733⟩,(R u113 Z2613 113),Z3793⟩,⟨⟨(R u24 (R u20 Z994 20) 24),(R (R Z4953 u12 12) u76 76),(R u24 (R u20 Z994 20) 24),(R u24 (R u20 Z994 20) 24)⟩,⟨(R Z1948 u40 40),Z6216,(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R u24 Z2844 24),Z4047⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4333,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1307,(R (R (R (R Z5049 u12 12) u76 76) u112 112) u126 126),Z1307,Z1307⟩,⟨Z2242,(R Z6712 u64 64),Z2242,Z2242⟩,(R Z3180 u64 64)⟩,⟨⟨(R u103 Z342 103),Z4660,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u29 Z1502 29),Z5510,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R Z7585 u83 83),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,Z3591⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4850,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1765,Z5988,Z1765,Z1765⟩,(R u113 Z2713 113),Z3854⟩,⟨⟨Z1042,(R (R Z4970 u12 12) u76 76),Z1042,Z1042⟩,⟨(R u103 Z2029 103),Z6382,(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u49 Z2902 49),(R (R Z4069 u12 12) u76 76)⟩⟩,⟨⟨⟨Z180,(R Z4402 u112 112),Z180,Z180⟩,⟨Z1360,(R Z5099 u124 124),Z1360,Z1360⟩,⟨(R u45 Z2303 45),(R Z6815 u83 83),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R (R (R Z3313 u112 112) u124 124) u126 126)⟩,⟨⟨(R u104 Z392 104),(R Z4732 u126 126),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u29 Z1566 29),(R Z5585 u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2522,Z7730,Z2522,Z2522⟩,Z3649⟩,⟨⟨(R u80 Z755 80),(R Z4902 u124 124),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1827,Z6024,Z1827,Z1827⟩,Z2776,Z3880⟩,⟨⟨Z1140,(R (R (R Z4988 u12 12) u76 76) u124 124),Z1140,Z1140⟩,⟨(R u109 Z2116 109),(R Z6434 u83 83),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2970,(R (R Z4096 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4144,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z1203 24),(R (R (R Z5010 u12 12) u76 76) u126 126),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2186,Z6552,Z2186,Z2186⟩,Z3043⟩,⟨⟨Z271,Z4510,Z271,Z271⟩,⟨(R u20 Z1418 20),Z5225,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u45 Z2333 45),Z6894,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3351⟩,⟨⟨Z503,Z4772,Z503,Z503⟩,⟨(R (R Z1654 u88 88) u94 94),(R Z5772 u126 126),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,(R u49 Z2576 49),Z3760⟩,⟨⟨Z928,(R (R Z4925 u12 12) u76 76),Z928,Z928⟩,⟨(R u45 Z1879 45),Z6152,(R u45 Z1879 45),(R u45 Z1879 45)⟩,Z2822,Z4016⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4228,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 (R u20 Z1219 20) 24),(R (R Z5036 u12 12) u76 76),(R u24 (R u20 Z1219 20) 24),(R u24 (R u20 Z1219 20) 24)⟩,⟨Z2223,(R Z6652 u64 64),Z2223,Z2223⟩,Z3072⟩,⟨⟨Z300,Z4588,Z300,Z300⟩,⟨(R u29 Z1483 29),(R Z5428 u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2398 45),(R Z7498 u83 83),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3462⟩,⟨⟨Z554,(R Z4823 u124 124),Z554,Z554⟩,⟨Z1737,Z5956,Z1737,Z1737⟩,(R u20 Z2647 20),Z3816⟩,⟨⟨(R u20 Z998 20),(R (R Z4957 u12 12) u76 76),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u104 Z1966 104),(R Z6244 u83 83),(R u104 Z1966 104),(R u104 Z1966 104)⟩,Z2867,(R (R Z4052 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4347,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1327,(R (R Z5053 u12 12) u76 76),Z1327,Z1327⟩,⟨Z2248,(R Z6747 u64 64),Z2248,Z2248⟩,Z3211⟩,⟨⟨(R u103 Z346 103),Z4679,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u29 Z1506 29),Z5531,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2506 113),(R Z7625 u83 83),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3615⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4858,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1791 u39 39),Z5996,(R Z1791 u39 39),(R Z1791 u39 39)⟩,Z2737,Z3861⟩,⟨⟨(R u93 Z1070 93),(R (R Z4975 u12 12) u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u104 (R u103 Z2062 103) 104),(R Z6406 u83 83),(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,(R u113 Z2939 113),(R (R Z4075 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4418,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1376,(R Z5113 u126 126),Z1376,Z1376⟩,⟨(R u109 Z2315 109),Z6833,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3317⟩,⟨⟨(R u1 Z408 1),(R (R Z4737 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1580 93),(R Z5605 u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2527 49),(R Z7740 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3672⟩,⟨⟨(R u80 Z806 80),(R (R Z4907 u12 12) u76 76),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1834,Z6046,Z1834,Z1834⟩,Z2783,Z3885⟩,⟨⟨(R Z1146 u94 94),(R (R Z4992 u12 12) u76 76),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2136,(R Z6444 u83 83),Z2136,Z2136⟩,(R (R Z2994 u124 124) u126 126),(R (R Z4105 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4184 u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 (R u20 Z1207 20) 24),(R (R Z5015 u12 12) u76 76),(R u24 (R u20 Z1207 20) 24),(R u24 (R u20 Z1207 20) 24)⟩,⟨Z2197,(R Z6568 u64 64),Z2197,Z2197⟩,(R Z3048 u124 124)⟩,⟨⟨Z285,Z4531,Z285,Z285⟩,⟨Z1426,(R Z5255 u124 124),Z1426,Z1426⟩,⟨(R u45 Z2338 45),(R Z7021 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3384⟩,⟨⟨(R Z507 u76 76),(R Z4782 u126 126),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5785,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2587 49),Z3764⟩,⟨⟨(R Z932 u84 84),(R (R Z4930 u12 12) u76 76),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u109 Z1906 109),(R Z6168 u64 64),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u103 Z2829 103),Z4028⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4243 u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u29 Z1255 29),(R (R Z5041 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2230,Z6668,Z2230,Z2230⟩,(R Z3078 u64 64)⟩,⟨⟨(R Z322 u39 39),Z4608,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u93 Z1492 93),(R Z5452 u126 126),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z7516,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3506⟩,⟨⟨Z558,Z4831,Z558,Z558⟩,⟨Z1755,Z5964,Z1755,Z1755⟩,(R Z2677 u84 84),Z3823⟩,⟨⟨(R u24 (R u20 Z1002 20) 24),(R (R Z4962 u12 12) u76 76),(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,⟨(R u104 (R u103 Z2007 103) 104),Z6272,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,(R u104 Z2872 104),(R (R Z4061 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4364 u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1348,Z5059,Z1348,Z1348⟩,⟨(R Z2266 u12 12),Z6799,(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3242⟩,⟨⟨(R u24 Z356 24),Z4691,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u29 Z1510 29),Z5541,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2510 113),Z7699,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3632⟩,⟨⟨(R u80 Z708 80),Z4869,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u103 Z1809 103),Z6008,(R u103 Z1809 103),(R u103 Z1809 103)⟩,Z2749,Z3868⟩,⟨⟨(R u93 Z1083 93),(R (R Z4979 u12 12) u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u104 Z2069 104),(R Z6414 u83 83),(R u104 Z2069 104),(R u104 Z2069 104)⟩,Z2952,(R (R Z4080 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4428,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1389,(R Z5163 u126 126),Z1389,Z1389⟩,⟨(R u109 Z2320 109),Z6841,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3321⟩,⟨⟨(R u65 Z440 65),(R (R Z4741 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1590 93),Z5618,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2548,(R Z7762 u64 64),Z2548,Z2548⟩,Z3710⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u112 112),(R (R Z4911 u12 12) u76 76),(R (R u80 (R Z826 u76 76) 80) u112 112),(R (R u80 (R Z826 u76 76) 80) u112 112)⟩,⟨(R u104 Z1849 104),Z6074,(R u104 Z1849 104),(R u104 Z1849 104)⟩,Z2791,(R (R Z3974 u12 12) u76 76)⟩,⟨⟨(R u24 Z1152 24),(R (R (R Z4997 u12 12) u76 76) u112 112),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2156,Z6500,Z2156,Z2156⟩,Z2999,(R (R (R Z4111 u12 12) u76 76) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4116 u12 12) u76 76) u126 126),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1195 u83 83) u88 88),(R (R Z5002 u12 12) u76 76),(R (R Z1195 u83 83) u88 88),(R (R Z1195 u83 83) u88 88)⟩,⟨Z2173,Z6524,Z2173,Z2173⟩,Z3016⟩,⟨⟨Z247,Z4466,Z247,Z247⟩,⟨Z1409,Z5211,Z1409,Z1409⟩,⟨(R u109 Z2325 109),(R Z6855 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3327⟩,⟨⟨Z476,(R (R Z4747 u12 12) u76 76),Z476,Z476⟩,⟨(R u93 Z1595 93),(R Z5723 u126 126),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2553 113),(R Z7822 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3729⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4917 u12 12) u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u104 Z1856 104),Z6086,(R u104 Z1856 104),(R u104 Z1856 104)⟩,(R Z2808 u39 39),Z3984⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4208,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 (R u20 Z1212 20) 24),(R (R Z5022 u12 12) u76 76),(R u24 (R u20 Z1212 20) 24),(R u24 (R u20 Z1212 20) 24)⟩,⟨Z2210,Z6588,Z2210,Z2210⟩,Z3056⟩,⟨⟨Z291,Z4552,Z291,Z291⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),Z5302,(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R (R Z2381 u112 112) u126 126),(R Z7286 u64 64),(R (R Z2381 u112 112) u126 126),(R (R Z2381 u112 112) u126 126)⟩,Z3430⟩,⟨⟨Z529,Z4809,Z529,Z529⟩,⟨Z1712,(R Z5840 u124 124),Z1712,Z1712⟩,(R u113 Z2603 113),Z3773⟩,⟨⟨(R u20 Z991 20),(R (R (R Z4935 u12 12) u76 76) u126 126),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1943,Z6208,Z1943,Z1943⟩,Z2835,(R Z4040 u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4314,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1292 93),(R (R Z5046 u12 12) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2239,(R Z6700 u64 64),Z2239,Z2239⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u103 Z336 103),Z4619,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u93 Z1497 93),Z5495,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7578 u83 83),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3572⟩,⟨⟨(R Z563 u76 76),(R Z4846 u124 124),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1761,(R Z5978 u83 83),Z1761,Z1761⟩,(R u49 Z2687 49),Z3847⟩,⟨⟨(R u24 (R u20 Z1007 20) 24),(R (R Z4967 u12 12) u76 76),(R u24 (R u20 Z1007 20) 24),(R u24 (R u20 Z1007 20) 24)⟩,⟨(R u104 (R u103 Z2013 103) 104),Z6364,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,(R u104 Z2883 104),(R (R Z4066 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z139 u83 83),Z4395,(R Z139 u83 83),(R Z139 u83 83)⟩,⟨(R Z1356 u94 94),Z5089,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R (R (R Z2294 u76 76) u112 112) u124 124),(R Z6808 u83 83),(R (R (R Z2294 u76 76) u112 112) u124 124),(R (R (R Z2294 u76 76) u112 112) u124 124)⟩,Z3263⟩,⟨⟨(R u104 Z386 104),(R Z4716 u126 126),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u29 Z1557 29),(R Z5575 u126 126),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2517 113),(R Z7722 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3644⟩,⟨⟨(R Z746 u16 16),(R Z4898 u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1821,Z6018,Z1821,Z1821⟩,Z2764,Z3877⟩,⟨⟨(R u24 Z1111 24),(R (R Z4985 u12 12) u76 76),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u45 Z2090 45),(R Z6428 u83 83),(R u45 Z2090 45),(R u45 Z2090 45)⟩,Z2964,(R (R Z4087 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4120 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1199 u83 83) u88 88),(R (R (R Z5007 u12 12) u76 76) u112 112),(R (R Z1199 u83 83) u88 88),(R (R Z1199 u83 83) u88 88)⟩,⟨Z2183,Z6544,Z2183,Z2183⟩,Z3037⟩,⟨⟨Z265,Z4498,Z265,Z265⟩,⟨Z1413,(R Z5219 u124 124),Z1413,Z1413⟩,⟨(R u45 Z2330 45),Z6876,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3337⟩,⟨⟨Z492,Z4767,Z492,Z492⟩,⟨(R u80 Z1638 80),(R Z5751 u124 124),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2557 113),(R Z7831 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3756⟩,⟨⟨Z903,(R (R Z4922 u12 12) u76 76),Z903,Z903⟩,⟨(R u104 Z1863 104),(R Z6120 u83 83),(R u104 Z1863 104),(R u104 Z1863 104)⟩,(R u103 Z2819 103),Z4004⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4219,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1216 24),(R (R (R Z5026 u12 12) u76 76) u124 124),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2219,Z6636,Z2219,Z2219⟩,Z3066⟩,⟨⟨Z296,Z4576,Z296,Z296⟩,⟨(R u29 Z1471 29),Z5418,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2386 45),(R Z7491 u83 83),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3456⟩,⟨⟨(R Z536 u12 12),Z4815,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1734,(R (R Z5869 u124 124) u126 126),Z1734,Z1734⟩,(R u113 Z2615 113),Z3794⟩,⟨⟨(R u24 (R u20 Z995 20) 24),(R (R Z4954 u12 12) u76 76),(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,⟨Z1957,Z6224,Z1957,Z1957⟩,(R u24 Z2847 24),Z4048⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4334,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1311,(R (R (R Z5050 u12 12) u76 76) u112 112),Z1311,Z1311⟩,⟨Z2243,Z6724,Z2243,Z2243⟩,(R Z3181 u64 64)⟩,⟨⟨Z343,(R Z4668 u126 126),Z343,Z343⟩,⟨(R u29 Z1503 29),Z5521,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2497 49),(R (R Z7587 u64 64) u83 83),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3596⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4855,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1773,Z5990,Z1773,Z1773⟩,(R u113 Z2720 113),Z3856⟩,⟨⟨(R u29 Z1044 29),(R (R Z4972 u12 12) u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u104 (R u103 Z2057 103) 104),Z6384,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,(R u113 Z2921 113),(R (R Z4071 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4412 u124 124),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1363,(R Z5100 u126 126),Z1363,Z1363⟩,⟨(R u45 Z2312 45),(R (R Z6817 u64 64) u83 83),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R (R Z3314 u112 112) u126 126)⟩,⟨⟨(R u104 (R u80 Z394 80) 104),(R (R Z4733 u12 12) u76 76),(R u104 (R u80 Z394 80) 104),(R u104 (R u80 Z394 80) 104)⟩,⟨(R u29 Z1567 29),(R Z5586 u126 126),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2523 49),(R Z7731 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3656⟩,⟨⟨(R u80 Z757 80),(R Z4903 u126 126),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1828,(R Z6028 u64 64),Z1828,Z1828⟩,Z2779,Z3881⟩,⟨⟨(R (R Z1142 u88 88) u94 94),(R (R (R Z4989 u12 12) u76 76) u126 126),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R u109 Z2121 109),(R Z6436 u83 83),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2982,(R (R Z4099 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4152,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1204 24),(R (R Z5011 u12 12) u76 76),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2187,Z6554,Z2187,Z2187⟩,Z3044⟩,⟨⟨Z276,Z4516,Z276,Z276⟩,⟨Z1420,Z5229,Z1420,Z1420⟩,⟨(R u45 Z2335 45),(R Z6900 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3372⟩,⟨⟨Z504,Z4773,Z504,Z504⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5775,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2578 49),Z3761⟩,⟨⟨Z929,(R (R Z4926 u12 12) u76 76),Z929,Z929⟩,⟨(R u45 Z1880 45),Z6154,(R u45 Z1880 45),(R u45 Z1880 45)⟩,(R u103 Z2823 103),Z4023⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4231,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 (R u20 Z1220 20) 24),(R (R Z5038 u12 12) u76 76),(R u24 (R u20 Z1220 20) 24),(R u24 (R u20 Z1220 20) 24)⟩,⟨Z2224,Z6656,Z2224,Z2224⟩,(R Z3073 u64 64)⟩,⟨⟨Z308,Z4593,Z308,Z308⟩,⟨(R u93 Z1489 93),(R Z5429 u126 126),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z7500 u64 64) u83 83),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3465⟩,⟨⟨Z555,(R Z4824 u126 126),Z555,Z555⟩,⟨Z1749,Z5958,Z1749,Z1749⟩,Z2649,Z3818⟩,⟨⟨(R u20 Z999 20),(R (R Z4959 u12 12) u76 76),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1975,Z6256,Z1975,Z1975⟩,Z2868,(R (R Z4054 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4354,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1335,(R (R (R (R Z5054 u12 12) u76 76) u124 124) u126 126),Z1335,Z1335⟩,⟨Z2253,(R Z6793 u83 83),Z2253,Z2253⟩,(R Z3232 u64 64)⟩,⟨⟨Z347,Z4680,Z347,Z347⟩,⟨(R u29 Z1507 29),Z5532,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2507 113),(R (R Z7629 u64 64) u83 83),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3618⟩,⟨⟨Z671,Z4861,Z671,Z671⟩,⟨(R u103 Z1796 103),Z6002,(R u103 Z1796 103),(R u103 Z1796 103)⟩,Z2742,Z3863⟩,⟨⟨(R u93 Z1076 93),(R (R (R Z4976 u12 12) u76 76) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u104 (R u103 Z2063 103) 104),(R Z6408 u83 83),(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,Z2942,(R (R Z4077 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4420,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1380,Z5114,Z1380,Z1380⟩,⟨(R u109 Z2316 109),Z6836,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3318⟩,⟨⟨(R u1 Z414 1),(R (R Z4738 u12 12) u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1581 93),(R Z5606 u126 126),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2528 49),Z7748,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3675⟩,⟨⟨(R u80 Z811 80),(R (R Z4908 u12 12) u76 76),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨Z1838,(R Z6050 u83 83),Z1838,Z1838⟩,(R Z2785 u126 126),Z3886⟩,⟨⟨(R (R Z1147 u88 88) u94 94),(R (R Z4993 u12 12) u76 76),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2150,(R (R Z6446 u64 64) u83 83),Z2150,Z2150⟩,(R (R Z2995 u124 124) u126 126),(R (R Z4107 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4186,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 (R u20 Z1208 20) 24),(R (R Z5017 u12 12) u76 76),(R u24 (R u20 Z1208 20) 24),(R u24 (R u20 Z1208 20) 24)⟩,⟨Z2198,Z6576,Z2198,Z2198⟩,(R Z3049 u124 124)⟩,⟨⟨Z287,(R Z4536 u112 112),Z287,Z287⟩,⟨(R u20 Z1428 20),(R Z5283 u126 126),(R u20 Z1428 20),(R u20 Z1428 20)⟩,⟨(R u45 Z2339 45),(R (R Z7106 u64 64) u83 83),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3385⟩,⟨⟨(R Z509 u76 76),Z4783,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5786 u124 124) u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2588 49),Z3765⟩,⟨⟨(R Z933 u84 84),(R (R Z4931 u12 12) u76 76),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6182 u83 83),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u103 Z2830 103),(R Z4032 u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4244 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1278,(R (R (R Z5042 u12 12) u76 76) u112 112),Z1278,Z1278⟩,⟨Z2235,(R Z6672 u64 64),Z2235,Z2235⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R Z323 u39 39),(R Z4610 u124 124),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u93 Z1493 93),Z5464,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7519,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3519⟩,⟨⟨(R Z559 u76 76),(R Z4835 u124 124),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1756,Z5966,Z1756,Z1756⟩,(R (R Z2678 u84 84) u124 124),Z3824⟩,⟨⟨(R u20 Z1003 20),(R (R (R Z4963 u12 12) u76 76) u124 124),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u104 (R u103 Z2008 103) 104),Z6276,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,(R u104 Z2874 104),(R (R Z4062 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4368,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1349,Z5064,Z1349,Z1349⟩,⟨Z2270,Z6800,Z2270,Z2270⟩,Z3254⟩,⟨⟨(R u24 Z359 24),(R Z4694 u112 112),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1553,Z5547,Z1553,Z1553⟩,⟨(R u113 Z2512 113),Z7702,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3633⟩,⟨⟨(R u80 Z710 80),(R Z4874 u126 126),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u103 Z1810 103),Z6010,(R u103 Z1810 103),(R u103 Z1810 103)⟩,Z2750,Z3873⟩,⟨⟨Z1091,(R (R Z4980 u12 12) u76 76),Z1091,Z1091⟩,⟨(R u104 Z2072 104),(R Z6416 u83 83),(R u104 Z2072 104),(R u104 Z2072 104)⟩,Z2958,(R (R Z4081 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4432,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1396,Z5164,Z1396,Z1396⟩,⟨(R u109 Z2321 109),Z6842,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3323⟩,⟨⟨(R u65 Z446 65),(R (R Z4742 u12 12) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1591 93),Z5656,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2549 113),Z7776,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3715⟩,⟨⟨(R (R u80 (R Z828 u76 76) 80) u112 112),(R (R Z4912 u12 12) u76 76),(R (R u80 (R Z828 u76 76) 80) u112 112),(R (R u80 (R Z828 u76 76) 80) u112 112)⟩,⟨(R u104 Z1850 104),Z6076,(R u104 Z1850 104),(R u104 Z1850 104)⟩,Z2792,(R (R Z3975 u12 12) u76 76)⟩,⟨⟨(R u24 Z1154 24),(R (R Z4998 u12 12) u76 76),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2157,Z6505,Z2157,Z2157⟩,Z3005,(R (R (R Z4112 u12 12) u76 76) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22261 ok22261)
