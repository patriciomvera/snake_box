import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s40453 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 69826975260759) (lf 1130537662727225452) (lf 57349)) (node (lf 1351843) (lf 95668450738192) (lf 972878686393663544) (lf 1351843)) (node (lf 12684992669) (lf 783720896249823248) (lf 12684992669) (lf 12684992669)) (node (lf 1663131) (lf 1008923970718318656) (lf 1663131) (lf 1663131))) (node (node (lf 13355835527) (lf 3293443) (lf 8560262102494514708488) (lf 13355835527)) (node (lf 11068532865973856059428) (lf 1080950779504255006) (lf 8707908156658962727000) (lf 11068532865973856059428)) (node (lf 14430036103) (lf 8265060165114212745244) (lf 14430036103) (lf 14430036103)) (node (lf 1876131) (lf 138554572243056) (lf 1876131) (lf 1876131))) (node (node (lf 9961448981879765196806) (lf 3277107) (lf 747675608838094862) (lf 9961448981879765196806)) (node (lf 7717969971) (lf 12080021539) (lf 7717969971) (lf 7717969971)) (node (lf 100344827939109294114947084) (lf 13690830888) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132506789404873) (lf 882786895388696596) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 963870386419851410) (lf 3514795) (lf 9076861016248450646038) (lf 963870386419851410)) (node (lf 135801968320663) (lf 1135019267223158860) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106488855) (lf 9298077843139431333934) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507192090799) (lf 127555161251944) (lf 132507192090799) (lf 132507192090799)))) (node (node (node (lf 1204359) (lf 1144050111280365782) (lf 792714907404632072) (lf 1204359)) (node (lf 8412526040113556504708) (lf 123158389325840) (lf 1062968271127281752) (lf 8412526040113556504708)) (node (lf 12819292319) (lf 5637668880) (lf 12819292319) (lf 12819292319)) (node (lf 16980353229) (lf 9371864833728054919240) (lf 16980353229) (lf 16980353229))) (node (node (lf 109960357789828) (lf 3162383) (lf 7231862344203410636812) (lf 109960357789828)) (node (lf 103915460010125) (lf 112163272884264) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535120437257) (lf 95668115193886) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047258149) (lf 138000521560072) (lf 7047258149) (lf 7047258149))) (node (node (lf 1225023080250851336) (lf 3506497) (lf 7231862348601457147924) (lf 1225023080250851336)) (node (lf 93089501971846011145191444) (lf 109955995164736) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 13624729743) (lf 95669054717996) (lf 13624729743) (lf 13624729743)) (node (lf 1941613) (lf 1130531059885998102) (lf 1941613) (lf 1941613))) (node (node (lf 1261056277933637652) (lf 3244397) (lf 1071953479344177188) (lf 1261056277933637652)) (node (lf 3825639465) (lf 139648916504660) (lf 3825639465) (lf 3825639465)) (node (lf 135804116164759) (lf 100067638165556) (lf 135804116164759) (lf 135804116164759)) (node (lf 62129856946257) (lf 1130537659237564472) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 4630618117) (lf 14020088513050675216444) (lf 6789149491433807593480) (lf 4630618117)) (node (lf 1035923583015338118) (lf 810737553593761820) (lf 1062950674377605176) (lf 1035923583015338118)) (node (lf 1614019) (lf 131948912214032) (lf 1614019) (lf 1614019)) (node (lf 14967038111) (lf 1008918473160163404) (lf 14967038111) (lf 14967038111))) (node (node (lf 24740957888523) (lf 3440925) (lf 7305739392490930634764) (lf 24740957888523)) (node (lf 11142328850567594852390) (lf 963864884028997667) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 119310502109321) (lf 131951999451166) (lf 119310502109321) (lf 119310502109321)) (node (lf 15369543845) (lf 1130538755527983112) (lf 15369543845) (lf 15369543845))) (node (node (lf 3557007381) (lf 3408201) (lf 7969885233938512265236) (lf 3557007381)) (node (lf 6936804533563976614036) (lf 1597504) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53331750395921) (lf 8265060173910305767468) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507057873101) (lf 1130531060825522212) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10537312397) (lf 3309941) (lf 9076680879959936892964) (lf 10537312397)) (node (lf 417835) (lf 15033983072) (lf 417835) (lf 417835)) (node (lf 5973385289) (lf 139650057355316) (lf 5973385289) (lf 5973385289)) (node (lf 1085498367919587504) (lf 1130538759554515012) (lf 1085498367919587504) (lf 1085498367919587504)))) (node (node (node (lf 1006706695) (lf 17114718399) (lf 8707691939896383438856) (lf 1006706695)) (node (lf 1400875) (lf 1144021518205829148) (lf 1062957271447371844) (lf 1400875)) (node (lf 1026932878649893058) (lf 7895981168451274506268) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1843417) (lf 1144031961552699476) (lf 1843417) (lf 1843417))) (node (node (lf 112711552966797) (lf 3162407) (lf 6051198666989325418510) (lf 112711552966797)) (node (lf 131403384938639) (lf 95668451049518) (lf 131403384938639) (lf 131403384938639)) (node (lf 1679437) (lf 1135007169977434152) (lf 1679437) (lf 1679437)) (node (lf 15638257831) (lf 1130537656284774412) (lf 15638257831) (lf 15638257831))) (node (node (lf 3691241495) (lf 3408215) (lf 6789149499130388987926) (lf 3691241495)) (node (lf 93696104703966975552176150) (lf 13422362691) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16309182611) (lf 9372080991117006307372) (lf 16309182611) (lf 16309182611)) (node (lf 9298240007368016167084) (lf 1130537658029604902) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 12819095695) (lf 3539325) (lf 828759099599945766) (lf 12819095695)) (node (lf 2056347) (lf 1144052852273938499) (lf 2056347) (lf 2056347)) (node (lf 778267) (lf 9371954895824997842998) (lf 778267) (lf 778267)) (node (lf 68727329300533) (lf 138004279394384) (lf 68727329300533) (lf 68727329300533))))) (node (node (node (node (lf 90119) (lf 69826975162423) (lf 1130538762238869612) (lf 90119)) (node (lf 1351717) (lf 4496818192) (lf 1098979475960266808) (lf 1351717)) (node (lf 1564735) (lf 1144008871808172048) (lf 1564735) (lf 1564735)) (node (lf 6510321741) (lf 1144037459110920256) (lf 6510321741) (lf 6510321741))) (node (node (lf 7305658333200028598407) (lf 3449251) (lf 6051171644292049518604) (lf 7305658333200028598407)) (node (lf 97318390292645) (lf 13087522846) (lf 9076897092324469669996) (lf 97318390292645)) (node (lf 44535120453701) (lf 8855401011470265925660) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892515) (lf 137997836312584) (lf 1892515) (lf 1892515))) (node (node (lf 96217938911367) (lf 3408183) (lf 972874286065451022) (lf 96217938911367)) (node (lf 16308936883) (lf 1135006070465912884) (lf 16308936883) (lf 16308936883)) (node (lf 112713566560397) (lf 688168) (lf 112713566560397) (lf 112713566560397)) (node (lf 128108541542600) (lf 1130531059751780372) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1543675913) (lf 3228003) (lf 7305658340891777351716) (lf 1543675913)) (node (lf 9076626847213796245654) (lf 123156241842260) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038939215151174) (lf 1135002771931168814) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140203907735727) (lf 138004682637422) (lf 140203907735727) (lf 140203907735727)))) (node (node (node (lf 1335435) (lf 1144050110474928310) (lf 6051207670890045292552) (lf 1335435)) (node (lf 56628540203047) (lf 548880) (lf 7305793459875714990136) (lf 56628540203047)) (node (lf 17114325151) (lf 138546787123216) (lf 17114325151) (lf 17114325151)) (node (lf 1826911) (lf 8265105225299742343240) (lf 1826911) (lf 1826911))) (node (node (lf 1138699) (lf 3408145) (lf 8560027917512914272268) (lf 1138699)) (node (lf 6936768500368374268044) (lf 1335336) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57730333810761) (lf 1008893184392560670) (lf 57730333810761) (lf 57730333810761)) (node (lf 7852564549) (lf 891787497707888648) (lf 7852564549) (lf 7852564549))) (node (node (lf 3422724115) (lf 3195205) (lf 8560027921910960783380) (lf 3422724115)) (node (lf 134702591025331) (lf 112163272884288) (lf 134702591025331) (lf 134702591025331)) (node (lf 16040648847) (lf 7896026213243641315372) (lf 16040648847) (lf 16040648847)) (node (lf 68726792478765) (lf 1130494776941264932) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 253979) (lf 3285391) (lf 7305739405685070168100) (lf 253979)) (node (lf 12416630964) (lf 1080981565829988387) (lf 12416630964) (lf 12416630964)) (node (lf 8191327264458147414166) (lf 1144013269854847028) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1657386792662138960) (lf 1130512371275055172) (lf 1657386792662138960) (lf 1657386792662138960)))) (node (node (node (lf 9463472261) (lf 16980549853) (lf 828759097586679816) (lf 9463472261)) (node (lf 22542605918217) (lf 900827138327379996) (lf 8707836081472738623544) (lf 22542605918217)) (node (lf 1613893) (lf 14362001424) (lf 1613893) (lf 1613893)) (node (lf 1843297) (lf 8855401037858544992332) (lf 1843297) (lf 1843297))) (node (node (lf 42334217707533) (lf 3359007) (lf 8707691942095406694412) (lf 42334217707533)) (node (lf 131403519221931) (lf 11544059948) (lf 131403519221931) (lf 131403519221931)) (node (lf 972888033719779464) (lf 918828887084204072) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7986815079) (lf 96767426265100) (lf 7986815079) (lf 7986815079))) (node (node (lf 46732801187861) (lf 3375437) (lf 9076861015148939018260) (lf 46732801187861)) (node (lf 9002857884217955877012) (lf 138551552344128) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 62127843385361) (lf 11543412780) (lf 62127843385361) (lf 62127843385361)) (node (lf 130307900154029) (lf 1130538757407031332) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 14832345229) (lf 3277175) (lf 8781541981979301953572) (lf 14832345229)) (node (lf 1548459) (lf 16107462768) (lf 1548459) (lf 1548459)) (node (lf 123159866687688) (lf 1144014369366474806) (lf 123159866687688) (lf 123159866687688)) (node (lf 7986896947) (lf 972886381565771846) (lf 7986896947) (lf 7986896947)))) (node (node (node (lf 1543626759) (lf 17114734817) (lf 882780299124572168) (lf 1543626759)) (node (lf 7181033515) (lf 878297595452440606) (lf 972886377069412422) (lf 7181033515)) (node (lf 1026932878448541828) (lf 95667980976156) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 827459) (lf 16912449620) (lf 827459) (lf 827459))) (node (node (lf 918828892453707914) (lf 3309863) (lf 792723703900438542) (lf 918828892453707914)) (node (lf 8781442908838841073806) (lf 13087653934) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 59928551710789) (lf 524328) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577781959) (lf 96767426281486) (lf 16577781959) (lf 16577781959))) (node (node (lf 30238650327059) (lf 3211609) (lf 972874286602321942) (lf 30238650327059)) (node (lf 135802102669491) (lf 1144024269602144328) (lf 135802102669491) (lf 135802102669491)) (node (lf 48933972254741) (lf 918829986595995694) (lf 48933972254741) (lf 48933972254741)) (node (lf 9298240007367613317292) (lf 101166881923128) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 15100797085) (lf 3441023) (lf 1044931881714122790) (lf 15100797085)) (node (lf 4362575917) (lf 10469212176) (lf 4362575917) (lf 4362575917)) (node (lf 1810643) (lf 139650191573046) (lf 1810643) (lf 1810643)) (node (lf 13724936101522781667380) (lf 138005219033168) (lf 13724936101522781667380) (lf 13724936101522781667380))))) (node (node (node (node (lf 548883) (lf 113039213249465437307715638) (lf 6789032397843495747592) (lf 548883)) (node (lf 99517413499013) (lf 112163272884240) (lf 108863462965318) (lf 99517413499013)) (node (lf 8523358271) (lf 1135002771930857488) (lf 8523358271) (lf 8523358271)) (node (lf 8389369941) (lf 16912449600) (lf 8389369941) (lf 8389369941))) (node (node (lf 1140924421) (lf 3178761) (lf 6051198665889813790732) (lf 1140924421)) (node (lf 130303739125925) (lf 1144021518340046878) (lf 130303739125925) (lf 130303739125925)) (node (lf 48933703852103) (lf 131951865233436) (lf 48933703852103) (lf 48933703852103)) (node (lf 1990851) (lf 1130481580922486792) (lf 1990851) (lf 1990851))) (node (node (lf 783713206178758790) (lf 3473723) (lf 9076861011850404134926) (lf 783713206178758790)) (node (lf 8929043885775664726162) (lf 963870386754863158) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130305886822541) (lf 1080987063388209192) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449960491) (lf 96767426347030) (lf 7449960491) (lf 7449960491))) (node (node (lf 5972877321) (lf 3178857) (lf 8707610890496253411364) (lf 5972877321)) (node (lf 35737953558581) (lf 131954482479188) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311441748119) (lf 117659421818926) (lf 119311441748119) (lf 119311441748119)) (node (lf 16040943791) (lf 138005219508342) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 7158066364012550996100) (lf 1040507) (lf 7969669054559328321544) (lf 7158066364012550996100)) (node (lf 88859811120682653817520134) (lf 138551552344080) (lf 8707746009480191049784) (lf 88859811120682653817520134)) (node (lf 1441187619047702584) (lf 963880277192015888) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8523604055) (lf 123158724870216) (lf 8523604055) (lf 8523604055))) (node (node (lf 11476770955) (lf 3522833) (lf 9076536751577721241612) (lf 11476770955)) (node (lf 8707709974640019669132) (lf 878297596391964716) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 99135164195684672269221896) (lf 112160789856286) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443580645) (lf 972852292208517128) (lf 16443580645) (lf 16443580645))) (node (node (lf 14161191059) (lf 3342661) (lf 828759098391986196) (lf 14161191059)) (node (lf 103916265447589) (lf 117653516083264) (lf 103916265447589) (lf 103916265447589)) (node (lf 130855441318030) (lf 1008900880973955116) (lf 130855441318030) (lf 130855441318030)) (node (lf 68726792429645) (lf 882795697320525860) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1302683) (lf 3408241) (lf 8707691955289546227748) (lf 1302683)) (node (lf 499763) (lf 14362001475) (lf 499763) (lf 499763)) (node (lf 9076798001593970114710) (lf 112162266251316) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 132507192107185) (lf 972885277557686299) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 10000375941) (lf 2089087) (lf 1044931879700856840) (lf 10000375941)) (node (lf 57727112241161) (lf 1080971123422527516) (lf 9003074058645175894072) (lf 57727112241161)) (node (lf 55531042021381) (lf 16912449552) (lf 55531042021381) (lf 55531042021381)) (node (lf 1585320401457348696) (lf 9371954907919625748556) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 81000834017446539126980612) (lf 3490079) (lf 972854491232206860) (lf 81000834017446539126980612)) (node (lf 105015240155279) (lf 1135014320024813612) (lf 105015240155279) (lf 105015240155279)) (node (lf 1044953874296242312) (lf 900815587817930792) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7449927751) (lf 1130504670935449612) (lf 7449927751) (lf 7449927751))) (node (node (lf 810733704834072708) (lf 3539277) (lf 7231862349700968775702) (lf 810733704834072708)) (node (lf 65424767508519) (lf 918844280247222307) (lf 65424767508519) (lf 65424767508519)) (node (lf 12396716465226405969936) (lf 117659287601196) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 139104396091597) (lf 1130511269750145062) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1302559) (lf 3187075) (lf 1071946878650286116) (lf 1302559)) (node (lf 1564843) (lf 1144046259834699888) (lf 1564843) (lf 1564843)) (node (lf 123159866687688) (lf 7896125297933001785398) (lf 123159866687688) (lf 123159866687688)) (node (lf 16577880275) (lf 1130534361642156102) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 4764917767) (lf 17047716064) (lf 891787498379329544) (lf 4764917767)) (node (lf 15772000427) (lf 918823944785068062) (lf 8707836089169320017990) (lf 15772000427)) (node (lf 12027736542807803314182) (lf 100066027552796) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 942187) (lf 9298167937122211463254) (lf 942187) (lf 942187))) (node (node (lf 17043571204107) (lf 3195179) (lf 738668409583337486) (lf 17043571204107)) (node (lf 132503030849709) (lf 1144021519413788718) (lf 132503030849709) (lf 132503030849709)) (node (lf 44535388872717) (lf 1080973869248479272) (lf 44535388872717) (lf 44535388872717)) (node (lf 1908841) (lf 1130531059349127182) (lf 1908841) (lf 1908841))) (node (node (lf 118208171532435) (lf 3490139) (lf 828744800177422358) (lf 118208171532435)) (node (lf 101717107859607) (lf 963882476215304227) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762089264516544363790356) (lf 11677466670) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 69826572574767) (lf 108863463579718) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 15033680028) (lf 112161125400643) (lf 9002839861568947552294) (lf 15033680028)) (node (lf 4094074909) (lf 95660598951952) (lf 4094074909) (lf 4094074909)) (node (lf 1827027) (lf 112155823800384) (lf 1827027) (lf 1827027)) (node (lf 139104664461493) (lf 1130534362850115672) (lf 139104664461493) (lf 139104664461493))))) (node (node (node (node (lf 1204357) (lf 140204310323415) (lf 8707493781512778776584) (lf 1204357)) (node (lf 810742502000967812) (lf 117658683621392) (lf 127555160834128) (lf 810742502000967812)) (node (lf 4228243487) (lf 1080963973643681808) (lf 4228243487) (lf 4228243487)) (node (lf 8389369885) (lf 8265060189303468556360) (lf 8389369885) (lf 8389369885))) (node (node (lf 4899282953) (lf 3178765) (lf 7969669056758351577100) (lf 4899282953)) (node (lf 130304007577765) (lf 109962102112296) (lf 130304007577765) (lf 130304007577765)) (node (lf 48933166964745) (lf 10603528222) (lf 48933166964745) (lf 48933166964745)) (node (lf 1876069) (lf 1130493675550572552) (lf 1876069) (lf 1876069))) (node (node (lf 44531361882121) (lf 3375425) (lf 675621313334919188) (lf 44531361882121)) (node (lf 31339638464533) (lf 12214362166) (lf 31339638464533) (lf 31339638464533)) (node (lf 1062970472097464460) (lf 17046683688) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040943819) (lf 1130511268676403222) (lf 16040943819) (lf 16040943819))) (node (node (lf 5973155861) (lf 3309929) (lf 96768029753380) (lf 5973155861)) (node (lf 4362543159) (lf 1597524) (lf 4362543159) (lf 4362543159)) (node (lf 119311441649815) (lf 138550143057966) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114718383) (lf 1130522266074546232) (lf 17114718383) (lf 17114718383)))) (node (node (node (lf 2483101701) (lf 2056427) (lf 738665111048454152) (lf 2483101701)) (node (lf 127005338427527) (lf 89620666974236) (lf 9002902921859335503928) (lf 127005338427527)) (node (lf 565315) (lf 1080976068271767568) (lf 565315) (lf 565315)) (node (lf 1843423) (lf 9372026963314640552008) (lf 1843423) (lf 1843423))) (node (node (lf 7453250302387237781643) (lf 3326231) (lf 828759097855115276) (lf 7453250302387237781643)) (node (lf 61026049810471) (lf 918828892922937388) (lf 61026049810471) (lf 61026049810471)) (node (lf 128107668906183) (lf 8855401012569777553438) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906676933) (lf 1130531058946473992) (lf 15906676933) (lf 15906676933))) (node (node (lf 7748434236364146507923) (lf 3260743) (lf 828743700665794580) (lf 7748434236364146507923)) (node (lf 134702591025317) (lf 131948912074816) (lf 134702591025317) (lf 134702591025317)) (node (lf 53331750395977) (lf 1144008871808335916) (lf 53331750395977) (lf 53331750395977)) (node (lf 110016824881924623630630988) (lf 90170356006948) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 10478020865789331144716) (lf 3178869) (lf 7969876235535350530084) (lf 10478020865789331144716)) (node (lf 516147) (lf 1144031966183538774) (lf 516147) (lf 516147)) (node (lf 6510288983) (lf 9371909858729212428340) (lf 6510288983) (lf 6510288983)) (node (lf 16175177961) (lf 1130531062973005892) (lf 16175177961) (lf 16175177961)))) (node (node (node (lf 13221666949) (lf 14093884496544902398014) (lf 7305739390291907379208) (lf 13221666949)) (node (lf 57728185999369) (lf 1134992876326379548) (lf 7969885260326791331908) (lf 57728185999369)) (node (lf 97926681115941660810297348) (lf 900805692213231644) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1843423) (lf 9372081008709192351820) (lf 1843423) (lf 1843423))) (node (node (lf 112711552835723) (lf 3227941) (lf 8781623033578455236620) (lf 112711552835723)) (node (lf 131403384971431) (lf 107214061174830) (lf 131403384971431) (lf 131403384971431)) (node (lf 15772262603) (lf 1008905279020367912) (lf 15772262603) (lf 15772262603)) (node (lf 6912794663) (lf 85221547048972) (lf 6912794663) (lf 6912794663))) (node (node (lf 98966516703364) (lf 3375445) (lf 8560027923010472411158) (lf 98966516703364)) (node (lf 65424633159703) (lf 1080973869248479299) (lf 65424633159703) (lf 65424633159703)) (node (lf 5839167571) (lf 131952938975276) (lf 5839167571) (lf 5839167571)) (node (lf 139104127590573) (lf 1044926383417786406) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10551960982613777399822) (lf 3416479) (lf 8707836070477622345764) (lf 10551960982613777399822)) (node (lf 1466523) (lf 17046986878) (lf 1466523) (lf 1466523)) (node (lf 761883) (lf 12214501430) (lf 761883) (lf 761883)) (node (lf 2007157) (lf 118757658394704) (lf 2007157) (lf 2007157)))) (node (node (node (lf 11208302727) (lf 3162371) (lf 972852292208951304) (lf 11208302727)) (node (lf 1417261) (lf 107212987596830) (lf 1071975465952673872) (lf 1417261)) (node (lf 13490512007) (lf 109961632350236) (lf 13490512007) (lf 13490512007)) (node (lf 1892581) (lf 139652339056726) (lf 1892581) (lf 1892581))) (node (node (lf 25840603766799) (lf 3522861) (lf 8781388847497343172622) (lf 25840603766799)) (node (lf 16107577518) (lf 963869287243235380) (lf 16107577518) (lf 16107577518)) (node (lf 59928551661581) (lf 112155823800360) (lf 59928551661581) (lf 59928551661581)) (node (lf 108807456308923179341512744) (lf 1130494775867523092) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 118209782210711) (lf 3408225) (lf 9076626829067826954262) (lf 118209782210711)) (node (lf 135801968418983) (lf 1080976073842098252) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426915254355) (lf 918829987132964910) (lf 65426915254355) (lf 65426915254355)) (node (lf 110621361578709332567834670) (lf 118759067680795) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 303139) (lf 107212987154448) (lf 9076861025044543668262) (lf 303139)) (node (lf 8389107741) (lf 5637472272) (lf 8389107741) (lf 8389107741)) (node (lf 1728715) (lf 131948912214080) (lf 1728715) (lf 1728715)) (node (lf 134706416615604) (lf 1130534363923857512) (lf 134706416615604) (lf 134706416615604)))))) (node (node (node (node (node (lf 90117) (lf 69826975260727) (lf 1108015258624950299) (lf 90117)) (node (lf 1368227) (lf 107214061027344) (lf 1044936280431722552) (lf 1368227)) (node (lf 16980091053) (lf 1080958476085461008) (lf 16980091053) (lf 16980091053)) (node (lf 9224371956932425629850) (lf 14362001472) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 11208417415) (lf 3318163) (lf 8707836055084459556872) (lf 11208417415)) (node (lf 11068532857727317475340) (lf 1080971123556745246) (lf 9076861052532334362712) (lf 11068532857727317475340)) (node (lf 15503777927) (lf 112160655638556) (lf 15503777927) (lf 15503777927)) (node (lf 1925351) (lf 139654083887216) (lf 1925351) (lf 1925351))) (node (node (lf 96217938911371) (lf 3391797) (lf 7969741115451901263886) (lf 96217938911371)) (node (lf 92487031301390908245950482) (lf 12080930868) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 100344827939107644646129676) (lf 1135019264605519912) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132506789388489) (lf 1130511268542185492) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 963870385950048390) (lf 3539297) (lf 792724804888477732) (lf 963870385950048390)) (node (lf 7010591510958326464662) (lf 1144026466477916236) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426915254295) (lf 9371864819434403758126) (lf 65426915254295) (lf 65426915254295)) (node (lf 16175194343) (lf 138004279984232) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 1335431) (lf 1144050111280365750) (lf 6789068426640514777096) (lf 1335431)) (node (lf 1368103) (lf 131948912074768) (lf 1071975470382039128) (lf 1368103)) (node (lf 17114325175) (lf 117653516058640) (lf 17114325175) (lf 17114325175)) (node (lf 14832738461) (lf 13422461000) (lf 14832738461) (lf 14832738461))) (node (node (lf 109960357789828) (lf 3211535) (lf 7305649320498383061004) (lf 109960357789828)) (node (lf 130304812884133) (lf 13086916648) (lf 130304812884133) (lf 130304812884133)) (node (lf 57730333745221) (lf 9371729702649489375262) (lf 57730333745221) (lf 57730333745221)) (node (lf 7852630117) (lf 1130504670667014152) (lf 7852630117) (lf 7852630117))) (node (node (lf 1225023080250834952) (lf 3522881) (lf 7305649324896429572116) (lf 1225023080250834952)) (node (lf 93091568025198314593337364) (lf 109964249595968) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16040681615) (lf 810742495222071340) (lf 16040681615) (lf 16040681615)) (node (lf 68727060930667) (lf 1130533258909286422) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1261056277933637640) (lf 3162479) (lf 1098975077108449316) (lf 1261056277933637640)) (node (lf 4362543145) (lf 139646433132611) (lf 4362543145) (lf 4362543145)) (node (lf 122609976533143) (lf 1008905279020466228) (lf 122609976533143) (lf 122609976533143)) (node (lf 62129856913489) (lf 1130538758749208632) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 2483200005) (lf 14020088513050138345532) (lf 747672310303211528) (lf 2483200005)) (node (lf 1035927981061849222) (lf 810733699330375708) (lf 1071957873766563896) (lf 1035927981061849222)) (node (lf 1630403) (lf 688144) (lf 1630403) (lf 1630403)) (node (lf 2089183) (lf 1080976068271833164) (lf 2089183) (lf 2089183))) (node (node (lf 24740152582149) (lf 3473693) (lf 828739302619283468) (lf 24740152582149)) (node (lf 11142328850567594852366) (lf 963864889196724268) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 128106595131529) (lf 138549069316126) (lf 128106595131529) (lf 128106595131529)) (node (lf 9003074085041038983332) (lf 1130484879725854732) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 5704491029) (lf 3424585) (lf 972858889278717972) (lf 5704491029)) (node (lf 9002857885867424759972) (lf 138546787123235) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 62127843418129) (lf 112161729380396) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507057873069) (lf 1130533259848810532) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 12684861589) (lf 3162487) (lf 891802891542118436) (lf 12684861589)) (node (lf 94905178124558540946620442) (lf 1135030262339436640) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510288969) (lf 900819985864589366) (lf 6510288969) (lf 6510288969)) (node (lf 1990771) (lf 108862053679174) (lf 1990771) (lf 1990771)))) (node (node (node (lf 1543577607) (lf 9408965512754617893054) (lf 9002839845076273135624) (lf 1543577607)) (node (lf 3154485291) (lf 774708756708950046) (lf 8560262135479863541828) (lf 3154485291)) (node (lf 918844288368394372) (lf 8264916049926136627228) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 843877) (lf 15033172052) (lf 843877) (lf 843877))) (node (node (lf 774704907278172292) (lf 3211559) (lf 6051207674188580175886) (lf 774704907278172292)) (node (lf 131404458745999) (lf 1008901984982138926) (lf 131404458745999) (lf 131404458745999)) (node (lf 44535388921925) (lf 109955995140136) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577847527) (lf 1130538755796418572) (lf 16577847527) (lf 16577847527))) (node (node (lf 5838725143) (lf 3424599) (lf 828759098526203926) (lf 5838725143)) (node (lf 93696104730989123407757334) (lf 13423370312) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1089988771729391762) (lf 98967723868206) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8855504637150434525356) (lf 1130538757541249062) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14966579343) (lf 3359103) (lf 882802295128490022) (lf 14966579343)) (node (lf 9224227824150015983770) (lf 1144052856904466556) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 680011) (lf 131953610063926) (lf 680011) (lf 680011)) (node (lf 68727329169461) (lf 138004547862608) (lf 68727329169461) (lf 68727329169461))))) (node (node (node (node (lf 548871) (lf 69826975031351) (lf 1130537662861443182) (lf 548871)) (node (lf 29140078370853) (lf 109955995164688) (lf 1107986675215024184) (lf 29140078370853)) (node (lf 4362592311) (lf 95661806960656) (lf 4362592311) (lf 4362592311)) (node (lf 8389402717) (lf 16107044928) (lf 8389402717) (lf 8389402717))) (node (node (lf 1122313) (lf 3482023) (lf 792711609138135052) (lf 1122313)) (node (lf 97318390292621) (lf 1134996726899245086) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933166964805) (lf 117658213859356) (lf 48933166964805) (lf 48933166964805)) (node (lf 1990891) (lf 16844980251) (lf 1990891) (lf 1990891))) (node (node (lf 10671480967) (lf 3424567) (lf 828740402130911246) (lf 10671480967)) (node (lf 12282388627) (lf 1144013272338382900) (lf 12282388627) (lf 12282388627)) (node (lf 130305886871693) (lf 138546787287080) (lf 130305886871693) (lf 130305886871693)) (node (lf 131957033582792) (lf 1130533258775068692) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 3825393685) (lf 3260771) (lf 747687703466000420) (lf 3825393685)) (node (lf 9076653869361651826838) (lf 123151745450051) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103366625961301253300994070) (lf 1144009971320127534) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16175194287) (lf 134152231018612) (lf 16175194287) (lf 16175194287)))) (node (node (node (lf 1597579) (lf 9372058511608756486326) (lf 792716006916276232) (lf 1597579)) (node (lf 88858040197222780681601030) (lf 1597456) (lf 882806687403638840) (lf 88858040197222780681601030)) (node (lf 1144019320927797406) (lf 139646432968720) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 6510338135) (lf 117661166649416) (lf 6510338135) (lf 6510338135))) (node (node (lf 1006739467) (lf 3440913) (lf 8707601870102859120652) (lf 1006739467)) (node (lf 8707709976289488486564) (lf 1597480) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 48933703852041) (lf 10603724830) (lf 48933703852041) (lf 48933703852041)) (node (lf 7852564517) (lf 1130512367248523272) (lf 7852564517) (lf 7852564517))) (node (node (lf 82814444134824463330082835) (lf 3227973) (lf 8707601874500905631764) (lf 82814444134824463330082835)) (node (lf 99517816152213) (lf 10939433024) (lf 99517816152213) (lf 99517816152213)) (node (lf 16040845455) (lf 100067101294636) (lf 16040845455) (lf 16040845455)) (node (lf 68727060930637) (lf 96768030367780) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 221203) (lf 3309935) (lf 828752496758816804) (lf 221203)) (node (lf 1515702) (lf 1080981569252753494) (lf 1515702) (lf 1515702)) (node (lf 9076798002144061571222) (lf 109963242962996) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1657386792527921232) (lf 107757508788251) (lf 1657386792527921232) (lf 1657386792527921232)))) (node (node (node (lf 10000343173) (lf 16980484285) (lf 882802293115224072) (lf 10000343173)) (node (lf 57727112241189) (lf 918841536836894748) (lf 9002983986652628320312) (lf 57727112241189)) (node (lf 46734412161093) (lf 15033171984) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332555800657) (lf 117661435084876) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 42334217805837) (lf 3408159) (lf 8781478918390379118604) (lf 42334217805837)) (node (lf 105015240155303) (lf 11543273516) (lf 105015240155303) (lf 105015240155303)) (node (lf 1044945627757707400) (lf 94563637493800) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7047274567) (lf 138000521592844) (lf 7047274567) (lf 7047274567))) (node (node (lf 83418980840616371454885892) (lf 3391821) (lf 6125057705276382412822) (lf 83418980840616371454885892)) (node (lf 9002857885867424645268) (lf 139648916504640) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 62128917192721) (lf 1135001672419541036) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104396091621) (lf 96768164585510) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14832607389) (lf 3309943) (lf 972867685371740196) (lf 14832607389)) (node (lf 1548443) (lf 16107044931) (lf 1548443) (lf 1548443)) (node (lf 123159866687688) (lf 8265042165009354391606) (lf 123159866687688) (lf 123159866687688)) (node (lf 16577896691) (lf 1130522267014070342) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 2617368583) (lf 16980517089) (lf 7969876220142187741192) (lf 2617368583)) (node (lf 90068884478223274941366282) (lf 819744752982736926) (lf 1044943972181082182) (lf 90068884478223274941366282)) (node (lf 1630279) (lf 9371729701549977747484) (lf 1630279) (lf 1630279)) (node (lf 827427) (lf 17046683732) (lf 827427) (lf 827427))) (node (node (lf 7527046286980775231620) (lf 3326247) (lf 6789140487533087719438) (lf 7527046286980775231620)) (node (lf 8781505959783715651726) (lf 1135002774548742190) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 42336231399437) (lf 918844280247222312) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577781927) (lf 138000521609230) (lf 16577781927) (lf 16577781927))) (node (node (lf 47832447049751) (lf 3277145) (lf 1107982275423682582) (lf 47832447049751)) (node (lf 105015777091751) (lf 112161125466188) (lf 105015777091751) (lf 105015777091751)) (node (lf 64327403610133) (lf 95663149285422) (lf 64327403610133) (lf 64327403610133)) (node (lf 1957999) (lf 138001058758712) (lf 1957999) (lf 1957999))) (node (node (lf 1294492) (lf 3473791) (lf 828753596270444582) (lf 1294492)) (node (lf 4362575901) (lf 819741997224149008) (lf 4362575901) (lf 4362575901)) (node (lf 1810635) (lf 918844280247222336) (lf 1810635) (lf 1810635)) (node (lf 13724904574675183108148) (lf 1044953871208480856) (lf 13724904574675183108148) (lf 13724904574675183108148))))) (node (node (node (node (lf 77978150488493595035746308) (lf 140204310421719) (lf 7231754255613330292744) (lf 77978150488493595035746308)) (node (lf 125906229502117) (lf 10939432976) (lf 972886382975057990) (lf 125906229502117)) (node (lf 4228309039) (lf 1144009971319816208) (lf 4228309039) (lf 4228309039)) (node (lf 6241820701) (lf 17046683712) (lf 6241820701) (lf 6241820701))) (node (node (lf 2751537157) (lf 3211529) (lf 6051207673089068548108) (lf 2751537157)) (node (lf 130303739125901) (lf 94560953106467) (lf 130303739125901) (lf 130303739125901)) (node (lf 57729796874311) (lf 138548935098396) (lf 57729796874311) (lf 57729796874311)) (node (lf 1990819) (lf 1130484879457419272) (lf 1990819) (lf 1990819))) (node (node (lf 9346855575561) (lf 3506491) (lf 6051207677487115059220) (lf 9346855575561)) (node (lf 1482805) (lf 1008906383028650038) (lf 1482805) (lf 1482805)) (node (lf 1062970472097464516) (lf 15033172008) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040960235) (lf 138000521674774) (lf 16040960235) (lf 16040960235))) (node (node (lf 5973155863) (lf 3211625) (lf 828759099465728036) (lf 5973155863)) (node (lf 31339772813353) (lf 688163) (lf 31339772813353) (lf 31339772813353)) (node (lf 122610110881991) (lf 9371909855430677545006) (lf 122610110881991) (lf 122610110881991)) (node (lf 17114718439) (lf 1130511270958104632) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 1089541) (lf 2072827) (lf 6125057697579801018376) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 139648916504592) (lf 9002893914660080746552) (lf 88859811120685952352403462)) (node (lf 175926223028284) (lf 1080973869248479248) (lf 175926223028284) (lf 175926223028284)) (node (lf 6376054815) (lf 9371954905720602493000) (lf 6376054815) (lf 6376054815))) (node (node (lf 13624254603) (lf 3358995) (lf 7231871351402665394188) (lf 13624254603)) (node (lf 8707709976289488437388) (lf 819749701120606252) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 119310502125765) (lf 9371864810638310735902) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638241477) (lf 972862740790706184) (lf 15638241477) (lf 15638241477))) (node (node (lf 12013723795) (lf 3162439) (lf 96766956011540) (lf 12013723795)) (node (lf 103916265447573) (lf 123156241842240) (lf 103916265447573) (lf 103916265447573)) (node (lf 130856783528078) (lf 1080958476085624876) (lf 130856783528078) (lf 130856783528078)) (node (lf 68726792429613) (lf 1130511269615927332) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1269907) (lf 3441009) (lf 9002839860469435924516) (lf 1269907)) (node (lf 499755) (lf 14362894422) (lf 499755) (lf 499755)) (node (lf 1777753) (lf 12080283700) (lf 1777753) (lf 1777753)) (node (lf 16175194345) (lf 972885282054144068) (lf 16175194345) (lf 16175194345)))) (node (node (node (lf 11074117765) (lf 69826975227999) (lf 1062946278210371592) (lf 11074117765)) (node (lf 31338833158153) (lf 10940022812) (lf 9076861034940148318264) (lf 31338833158153)) (node (lf 97926681115943860034904130) (lf 17046683664) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1585320401457348688) (lf 131955086458956) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 81000834017453136196747268) (lf 3522847) (lf 1062926485121794060) (lf 81000834017453136196747268)) (node (lf 131404458762415) (lf 1144008874291871788) (lf 131404458762415) (lf 131404458762415)) (node (lf 1663051) (lf 11677319208) (lf 1663051) (lf 1663051)) (node (lf 7449927719) (lf 882790748511567884) (lf 7449927719) (lf 7449927719))) (node (node (lf 85771907383428) (lf 3178833) (lf 7305649325995941199894) (lf 85771907383428)) (node (lf 65424767508503) (lf 918844288233209928) (lf 65424767508503) (lf 65424767508503)) (node (lf 12396716473473078722576) (lf 9371909854331165917228) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 139104396091565) (lf 1130512369261789222) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10551816850382935736334) (lf 3219847) (lf 1098968476817162276) (lf 10551816850382935736334)) (node (lf 1564827) (lf 16912769148) (lf 1564827) (lf 1564827)) (node (lf 15034163400) (lf 8265060179407863906358) (lf 15034163400) (lf 15034163400)) (node (lf 16577880243) (lf 1130537660177088582) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 4765048839) (lf 139654890127584) (lf 7969885227341442498568) (lf 4765048839)) (node (lf 11745452171) (lf 918841536971112478) (lf 9076861042636729712710) (lf 11745452171)) (node (lf 98531217821732469624815622) (lf 1080949679992602652) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 942147) (lf 131955757547606) (lf 942147) (lf 942147))) (node (node (lf 25839664226315) (lf 3375405) (lf 7969732108252646506510) (lf 25839664226315)) (node (lf 11879694508) (lf 819754099167117364) (lf 11879694508) (lf 11879694508)) (node (lf 59929625501773) (lf 13422362664) (lf 59929625501773) (lf 59929625501773)) (node (lf 62129453998121) (lf 1130533258372415502) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 118209782145171) (lf 3539291) (lf 7969822184643240591382) (lf 118209782145171)) (node (lf 135802102669479) (lf 1008918477656555596) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974726248130400632852) (lf 1135002771931004974) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69826438324271) (lf 138001998282822) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1835166) (lf 1335363) (lf 9076626837863919976486) (lf 1835166)) (node (lf 8389107765) (lf 4295294992) (lf 8389107765) (lf 8389107765)) (node (lf 1827019) (lf 1008918473160097856) (lf 1827019) (lf 1827019)) (node (lf 138554908754148) (lf 1130537661385048152) (lf 138554908754148) (lf 138554908754148))))) (node (node (node (node (lf 1335429) (lf 140204310323383) (lf 792711608869699592) (lf 1335429)) (node (lf 1026919682631049378) (lf 117660831105040) (lf 129754184122448) (lf 1026919682631049378)) (node (lf 8523341871) (lf 12214255632) (lf 8523341871) (lf 8523341871)) (node (lf 15101305037) (lf 8855355999663247949896) (lf 15101305037) (lf 15101305037))) (node (node (lf 79791760605864921497911300) (lf 3195149) (lf 6125057699778824273932) (lf 79791760605864921497911300)) (node (lf 103915728511117) (lf 109964249595944) (lf 103915728511117) (lf 103915728511117)) (node (lf 57729259986953) (lf 7895981169550786134046) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315726437) (lf 747682759421771784) (lf 7315726437) (lf 7315726437))) (node (node (lf 1224988445433233416) (lf 3408193) (lf 7969669061156398088212) (lf 1224988445433233416)) (node (lf 64325255864357) (lf 13087719478) (lf 64325255864357) (lf 64325255864357)) (node (lf 8707854107422429315212) (lf 1144052852273938472) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943787) (lf 1130512368188047382) (lf 16040943787) (lf 16040943787))) (node (node (lf 5973155849) (lf 3342697) (lf 972874287541846052) (lf 5973155849)) (node (lf 3825655849) (lf 138549404860500) (lf 3825655849) (lf 3825655849)) (node (lf 135804250415255) (lf 139649654702126) (lf 135804250415255) (lf 135804250415255)) (node (lf 9372026984762366017710) (lf 1130531062167699512) (lf 9372026984762366017710) (lf 9372026984762366017710)))) (node (node (node (lf 4630585349) (lf 2072701) (lf 7969732104954111623176) (lf 4630585349)) (node (lf 127005875298439) (lf 774704902311346204) (lf 9076689898154307928120) (lf 127005875298439)) (node (lf 581699) (lf 13690830864) (lf 581699) (lf 581699)) (node (lf 17114603743) (lf 138551887888456) (lf 17114603743) (lf 17114603743))) (node (node (lf 1155085) (lf 3424537) (lf 96766419140620) (lf 1155085)) (node (lf 34637770711055) (lf 918841537910636588) (lf 34637770711055) (lf 34637770711055)) (node (lf 119310502125705) (lf 117658348077086) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906676901) (lf 1130533257969762312) (lf 15906676901) (lf 15906676901))) (node (node (lf 1220629) (lf 3293511) (lf 7969822183543728963604) (lf 1220629)) (node (lf 134702591025301) (lf 524323) (lf 134702591025301) (lf 134702591025301)) (node (lf 62127843418185) (lf 109962706092076) (lf 62127843418185) (lf 62127843418185)) (node (lf 110016824881924623630630956) (lf 137999715794980) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10478164980977407000588) (lf 3195253) (lf 8560172045895129923620) (lf 10478164980977407000588)) (node (lf 516139) (lf 15033172003) (lf 516139) (lf 516139)) (node (lf 5973401673) (lf 123157382692916) (lf 5973401673) (lf 5973401673)) (node (lf 132507057856689) (lf 1130533261996294212) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 13221798021) (lf 14093884496544365527102) (lf 828737103596027912) (lf 13221798021)) (node (lf 10920724715757726105608) (lf 1135014318951071772) (lf 8560181070686570725444) (lf 10920724715757726105608)) (node (lf 125907840344261) (lf 918820090991149084) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101305049) (lf 1008923970718318676) (lf 15101305049) (lf 15101305049))) (node (node (lf 95118293049477) (lf 3260709) (lf 8707908114877520871436) (lf 95118293049477)) (node (lf 131403384971407) (lf 900827139535339566) (lf 131403384971407) (lf 131403384971407)) (node (lf 13758980235) (lf 12080021544) (lf 13758980235) (lf 13758980235)) (node (lf 16040927463) (lf 137998105182220) (lf 16040927463) (lf 16040927463))) (node (node (lf 1237015) (lf 3391829) (lf 8707601875600417259542) (lf 1237015)) (node (lf 93694038668630720082395158) (lf 1080973874818842696) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5839151123) (lf 9372026947921477763116) (lf 5839151123) (lf 5839151123)) (node (lf 130307497500845) (lf 1130531060959739942) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10671546511) (lf 3441021) (lf 8781623046772594769956) (lf 10671546511)) (node (lf 2056371) (lf 17046683715) (lf 2056371) (lf 2056371)) (node (lf 778323) (lf 1135007169977679926) (lf 778323) (lf 778323)) (node (lf 68727329415253) (lf 118755510911056) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 13355786375) (lf 3187075) (lf 1044909887320621064) (lf 13355786375)) (node (lf 59926403964965) (lf 963859941058854942) (lf 1098997064119550032) (lf 59926403964965)) (node (lf 127008023060679) (lf 9371846795140289593372) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925349) (lf 131956428636256) (lf 1925349) (lf 1925349))) (node (node (lf 9961376916589078724614) (lf 3359023) (lf 9002749776382260445198) (lf 9961376916589078724614)) (node (lf 16107577516) (lf 1008905283517022260) (lf 16107577516) (lf 16107577516)) (node (lf 100344827939109294114947140) (lf 963882476215304232) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13282128667113555558440) (lf 96767426330644) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 118209782145159) (lf 3440993) (lf 972859988790345750) (lf 118209782145159)) (node (lf 135801968418967) (lf 13691543628) (lf 135801968418967) (lf 135801968418967)) (node (lf 48934106587159) (lf 7896125293534955274286) (lf 48934106587159) (lf 48934106587159)) (node (lf 13503521126143666995246) (lf 118759068229720) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 319523) (lf 10939072528) (lf 882806693846089784) (lf 319523)) (node (lf 12685058221) (lf 117653515862032) (lf 12685058221) (lf 12685058221)) (node (lf 2056403) (lf 688192) (lf 2056403) (lf 2056403)) (node (lf 1135041812513980596) (lf 1130537662458789992) (lf 1135041812513980596) (lf 1135041812513980596)))))) (node (node (node (node (node (lf 286725) (lf 65428660084791) (lf 1108015261108060268) (lf 286725)) (node (lf 1400995) (lf 100066497314832) (lf 1062950678941237304) (lf 1400995)) (node (lf 16980091037) (lf 11543085072) (lf 16980091037) (lf 16980091037)) (node (lf 1810525) (lf 1080987063388209216) (lf 1810525) (lf 1810525))) (node (node (lf 13355901063) (lf 3350935) (lf 8707908112678497615880) (lf 13355901063)) (node (lf 11068532865973856059404) (lf 10940039198) (lf 9076861061328427384936) (lf 11068532865973856059404)) (node (lf 8486466154191170060422) (lf 963856087936303132) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990887) (lf 9372081028500401651824) (lf 1990887) (lf 1990887))) (node (node (lf 10671480971) (lf 3424565) (lf 828759097989333006) (lf 10671480971)) (node (lf 12282405043) (lf 12080144436) (lf 12282405043) (lf 12282405043)) (node (lf 100344827939109294114897932) (lf 1144026463994478632) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1080992019110461640) (lf 1130512368053829652) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 963870386419851398) (lf 3162467) (lf 6789149506826970382372) (lf 963870386419851398)) (node (lf 9076653869361651925158) (lf 1144026468625399884) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426781003799) (lf 963865983540953134) (lf 65426781003799) (lf 65426781003799)) (node (lf 132507192058031) (lf 129754184507500) (lf 132507192058031) (lf 132507192058031)))) (node (node (node (lf 1597575) (lf 1144050111280234678) (lf 666607517010395144) (lf 1597575)) (node (lf 30239724216359) (lf 131954482479120) (lf 1108004267401068632) (lf 30239724216359)) (node (lf 12819226783) (lf 131948912050192) (lf 12819226783) (lf 12819226783)) (node (lf 16980353181) (lf 1135017065582329928) (lf 16980353181) (lf 16980353181))) (node (node (lf 13422895238) (lf 3244303) (lf 738667310071709708) (lf 13422895238)) (node (lf 130303739076749) (lf 117658683621416) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933166948361) (lf 98966650126366) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315693637) (lf 882780298318929928) (lf 7315693637) (lf 7315693637))) (node (node (lf 1204243) (lf 3547567) (lf 738671708118220820) (lf 1204243)) (node (lf 101716973740197) (lf 112161125400640) (lf 101716973740197) (lf 101716973740197)) (node (lf 16040845511) (lf 98967589650476) (lf 16040845511) (lf 16040845511)) (node (lf 62129722712141) (lf 1130534358420930582) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1261056277933621256) (lf 3211631) (lf 1107982276363206692) (lf 1261056277933621256)) (node (lf 12416630964) (lf 139651063988308) (lf 12416630964) (lf 12416630964)) (node (lf 135804116066455) (lf 12080119860) (lf 135804116066455) (lf 135804116066455)) (node (lf 62129722695761) (lf 891820483057057819) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 4630683653) (lf 114852565098911132447113276) (lf 7969741112153366380552) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 89620667170844) (lf 1098979471933440056) (lf 8486322024707295297670)) (node (lf 1663171) (lf 138546787287056) (lf 1663171) (lf 1663171)) (node (lf 1826975) (lf 13690896460) (lf 1826975) (lf 1826975))) (node (node (lf 24740957921293) (lf 3490077) (lf 7969822179145682452492) (lf 24740957921293)) (node (lf 97318524510375) (lf 1008900885470511148) (lf 97318524510375) (lf 97318524510375)) (node (lf 128107668906121) (lf 139648580960286) (lf 128107668906121) (lf 128107668906121)) (node (lf 1892455) (lf 1130493675819008012) (lf 1892455) (lf 1892455))) (node (node (lf 3556941829) (lf 3457353) (lf 1062930883168305172) (lf 3556941829)) (node (lf 9002857885867424759956) (lf 138549404860480) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 62128917192777) (lf 9298077842039919706156) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104127639757) (lf 1130534359360454692) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 14832345237) (lf 3211639) (lf 7969885242734605287460) (lf 14832345237)) (node (lf 1564861) (lf 1135030259721961539) (lf 1564861) (lf 1564861)) (node (lf 12691792317210438565960) (lf 1008906378532094006) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 7986913395) (lf 138001997496390) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 2617319431) (lf 17114833137) (lf 9076626821371245559816) (lf 2617319431)) (node (lf 3020251147) (lf 878296495940796446) (lf 8707836088069808390212) (lf 3020251147)) (node (lf 8412634141899923931268) (lf 94568469331996) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 876645) (lf 16107044948) (lf 876645) (lf 876645))) (node (node (lf 918820095354028164) (lf 3227943) (lf 675618014800035854) (lf 918820095354028164)) (node (lf 7010555477762724118670) (lf 11678277678) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 59928820162635) (lf 112155286831144) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040911047) (lf 738675560569667598) (lf 16040911047) (lf 16040911047))) (node (node (lf 5838659591) (lf 3490135) (lf 891809493309505558) (lf 5838659591)) (node (lf 101717107957927) (lf 1135017065582231619) (lf 101717107957927) (lf 101717107957927)) (node (lf 48933972369477) (lf 8264961095818015064110) (lf 48933972369477) (lf 48933972369477)) (node (lf 9298240007368015970476) (lf 101166881374235) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 14966841503) (lf 3383707) (lf 96768163971110) (lf 14966841503)) (node (lf 1548349) (lf 85764591550480) (lf 1548349) (lf 1548349)) (node (lf 104576584825608356753915930) (lf 9372026953419035902006) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 64328208916533) (lf 138004682096720) (lf 64328208916533) (lf 64328208916533))))) (node (node (node (node (lf 155659) (lf 13798732086116386390070) (lf 1130538762373087342) (lf 155659)) (node (lf 88255274378863047984037892) (lf 109964249595920) (lf 107763951337540) (lf 88255274378863047984037892)) (node (lf 4362592303) (lf 95663149137936) (lf 4362592303) (lf 4362592303)) (node (lf 6510321693) (lf 1135039055815114816) (lf 6510321693) (lf 6510321693))) (node (node (lf 1140924423) (lf 3514795) (lf 6789041407241773760524) (lf 1140924423)) (node (lf 130304007577771) (lf 1135014319085289502) (lf 130304007577771) (lf 130304007577771)) (node (lf 57729259987013) (lf 9371909845535072895004) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925315) (lf 138004682096667) (lf 1925315) (lf 1925315))) (node (node (lf 11745222791) (lf 3359035) (lf 7969822180245194080270) (lf 11745222791)) (node (lf 16308953267) (lf 100066497396790) (lf 16308953267) (lf 16308953267)) (node (lf 130306960629957) (lf 14362001448) (lf 130306960629957) (lf 130306960629957)) (node (lf 131957033566408) (lf 1130534358286712852) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 5972877333) (lf 3309923) (lf 7969741127546529169444) (lf 5972877333)) (node (lf 9076653868811560468630) (lf 123158389325908) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038939215151126) (lf 8265105211006091182126) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114718443) (lf 138005085290612) (lf 17114718443) (lf 17114718443)))) (node (node (node (lf 1335443) (lf 2056315) (lf 6789077433839769534472) (lf 1335443)) (node (lf 88859811120685952419553314) (lf 138549404860432) (lf 7969876246530466807864) (lf 88859811120685952419553314)) (node (lf 1441187619047702584) (lf 918844280247222288) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8523620447) (lf 9371909869724328706120) (lf 8523620447) (lf 8523620447))) (node (node (lf 5033287691) (lf 3457297) (lf 8781388846397831544844) (lf 5033287691)) (node (lf 8707655931444491223180) (lf 138549404860456) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57729796874249) (lf 109961766567966) (lf 57729796874249) (lf 57729796874249)) (node (lf 6778560549) (lf 85221278613512) (lf 6778560549) (lf 6778560549))) (node (node (lf 10134659219) (lf 3260741) (lf 9002749779680795328532) (lf 10134659219)) (node (lf 134702322573477) (lf 5637693504) (lf 134702322573477) (lf 134702322573477)) (node (lf 130856783528134) (lf 9371765739143089799212) (lf 130856783528134) (lf 130856783528134)) (node (lf 68727060930605) (lf 138000521789476) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 221195) (lf 3342703) (lf 7969822192339821985828) (lf 221195)) (node (lf 1515700) (lf 1080981571400237142) (lf 1515700) (lf 1515700)) (node (lf 9076770979996205891734) (lf 918833285667848244) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 132507192107241) (lf 107762542051396) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 11074084997) (lf 139104664527037) (lf 96766150705160) (lf 11074084997)) (node (lf 31338833174537) (lf 89620667334684) (lf 9076770962947600744504) (lf 31338833174537)) (node (lf 55531042086981) (lf 16107044880) (lf 55531042086981) (lf 55531042086981)) (node (lf 12986944728738600517712) (lf 9371909871923351961676) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 80999653353768227677749252) (lf 3440927) (lf 7969876222341210996748) (lf 80999653353768227677749252)) (node (lf 97318524477583) (lf 13087637548) (lf 97318524477583) (lf 97318524477583)) (node (lf 8560262138234951729288) (lf 1008900880973791272) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7047274535) (lf 828739301008433164) (lf 7047274535) (lf 7047274535))) (node (node (lf 99516339626131) (lf 3457357) (lf 792723704437309462) (lf 99516339626131)) (node (lf 1499191) (lf 139646432993344) (lf 1499191) (lf 1499191)) (node (lf 12396716473473078755400) (lf 1144008871808499756) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 132507057823949) (lf 138000521805862) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 121506572181645) (lf 3342711) (lf 1044925280483409956) (lf 121506572181645)) (node (lf 2056381) (lf 16107724912) (lf 2056381) (lf 2056381)) (node (lf 15034163414) (lf 109963377180726) (lf 15034163414) (lf 15034163414)) (node (lf 16443662547) (lf 1130531063107223622) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 4764852231) (lf 139654890127584) (lf 8560172030501967134728) (lf 4764852231)) (node (lf 11745468587) (lf 89620801388574) (lf 1062958370958999622) (lf 11745468587)) (node (lf 12027736550504451858498) (lf 7896017197248293535772) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 942183) (lf 1144052852273938516) (lf 942183) (lf 942183))) (node (node (lf 918828892453707908) (lf 3424553) (lf 7231862345302922264590) (lf 918828892453707908)) (node (lf 8781505959783715618958) (lf 1135014320159031342) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 51132727140421) (lf 109956800512040) (lf 51132727140421) (lf 51132727140421)) (node (lf 15503777959) (lf 1130511268139532302) (lf 15503777959) (lf 15503777959))) (node (node (lf 84023517546408279781031942) (lf 3359067) (lf 7231952421693516349462) (lf 84023517546408279781031942)) (node (lf 105015777091735) (lf 112155823800387) (lf 105015777091735) (lf 105015777091735)) (node (lf 64327135043605) (lf 1008901980485582894) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856929839) (lf 107763951951940) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 15033680028) (lf 3506559) (lf 7969822193439333613606) (lf 15033680028)) (node (lf 8389140541) (lf 10603446288) (lf 8389140541) (lf 8389140541)) (node (lf 2056413) (lf 13422362688) (lf 2056413) (lf 2056413)) (node (lf 13724936101521842143284) (lf 1130531064315183192) (lf 13724936101521842143284) (lf 13724936101521842143284))))) (node (node (node (node (lf 1106053) (lf 140204310421687) (lf 630578719991365640) (lf 1106053)) (node (lf 125905692565637) (lf 5637693456) (lf 1107994371796418630) (lf 125905692565637)) (node (lf 4228309023) (lf 963869282075574288) (lf 4228309023) (lf 4228309023)) (node (lf 8389369933) (lf 1144052852273938496) (lf 8389369933) (lf 8389369933))) (node (node (lf 2751602697) (lf 3293449) (lf 792716007184711692) (lf 2751602697)) (node (lf 103915728511141) (lf 94568939094056) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535120453641) (lf 139648446742556) (lf 44535120453641) (lf 44535120453641)) (node (lf 1597603) (lf 1130485978969063432) (lf 1597603) (lf 1597603))) (node (node (lf 44531361898509) (lf 3522875) (lf 792716007721582612) (lf 44531361898509)) (node (lf 29140480991253) (lf 1080963977066709046) (lf 29140480991253) (lf 29140480991253)) (node (lf 990904631520952460) (lf 16107044904) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 15906726091) (lf 1130504671606538262) (lf 15906726091) (lf 15906726091))) (node (node (lf 3825377289) (lf 3228009) (lf 882802294994272292) (lf 3825377289)) (node (lf 3825655861) (lf 1335380) (lf 3825655861) (lf 3825655861)) (node (lf 122610110881943) (lf 123156980039726) (lf 122610110881943) (lf 122610110881943)) (node (lf 140203773452463) (lf 1130512370469748792) (lf 140203773452463) (lf 140203773452463)))) (node (node (node (lf 872488965) (lf 2089211) (lf 792723703497785352) (lf 872488965)) (node (lf 100617059360903) (lf 139651063988240) (lf 891813886658396216) (lf 100617059360903)) (node (lf 175926223028280) (lf 13422362640) (lf 175926223028280) (lf 175926223028280)) (node (lf 8523603999) (lf 131954818023496) (lf 8523603999) (lf 8523603999))) (node (node (lf 11476787339) (lf 3178773) (lf 7969741114352389636108) (lf 11476787339)) (node (lf 1433647) (lf 94568939257900) (lf 1433647) (lf 1433647)) (node (lf 128106595147973) (lf 963857187447930910) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241445) (lf 1130522262853320712) (lf 15638241445) (lf 15638241445))) (node (node (lf 14161207443) (lf 3211591) (lf 972874286468104212) (lf 14161207443)) (node (lf 134702859493557) (lf 131948912050211) (lf 134702859493557) (lf 134702859493557)) (node (lf 130856783495310) (lf 11543248940) (lf 130856783495310) (lf 130856783495310)) (node (lf 59930162339885) (lf 891802896575283236) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 1269899) (lf 3457393) (lf 7305793448880598712356) (lf 1269899)) (node (lf 499739) (lf 1135024762163740739) (lf 499739) (lf 499739)) (node (lf 53332287348821) (lf 8265105214304626065460) (lf 53332287348821) (lf 53332287348821)) (node (lf 132507192074417) (lf 972885279906660420) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 13221601413) (lf 69826975227967) (lf 1098975075229401096) (lf 13221601413)) (node (lf 57728185999397) (lf 10469531676) (lf 9003083065844430651448) (lf 57728185999397)) (node (lf 97926090784102505085681668) (lf 1144052852273938448) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1585320401457315920) (lf 138552156323916) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 95118293049483) (lf 3178789) (lf 8560262104693537964044) (lf 95118293049483)) (node (lf 131403519221903) (lf 1144021519279570988) (lf 131403519221903) (lf 131403519221903)) (node (lf 5167996939) (lf 900818886352863272) (lf 5167996939) (lf 5167996939)) (node (lf 7986798663) (lf 1130511268005314572) (lf 7986798663) (lf 7986798663))) (node (node (lf 98966516703378) (lf 3211601) (lf 738672807629848598) (lf 98966516703378)) (node (lf 65424633258007) (lf 109956800512067) (lf 65424633258007) (lf 65424633258007)) (node (lf 101553901350691461164236816) (lf 8855446056262632734764) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 132507057627309) (lf 137999850012710) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10551960965571011592206) (lf 3375485) (lf 1107975676206120996) (lf 10551960965571011592206)) (node (lf 2056383) (lf 16912449603) (lf 2056383) (lf 2056383)) (node (lf 778333) (lf 112162400469046) (lf 778333) (lf 778333)) (node (lf 16309182643) (lf 1130538759688732742) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 9597689991) (lf 17047617760) (lf 8560181037701221892104) (lf 9597689991)) (node (lf 15772016811) (lf 89620801552414) (lf 1044953867785797712) (lf 15772016811)) (node (lf 14430052551) (lf 10469507100) (lf 14430052551) (lf 14430052551)) (node (lf 942115) (lf 9372026971011221946454) (lf 942115) (lf 942115))) (node (node (lf 17043571204103) (lf 3391789) (lf 8560027918612425900046) (lf 17043571204103)) (node (lf 131953275027628) (lf 98966985769012) (lf 131953275027628) (lf 131953275027628)) (node (lf 59928820162573) (lf 1135017065582231592) (lf 59928820162573) (lf 59928820162573)) (node (lf 13282160193960349040712) (lf 738675560972320788) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 100615985488007) (lf 3318163) (lf 8560117995003019984918) (lf 100615985488007)) (node (lf 135802102669463) (lf 1008918473160097859) (lf 135802102669463) (lf 135802102669463)) (node (lf 102762974726246480931749908) (lf 1144009971319963694) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 69826438291503) (lf 11812429904) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1835164) (lf 85766403489808) (lf 972868784883367974) (lf 1835164)) (node (lf 4094009373) (lf 109955994943504) (lf 4094009373) (lf 4094009373)) (node (lf 2056415) (lf 13690830912) (lf 2056415) (lf 2056415)) (node (lf 1135041812513980596) (lf 1130538760896692312) (lf 1135041812513980596) (lf 1135041812513980596))))) (node (node (node (node (lf 1597573) (lf 140204310192311) (lf 6789041405042750504968) (lf 1597573)) (node (lf 1026915284114751620) (lf 123156241842192) (lf 134152230699088) (lf 1026915284114751620)) (node (lf 8523341855) (lf 1144014369366392848) (lf 8523341855) (lf 8523341855)) (node (lf 16980386013) (lf 112163608428616) (lf 16980386013) (lf 16980386013))) (node (node (lf 9195012228) (lf 3244301) (lf 792723703766220812) (lf 9195012228)) (node (lf 130304812916909) (lf 112155286634531) (lf 130304812916909) (lf 130304812916909)) (node (lf 48933703852101) (lf 94568603549726) (lf 48933703852101) (lf 48933703852101)) (node (lf 7852597349) (lf 1130494775062216712) (lf 7852597349) (lf 7852597349))) (node (node (lf 10035389073414974177288) (lf 3440961) (lf 6125057704176870785044) (lf 10035389073414974177288)) (node (lf 64325255864341) (lf 1135007172595253302) (lf 64325255864341) (lf 64325255864341)) (node (lf 1062970472097415308) (lf 783720897457799212) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 15772246187) (lf 137998776270870) (lf 15772246187) (lf 15772246187))) (node (node (lf 1261038683465875464) (lf 3178861) (lf 1044931881579905060) (lf 1261038683465875464)) (node (lf 35737953542185) (lf 138546787287107) (lf 35737953542185) (lf 35737953542185)) (node (lf 135804116164807) (lf 9372080992216517935150) (lf 135804116164807) (lf 135804116164807)) (node (lf 1974385) (lf 1130533261190987832) (lf 1974385) (lf 1974385)))) (node (node (node (lf 1409392645) (lf 68727329366077) (lf 8560027915313891016712) (lf 1409392645)) (node (lf 819750800901554310) (lf 878296495806578716) (lf 972878680488017976) (lf 819750800901554310)) (node (lf 614467) (lf 1144026463994478608) (lf 614467) (lf 614467)) (node (lf 1827031) (lf 139651399532616) (lf 1827031) (lf 1827031))) (node (node (lf 24740152582155) (lf 3375389) (lf 972874285931233292) (lf 24740152582155)) (node (lf 61026049777679) (lf 94568939421740) (lf 61026049777679) (lf 61026049777679)) (node (lf 128106595147913) (lf 9371909846634584522782) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443547845) (lf 1130534357481406472) (lf 16443547845) (lf 16443547845))) (node (node (lf 1946329107) (lf 3342663) (lf 882786896194338836) (lf 1946329107)) (node (lf 103915996881045) (lf 1335360) (lf 103915996881045) (lf 103915996881045)) (node (lf 44535388905489) (lf 918828887621337132) (lf 44535388905489) (lf 44535388905489)) (node (lf 110016382146554406048989228) (lf 1130522264732368932) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10478164998020038606868) (lf 3228021) (lf 8707745998485074772004) (lf 10478164998020038606868)) (node (lf 516123) (lf 15033720928) (lf 516123) (lf 516123)) (node (lf 53332287332425) (lf 131953475846196) (lf 53332287332425) (lf 53332287332425)) (node (lf 16175177905) (lf 1130534361507938372) (lf 16175177905) (lf 16175177905)))) (node (node (node (lf 7231862348606289805445) (lf 17114783983) (lf 7969822176946659196936) (lf 7231862348606289805445)) (node (lf 10920940896786378440712) (lf 1144003926019784732) (lf 972885277557784644) (lf 10920940896786378440712)) (node (lf 112713432342661) (lf 963856087935942684) (lf 112713432342661) (lf 112713432342661)) (node (lf 15101305049) (lf 14362001492) (lf 15101305049) (lf 15101305049))) (node (node (lf 112710479093893) (lf 3309861) (lf 9076861010750892507148) (lf 112710479093893)) (node (lf 105015105872015) (lf 918829992434565166) (lf 105015105872015) (lf 105015105872015)) (node (lf 1925323) (lf 900819985864507432) (lf 1925323) (lf 1925323)) (node (lf 16577798375) (lf 1130531059214909452) (lf 16577798375) (lf 16577798375))) (node (node (lf 2080563219) (lf 3424597) (lf 8781388851895389683734) (lf 2080563219)) (node (lf 93696104730989123407855654) (lf 13422362659) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16309215443) (lf 138550008840236) (lf 16309215443) (lf 16309215443)) (node (lf 139104127393965) (lf 1130533259983028262) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12819095703) (lf 3473789) (lf 9076770951952484466724) (lf 12819095703)) (node (lf 1400987) (lf 17047249022) (lf 1400987) (lf 1400987)) (node (lf 778315) (lf 117659958689846) (lf 778315) (lf 778315)) (node (lf 68727329415221) (lf 138003205521488) (lf 68727329415221) (lf 68727329415221)))) (node (node (node (lf 10134610055) (lf 3195139) (lf 1062924286098538504) (lf 10134610055)) (node (lf 59926403915789) (lf 1008895937332641822) (lf 1062977062656868432) (lf 59926403915789)) (node (lf 118210990497927) (lf 918820091528314908) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990885) (lf 138553498501216) (lf 1990885) (lf 1990885))) (node (node (lf 9961448974183116652550) (lf 3457327) (lf 9076536752677232869390) (lf 9961448974183116652550)) (node (lf 1466419) (lf 1008905279020490804) (lf 1466419) (lf 1466419)) (node (lf 100344237589254090412032012) (lf 1008918473160097832) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13282160193960348811304) (lf 138000521658388) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 819742003734659206) (lf 3473761) (lf 1062931982679932950) (lf 819742003734659206)) (node (lf 105015642742935) (lf 13690830915) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232775720983) (lf 8265060175009817395246) (lf 52232775720983) (lf 52232775720983)) (node (lf 13503584176538450182190) (lf 118759067967576) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 352291) (lf 94568939094032) (lf 891813893100847160) (lf 352291)) (node (lf 12685058205) (lf 327696) (lf 12685058205) (lf 12685058205)) (node (lf 1728667) (lf 138546787287104) (lf 1728667) (lf 1728667)) (node (lf 138554908639412) (lf 1130538761970434152) (lf 138554908639412) (lf 138554908639412)))))) (node (node (node (node (node (lf 548869) (lf 69826975162455) (lf 1108015258960576620) (lf 548869)) (node (lf 1466531) (lf 10939269136) (lf 1071957878195994680) (lf 1466531)) (node (lf 1135011022027194524) (lf 1135001672419213328) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 6510321749) (lf 15033172032) (lf 6510321749) (lf 6510321749))) (node (node (lf 13356032135) (lf 3416479) (lf 9076861008551869251592) (lf 13356032135)) (node (lf 11068532865973856010252) (lf 10603749406) (lf 9076870070726705397868) (lf 11068532865973856010252)) (node (lf 1646665) (lf 10469670940) (lf 1646665) (lf 1646665)) (node (lf 1892547) (lf 139654889193596) (lf 1892547) (lf 1892547))) (node (node (lf 11745222795) (lf 3359031) (lf 96766553358350) (lf 11745222795)) (node (lf 12148170899) (lf 13087703092) (lf 12148170899) (lf 12148170899)) (node (lf 130305886871749) (lf 131948912214056) (lf 130305886871749) (lf 130305886871749)) (node (lf 131957033582820) (lf 137998642053140) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 7896026205551422750854) (lf 3195235) (lf 7231871364596804927524) (lf 7896026205551422750854)) (node (lf 9076653869361651925142) (lf 117653516222531) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426780905495) (lf 11677630510) (lf 65426780905495) (lf 65426780905495)) (node (lf 17114734831) (lf 138004548419692) (lf 17114734831) (lf 17114734831)))) (node (node (node (lf 1204363) (lf 1112522164304265398) (lf 7969660047360073564168) (lf 1204363)) (node (lf 30239724199943) (lf 1335312) (lf 1108015262517346412) (lf 30239724199943)) (node (lf 17114325167) (lf 524304) (lf 17114325167) (lf 17114325167)) (node (lf 1135030266232406172) (lf 1144024264971288648) (lf 1135030266232406172) (lf 1135030266232406172))) (node (node (lf 13422895236) (lf 3375377) (lf 7969732107153134878732) (lf 13422895236)) (node (lf 130304812884109) (lf 123158389325864) (lf 130304812884109) (lf 130304812884109)) (node (lf 57729259970569) (lf 100066161770526) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315693605) (lf 1130511267736879112) (lf 7315693605) (lf 7315693605))) (node (node (lf 1543675923) (lf 3178821) (lf 7969732111551181389844) (lf 1543675923)) (node (lf 101716973740181) (lf 112155286855744) (lf 101716973740181) (lf 101716973740181)) (node (lf 14966907023) (lf 9297969755648862617644) (lf 14966907023) (lf 14966907023)) (node (lf 68726792478797) (lf 747687708499165220) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 237595) (lf 3244399) (lf 7231952429390097743908) (lf 237595)) (node (lf 12416630964) (lf 1008923975214694486) (lf 12416630964) (lf 12416630964)) (node (lf 9076798002144061571270) (lf 1135006070465888308) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1657386792662171728) (lf 891820488761327684) (lf 1657386792662171728) (lf 1657386792662171728)))) (node (node (node (lf 4630814725) (lf 16980549869) (lf 8560036922513145774088) (lf 4630814725)) (node (lf 31338833174565) (lf 900805692213452828) (lf 8560262128882793775160) (lf 31338833174565)) (node (lf 1728707) (lf 139646433132560) (lf 1728707) (lf 1728707)) (node (lf 17114587295) (lf 1135019264605585484) (lf 17114587295) (lf 17114587295))) (node (node (lf 42333143965709) (lf 3522845) (lf 8560117989505461846028) (lf 42333143965709)) (node (lf 97318524510351) (lf 1008913530458210348) (lf 97318524510351) (lf 97318524510351)) (node (lf 1044953874296258756) (lf 900814488306286632) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7449944167) (lf 1130494775330652172) (lf 7449944167) (lf 7449944167))) (node (node (lf 5704687637) (lf 3539273) (lf 8707908119275567382548) (lf 5704687637)) (node (lf 9002839869819446395028) (lf 138546787147840) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53331750363153) (lf 963864884029325356) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104127639725) (lf 1130537657895387172) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 12684861581) (lf 3252619) (lf 8560181053094384680996) (lf 12684861581)) (node (lf 1548467) (lf 1144037461594194016) (lf 1548467) (lf 1548467)) (node (lf 123709622509769) (lf 12214337590) (lf 123709622509769) (lf 123709622509769)) (node (lf 7852679219) (lf 972886377069330459) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 4764803079) (lf 17114833121) (lf 7305793433487435923464) (lf 4764803079)) (node (lf 7181017131) (lf 783715955963707422) (lf 9076861041537218084932) (lf 7181017131)) (node (lf 1026930679425286276) (lf 7895990175650529263644) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 942181) (lf 1144046255204073556) (lf 942181) (lf 942181))) (node (node (lf 918828891447050372) (lf 3260711) (lf 6125057700878335901710) (lf 918828891447050372)) (node (lf 8781505959783715651750) (lf 11677491246) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535388921869) (lf 123151745286184) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040911015) (lf 1130493675953225742) (lf 16040911015) (lf 16040911015))) (node (node (lf 5838921751) (lf 3539287) (lf 96767090229270) (lf 5838921751)) (node (lf 101717107957911) (lf 1135017070347386952) (lf 101717107957911) (lf 101717107957911)) (node (lf 64327403610181) (lf 100067235512366) (lf 64327403610181) (lf 64327403610181)) (node (lf 9298226494919463764140) (lf 101166882185272) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 8191210140077751713934) (lf 3408255) (lf 972874287676063782) (lf 8191210140077751713934)) (node (lf 4362575925) (lf 783712100156669968) (lf 4362575925) (lf 4362575925)) (node (lf 1827037) (lf 138550679928886) (lf 1827037) (lf 1827037)) (node (lf 13724936101522781798452) (lf 138005084799056) (lf 13724936101522781798452) (lf 13724936101522781798452))))) (node (node (node (node (lf 548875) (lf 13798700558169410289718) (lf 792710509358055432) (lf 548875)) (node (lf 88255274414891845003001860) (lf 112161125400592) (lf 972885283463430212) (lf 88255274414891845003001860)) (node (lf 4362592287) (lf 11677319184) (lf 4362592287) (lf 4362592287)) (node (lf 6241820749) (lf 1144046255204073536) (lf 6241820749) (lf 6241820749))) (node (node (lf 2751537159) (lf 3547567) (lf 7969633027961332547596) (lf 2751537159)) (node (lf 95119232770189) (lf 1144003926154002462) (lf 95119232770189) (lf 95119232770189)) (node (lf 40136939708425) (lf 123155772080156) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925283) (lf 1130480481410842632) (lf 1925283) (lf 1925283))) (node (node (lf 11745353871) (lf 3391803) (lf 972855590743834638) (lf 11745353871)) (node (lf 16308920467) (lf 918834390481076278) (lf 16308920467) (lf 16308920467)) (node (lf 121509793800333) (lf 1144031961552699432) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449976939) (lf 1130537656821645332) (lf 7449976939) (lf 7449976939))) (node (node (lf 3825393673) (lf 3342691) (lf 8560036937906308562980) (lf 3825393673)) (node (lf 1515577) (lf 131948912214083) (lf 1515577) (lf 1515577)) (node (lf 119311441748167) (lf 8855401021365870575662) (lf 119311441748167) (lf 119311441748167)) (node (lf 140203773485231) (lf 135251742646390) (lf 140203773485231) (lf 140203773485231)))) (node (node (node (lf 1597587) (lf 1024123) (lf 675614716265152520) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 138546787147792) (lf 8560172056890246201400) (lf 88859811084653856798556166)) (node (lf 1441187619047702584) (lf 109956800512016) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6510338079) (lf 8855446071655795523656) (lf 6510338079) (lf 6510338079))) (node (node (lf 9597722763) (lf 3490065) (lf 9002749775282748817420) (lf 9597722763)) (node (lf 8707709976289488486540) (lf 783720904101576748) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57730333745161) (lf 7896125284738862252062) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906709733) (lf 137997836746760) (lf 15906709733) (lf 15906709733))) (node (node (lf 12013707411) (lf 3293509) (lf 9076536755975767752724) (lf 12013707411)) (node (lf 134702322573461) (lf 117658683621440) (lf 134702322573461) (lf 134702322573461)) (node (lf 122059348295822) (lf 94563637657644) (lf 122059348295822) (lf 122059348295822)) (node (lf 62129722466349) (lf 1130504672546062372) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1286299) (lf 3375473) (lf 8560118002699601379364) (lf 1286299)) (node (lf 516157) (lf 14362632278) (lf 516157) (lf 516157)) (node (lf 9076798002144061472918) (lf 8265060178308352278580) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16175194349) (lf 138001863278660) (lf 16175194349) (lf 16175194349)))) (node (node (node (lf 13221568645) (lf 9335178535360133824700) (lf 972874285662797832) (lf 13221568645)) (node (lf 57728185999399) (lf 85767544659996) (lf 9003056044246666379320) (lf 57728185999399)) (node (lf 46734412128261) (lf 1144046255204073488) (lf 46734412128261) (lf 46734412128261)) (node (lf 12986944728738600517712) (lf 123158993305676) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 81000833945388945089052676) (lf 3473695) (lf 7969885229540465754124) (lf 81000833945388945089052676)) (node (lf 131403519221927) (lf 1135001675037114412) (lf 131403519221927) (lf 131403519221927)) (node (lf 1044953874296258696) (lf 11543085096) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7986864231) (lf 828739305504964620) (lf 7986864231) (lf 7986864231))) (node (node (lf 99516339626117) (lf 3490125) (lf 6789140491931134230550) (lf 99516339626117)) (node (lf 31339772698647) (lf 139651063988288) (lf 31339772698647) (lf 31339772698647)) (node (lf 12396644407632368042000) (lf 8855401020266358947884) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 132507057823917) (lf 1130504672680280102) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 8117414155484147122316) (lf 3449251) (lf 1062939679261327396) (lf 8117414155484147122316)) (node (lf 1564851) (lf 1135039060579942512) (lf 1564851) (lf 1564851)) (node (lf 14564376776) (lf 9371846809433940754486) (lf 14564376776) (lf 14564376776)) (node (lf 16443662515) (lf 1130533262130511942) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 2617434119) (lf 17047716080) (lf 8707745983091911983112) (lf 2617434119)) (node (lf 11611234443) (lf 900827138461597726) (lf 8560262136579375169606) (lf 11611234443)) (node (lf 12027664485213765386246) (lf 98966515908636) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 843843) (lf 123159664394326) (lf 843843) (lf 843843))) (node (node (lf 1171471) (lf 3457321) (lf 7305649321597894688782) (lf 1171471)) (node (lf 8781505959233624260750) (lf 1144009973803499566) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928820162629) (lf 1008916274136809512) (lf 59928820162629) (lf 59928820162629)) (node (lf 9076870068535266164902) (lf 137998239399950) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 100615985488019) (lf 3391835) (lf 7305739397988488773654) (lf 100615985488019)) (node (lf 135802505339063) (lf 112163272949836) (lf 135802505339063) (lf 135802505339063)) (node (lf 102762974726248130400632900) (lf 1080959575597252654) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856897071) (lf 138001864065092) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 15033680028) (lf 3539327) (lf 8560118003799113007142) (lf 15033680028)) (node (lf 4094074925) (lf 94560953106448) (lf 4094074925) (lf 4094074925)) (node (lf 1810587) (lf 1144024264971190336) (lf 1810587) (lf 1810587)) (node (lf 139104664576181) (lf 1130533263338471512) (lf 139104664576181) (lf 139104664576181))))) (node (node (node (node (lf 1138821) (lf 135805995245751) (lf 7969624018563054534664) (lf 1138821)) (node (lf 125906229436549) (lf 13086916624) (lf 118759067680848) (lf 125906229436549)) (node (lf 8523341879) (lf 12080021520) (lf 8523341879) (lf 8523341879)) (node (lf 6241755165) (lf 918844280784126024) (lf 6241755165) (lf 6241755165))) (node (node (lf 4899086345) (lf 3326217) (lf 6789077436038792790028) (lf 4899086345)) (node (lf 97318390243469) (lf 10939269160) (lf 97318390243469) (lf 97318390243469)) (node (lf 57730333745223) (lf 900806791724859422) (lf 57730333745223) (lf 57730333745223)) (node (lf 8929278100447367282850) (lf 738675560167014408) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 44531361898505) (lf 3350935) (lf 6789077440436839301140) (lf 44531361898505)) (node (lf 64324987412517) (lf 12215148598) (lf 64324987412517) (lf 64324987412517)) (node (lf 1062962225558880396) (lf 16912449576) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 15906726059) (lf 882787994900324374) (lf 15906726059) (lf 15906726059))) (node (node (lf 5972860937) (lf 3260777) (lf 891809494249029668) (lf 5972860937)) (node (lf 35737953558569) (lf 688195) (lf 35737953558569) (lf 35737953558569)) (node (lf 135804250415303) (lf 131953073193006) (lf 135804250415303) (lf 135804250415303)) (node (lf 16040911023) (lf 138001057972280) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 1409359877) (lf 2056435) (lf 6789140484234552836104) (lf 1409359877)) (node (lf 127005875364007) (lf 878288799225069596) (lf 7969885253729721565240) (lf 127005875364007)) (node (lf 175926223011896) (lf 112155823800336) (lf 175926223011896) (lf 175926223011896)) (node (lf 15101321431) (lf 9298239987019668127816) (lf 15101321431) (lf 15101321431))) (node (node (lf 13624270987) (lf 3277079) (lf 8707610877302113878028) (lf 13624270987)) (node (lf 25841409253391) (lf 107213926957100) (lf 25841409253391) (lf 25841409253391)) (node (lf 110514274869385) (lf 10603888670) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443613413) (lf 1044920334828765192) (lf 16443613413) (lf 16443613413))) (node (node (lf 14161436819) (lf 3227975) (lf 1098975076034707476) (lf 14161436819)) (node (lf 101716973625493) (lf 131952334995520) (lf 101716973625493) (lf 101716973625493)) (node (lf 1071978770662473870) (lf 1135001672419377196) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 68726792233005) (lf 1130512369127571492) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1286173) (lf 3482023) (lf 882795692287361060) (lf 1286173)) (node (lf 1007677) (lf 1144031964036055126) (lf 1007677) (lf 1007677)) (node (lf 5973401685) (lf 117659824472116) (lf 5973401685) (lf 5973401685)) (node (lf 16175194289) (lf 1130522266879852612) (lf 16175194289) (lf 16175194289)))) (node (node (node (lf 11074183301) (lf 14093884496544902529086) (lf 7231952413996934955016) (lf 11074183301)) (node (lf 57727112224777) (lf 13087506460) (lf 891820483728162884) (lf 57727112224777)) (node (lf 97926681079912863791333380) (lf 86871887822876) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401323098192) (lf 139651667968076) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 112710479093899) (lf 3195173) (lf 8707836057283482812428) (lf 112710479093899)) (node (lf 96218744414351) (lf 95668450885678) (lf 96218744414351) (lf 96218744414351)) (node (lf 1679563) (lf 98961684070440) (lf 1679563) (lf 1679563)) (node (lf 7986798631) (lf 1130512367516958732) (lf 7986798631) (lf 7986798631))) (node (node (lf 98966046916740) (lf 3244369) (lf 7969732112650693017622) (lf 98966046916740)) (node (lf 65425170161703) (lf 109964249694280) (lf 65425170161703) (lf 65425170161703)) (node (lf 1728595) (lf 123156845821996) (lf 1728595) (lf 1728595)) (node (lf 139104127590605) (lf 1130522264866586662) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10551960982613777399830) (lf 3391869) (lf 8560262117887677497380) (lf 10551960982613777399830)) (node (lf 1466539) (lf 16913031292) (lf 1466539) (lf 1466539)) (node (lf 761931) (lf 1008906378532257846) (lf 761931) (lf 761931)) (node (lf 9224480056519836713138) (lf 118753162035227) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 10134560903) (lf 16913400032) (lf 8707754990291166740488) (lf 10134560903)) (node (lf 8633859947400709554314) (lf 86867056287774) (lf 1062968266563715152) (lf 8633859947400709554314)) (node (lf 15503794375) (lf 7527172387765978988572) (lf 15503794375) (lf 15503794375)) (node (lf 106994141370981130044981282) (lf 138552827412566) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 25839664226311) (lf 3457325) (lf 8707601871202370748430) (lf 25839664226311)) (node (lf 131953275027628) (lf 98966985932852) (lf 131953275027628) (lf 131953275027628)) (node (lf 59929625468997) (lf 1144024264971190312) (lf 59929625468997) (lf 59929625468997)) (node (lf 13282160193960349040680) (lf 1130493676355878932) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 118208171532423) (lf 3375457) (lf 8707691947592964833302) (lf 118208171532423)) (node (lf 100617327796375) (lf 1008918479804039244) (lf 100617327796375) (lf 100617327796375)) (node (lf 1761367) (lf 109962840309806) (lf 1761367) (lf 1761367)) (node (lf 13503584177088541573222) (lf 16845766736) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1335331) (lf 89620801110032) (lf 8560262118987189125158) (lf 1335331)) (node (lf 8389107757) (lf 112155286634512) (lf 8389107757) (lf 8389107757)) (node (lf 1826971) (lf 1144026463994478656) (lf 1826971) (lf 1826971)) (node (lf 138554908754100) (lf 1130533264412213352) (lf 138554908754100) (lf 138554908754100))))) (node (node (node (node (lf 1138823) (lf 135805189939383) (lf 5534689829625983565832) (lf 1138823)) (node (lf 1026919682161262724) (lf 123151745310736) (lf 1044953872617767000) (lf 1026919682161262724)) (node (lf 12819292335) (lf 112155286831120) (lf 12819292335) (lf 12819292335)) (node (lf 15101304989) (lf 9298077857433082495048) (lf 15101304989) (lf 15101304989))) (node (node (lf 109960357789828) (lf 3326221) (lf 6789140486433576091660) (lf 109960357789828)) (node (lf 130304007577741) (lf 112161125400616) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729796874309) (lf 7895990176750040891422) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258181) (lf 96767426232328) (lf 7047258181) (lf 7047258181))) (node (node (lf 1225023080250851340) (lf 3473729) (lf 792723704303091732) (lf 1225023080250851340)) (node (lf 64324987297813) (lf 1144014371850010678) (lf 64324987297813) (lf 64324987297813)) (node (lf 16040681671) (lf 7895990184446622285868) (lf 16040681671) (lf 16040681671)) (node (lf 9224444023324234301610) (lf 1130522263792844822) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1261056275651919880) (lf 3195245) (lf 1062946280089419812) (lf 1261056275651919880)) (node (lf 4362543157) (lf 138551552344148) (lf 4362543157) (lf 4362543157)) (node (lf 118211661586583) (lf 8264961099116549947444) (lf 118211661586583) (lf 118211661586583)) (node (lf 62129856946281) (lf 1130534360702631992) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 2483134469) (lf 14020088513050675347516) (lf 792724803009429512) (lf 2483134469)) (node (lf 1035927981531652258) (lf 878297595318222876) (lf 1044936275599687736) (lf 1035927981531652258)) (node (lf 680003) (lf 117653516222480) (lf 680003) (lf 680003)) (node (lf 17114587351) (lf 963882476215369804) (lf 17114587351) (lf 17114587351))) (node (node (lf 42332338626571) (lf 3391773) (lf 7231952416195958210572) (lf 42332338626571)) (node (lf 11142112669538808283150) (lf 94563637682220) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 128107668906181) (lf 123155906297886) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443547813) (lf 1130537656016338952) (lf 16443547813) (lf 16443547813))) (node (node (lf 5704425491) (lf 3375433) (lf 7969876226739257507860) (lf 5704425491)) (node (lf 134702322458773) (lf 548928) (lf 134702322458773) (lf 134702322458773)) (node (lf 62128917192781) (lf 7896125292435443646508) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104396091627) (lf 1044925283906158628) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10478164998020038606860) (lf 3277173) (lf 8781532974780047196196) (lf 10478164998020038606860)) (node (lf 1007679) (lf 15033172035) (lf 1007679) (lf 1007679)) (node (lf 6510288981) (lf 138550545711156) (lf 6510288981) (lf 6510288981)) (node (lf 16175145137) (lf 1130537660042870852) (lf 16175145137) (lf 16175145137)))) (node (node (node (lf 1105927) (lf 17114718431) (lf 8560117987306438590472) (lf 1105927)) (node (lf 10920940896786378424328) (lf 1144000075715338268) (lf 1044942872669454404) (lf 10920940896786378424328)) (node (lf 125907571875973) (lf 10469310492) (lf 125907571875973) (lf 125907571875973)) (node (lf 1843421) (lf 1135024762163740756) (lf 1843421) (lf 1843421))) (node (node (lf 112711552835717) (lf 3326245) (lf 9076870017950147264524) (lf 112711552835717)) (node (lf 131404458746023) (lf 918841538044854318) (lf 131404458746023) (lf 131404458746023)) (node (lf 1663115) (lf 12214255656) (lf 1663115) (lf 1663115)) (node (lf 15638257863) (lf 1130533258238197772) (lf 15638257863) (lf 15638257863))) (node (node (lf 5838659603) (lf 3359063) (lf 9076536757075279380502) (lf 5838659603)) (node (lf 93696104730989123407855638) (lf 13423108168) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430134419) (lf 139649520484396) (lf 14430134419) (lf 14430134419)) (node (lf 9298240007368016167116) (lf 1130534359494672422) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14966579351) (lf 3506557) (lf 9076861023945032040484) (lf 14966579351)) (node (lf 2056363) (lf 1144052854756982908) (lf 2056363) (lf 2056363)) (node (lf 1007711) (lf 123157516910646) (lf 1007711) (lf 1007711)) (node (lf 64329148440629) (lf 127553751547984) (lf 64329148440629) (lf 64329148440629)))) (node (node (node (lf 11208351879) (lf 3219847) (lf 1071931485487497224) (lf 11208351879)) (node (lf 11068316684945203691532) (lf 1080953531370700830) (lf 1108015258624950352) (lf 11068316684945203691532)) (node (lf 15503909063) (lf 7896125283639350624284) (lf 15503909063) (lf 15503909063)) (node (lf 1876163) (lf 139653010145376) (lf 1876163) (lf 1876163))) (node (node (lf 9961448981879765196810) (lf 3506479) (lf 792724803412082702) (lf 9961448981879765196810)) (node (lf 3691421747) (lf 1008913530995081268) (lf 3691421747) (lf 3691421747)) (node (lf 100344827885064449117683724) (lf 1080976068271767592) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13282160193960214593576) (lf 1130504671472320532) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 963857191810515078) (lf 3490145) (lf 8707908120375079010326) (lf 963857191810515078)) (node (lf 135802505322663) (lf 13691805772) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426915254343) (lf 112161863598126) (lf 65426915254343) (lf 65426915254343)) (node (lf 16175194347) (lf 138003206242392) (lf 16175194347) (lf 16175194347))) (node (node (lf 417827) (lf 107213926793232) (lf 101166881570872) (lf 417827)) (node (lf 16980091061) (lf 139646432772112) (lf 16980091061) (lf 16980091061)) (node (lf 2056395) (lf 139646433132608) (lf 2056395) (lf 2056395)) (node (lf 2023543) (lf 1130534364192292972) (lf 2023543) (lf 2023543)))))))
set_option maxRecDepth 524288 in
private def p40453 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4dea2d6c5ad0be216baa0bc7cb0d7a1a5aa0ac56908b1504e2e984750b994ad622092b4a76301440e093b0a8230d649f8540f922e266c37b540d82da07440f5540b807200d485254098daa161c239540783be4f421c5c97511290e261c483cf0715501602493c0a8071ac4384536383f24d8aa00c7f306121da29f8c1fb27e14ffe02693fd80f6028a9fdc1fb06a2093c118938b0df94fe64e388a4a7ef166424253f5803200540be53f3802a05fa9f8c6cd00de08c29f7c9a9116d0d2e26280a4868f0d2c1e38346a5d718f423a85a69b4f021c9754d239a4e369c1fb8d229a4f0fb41f383e91a4d0616024809d003e039a0c0c185004206029f6c39d27c94fae364869d0f8a1bd44c889d1138620329f4c20100a608629f3c40f0c5e4d529f2c3a31b491ff626b852e8fef04b40a847698ffa19f43fb47658ed219ec3b253e3905e1854064935b0e6e0a149f0c9dd11ef26dc47b53df8a6a14b405b811091f3249447c53dd8d961bea9edc9d112664e8a9ecc26305854f5e05780e2a7ab107c1c153d38d2600c29e8c12d02fd4f3e33c867b0f354f3648b899aa7971ae496e53c993a224cc9d0420d83f200fc13e820ca78f1f2c9dc53c5825a055a9e1c0af02214f0605780e6a77f20d4419887090531f2c3fc4825904a1a1441453bd840609163758244922b0f0c4928914a7770d7c4f4890b939e242a9dcc6e310ba208a9dbc4410d8211a29dac2ab056609bc07253b3904620841c085a8a76302bc07253af836a06bc07249bb93a626ea9d6c32702a14eae102826f00614ea642e879aa70f019c9c353a786a208c29d2c0230d2d4e8e36c93a1887611c29cfc2d310c21e6a9cec43b00e611ca46dc8db137f26a44df539b860a0f8a9ccc34907594e5e02c8152a72b080c3738696a72726144485391826a16442b1538f8dce01e412048d78136235c9c6c9d311254e2e4c28990a7134dc44a95387887611c404d893313a222429c2c4ad09263aaa9c1cfa106323c3a9c0c56f13b625764e7895ca55b20bc956537f8f320444297537d888213049bdc04f08cd4de634b88370fa2180a9bbc6db0e0d4dd61e1891913ca24324ebc40d085d221e4eb888712f219429b9c43908ad11b621d846ca6e32744499536f86a233729b6c1f904194dae03b809e907f20bc1f9883ea6cb20dc9b2536988721a7c24f8456a6cf0a341f153658f9a180a9b1c3190d42010c10753618d3e128c37d535f84da02d408840ed825a054a074c0e9002e03b29aad3550ca14d760d4841502c2075a995c40d26554d6e1fb873710854d661f6860b0c564d5e3299355886614164bf8981124113fe27f85d70a094d4e30a872b25594d462c6934f911223329a6c1a70ca215ac0de415582aa00640ac40a78402013435f8339043d0296053801501494d2e02c846290ff004c43f887ca693194c42d9347a53e25da9a2c9cf11754d0e2138862a6831acc230533f8d42083299ec20306e2090a99dc59709094ce610186e104814cde40786670df54cd60ed817f026a14842938603266707cc30f81eaa6630c341f1532f860a0e12996c62303e14c9e0ed932702214cae1f68432a65301640ab5327804e05fa992d28f19064c8e0648c64a64304b40c14863906a218a98fc4410402016c018531d8d721434234531ba62e1bea98cc77b1322268e4e889a29107220c4e05317a61e264a98ac6c100b61192989c975125d4c460ed817d004e0442987c9d311ad4c3618983a6a61704bc1f1530980ae237e19f8156910b221446f40b9836a02e2983c2cb058a0f8a4b5c9a912d54c1630d92f589ae1452464d2f511914c0e3b582eaa60320d412286e70dd6218a97fc6eb04854bf61018244a5f704cc0be52f9825a05f297bc10f05d54bd64f28976a5e709b417552f184061bb4122489d938e22724d0c9c713414bbe3e587f2a5db274c49452eb8dda090a974c9a1138e24aa4afc9e512bd4b9e45f897891eb276447a4965930225924b1c8651c2122264448962a5cb24bc4ba88dc92d324a44e98968a53719dc94d8926a5c7002c000869f08ae4b8637d92df9252274c4c9499d8cee4a6c4ce52dd8e261d824d7c9af0f4d241648289cf13b5278e13682e68e1b19e4411470b8e1619e438648c5918a277a4dac6e3104526be4f189e5135d222e44589b4a58b0fd496252db871a4b661eb82eea5af081410383e2a5ab09b415752d389b6180a968c83308061d7442752b7905e4ada95cc40b25714b3e44588ad023d4b3648d88bf93b222fa457d2bd085d223644688aea5970c8c48d890393b2240a964c445088e180a963c5590b194aae95587aaa58b18643968842a5870c14960c26d07f60f8a95fc1a70c3206f295ed2a912354aee2b18602a5730bfc1af52b78c32210295ac6bd08cd4ace46a898593a22382491c9ef085e223e447892290f721ec4c2867691fb26dc47e52b1858626bc47dc9e511f54abe0968030a55b1e9c42192ab93624aa64ec89d6a54f06a4207843303b24a9648c92a393ca2322950c9ed11a32604468529f93ca278a94ec3fb05554a6e4e88984a53310cc94bc9e313ca246294ac40d25270fac0d38433018a24840df88c5911a2312948c8bf13b222a2947d28f1a86031c602528f818a032c61d4437886e0ebc21a465789b2144a32ac6570baa1952946c399081610d2945c4dd0a59) (ReplayFast.packedGroup 6 0x19a43318897112a245c4ba893d11d211cca3985770b0226b48c545cf80ce521425f809b112e245c49e84730aee173a075d1cd105203ac35789c10dbe52624e0c0eb138247548e180670daa527c34186e1231609348d591990f76270ca60d1cb28da24ec4ba88e9075607ec1a6936784660ad417c49c3a33209348d583ab0f761c2c25f91b7290a07ec8ea86d500ce10ec3578f3b1e720d344e182b5083e08cc47188eb13a6245c494893d08ae502427091550ec60d9c14e9366930f274c4c38676a97b1d7c3b1884d26cd51de36a843b2812161c49d881127b725d44e549c39e763ce417a83ad053a0a3418283e30846198443a49c18d5e1b74a4c4883910624ba406c9d1138503ae07586df239e52f48e594c5236e00eca6091d528ee462c032824d2356466440693db0e0e1ac48e987c50ace5074497897513824c343f5480da3aa1b5c0fd843923960d343df87070cf61ac48e987c5283a24bc4ba898d11d2272c33b8233101a1c3c15a88510f364742a3bc0eb297a472c36f819b28ed53068e594c123160934a64d1ab03224554a63c3750755530636f82032982090aa62c6df096a530e3598708a983472c1b99470a97f50748e954bd81d652ee25c870b27b71efc8cc40eba386019c8e7949b235603ac8c5919927b60eac8e786db23a21c3c36e91d50cf21a1436c81fb08760d349d189351276274c4ba899f130e23a433b82330f8a0ad48e987f310760be4179879d04f21ceaa5cc33b0ff14f6e8e780eb2316466436c93db23960eac033834d0322065c8aa912506ea47541d6946d0afe0cec49d91d312ea1f144e5880ea7b70eac8e7948501d6462c03394b5292a19fc340867b0d661ac48db93db23aa474c3e2918b0db207ec21d91cf08ae116427c856d214a4494a5d86772972261aa5dd1cf1e763ce438791d10f6a01449cf83ad060a0ccc1c683e3025a02c401854b993a652de49a93a2a96b5214033843b1e763ce41ba836906de45540c49125075a0ccc1f194b3214a525435991b709f2115c9edd3db124d52ce02881c101620a2c07140eb80ce10ec10186e1267a090c120915506e60dac8ea9409126a274c49480eb296306448e540eb887652140c4912501d646dca57c6b3290503ae79d8f3908ae138427c90a500a207040ac81532586009c075549ba386019c21d808b049a462c8cc82030dc20904a3582cd056a4744878870f0da211c449d893712ea271c4d588a50ef604043ce81d10e0e1c2c35984c90cc207ca414d1cd1052526ca56c7b90dbe52ae3578706a95307ec03293a78dae4e9aa53c8470ed152961b98242a94310e401d8458a93b1abca4e549ba39a52848c591c3293652148e594238322508c8aa54a3a90a4deaa50d1cd0dc220a4a4fc6af293152763dc8704a9071104a41549b8db24e1aa4cc7b90e0d507ea0f875ea92f1f2ca1ac8470fe526b6413838122a920a68e691cf286a26b48e5949923160194a4b91ab293a224c4e98929293633cc25a91b7087200ec22c8457283a15a441484f923a644948ea90a506760d6402893c522a920a621c8828a93b110c04d8033007646dc25a86b308cd526e03281fb112622544e98975125223a4118866f0dae1b4c8ea91d1293612d48db882980761164a0e85691052474c19d9124a93746643da870aa933473c4d691cb0dbe5264a3bd477235552668e79497935a4deaa43c27507c54e369c68928a8f700eca0e4829807650748e986b1105126b636f8443097212142cc859722aa47540319487112e225448b8975135a23a4a3d918b03f61b5c1ac8230a8f71b7c22184b9090a165c8ea820304821c2c15a879d0f16474438786cf0ef550d68e691c3286a51ec8e6548380b2520aa4ac7bf0e0d524e0fd86d904615236370933ca8f75214a3d91d50daa4e1aa3dd47b23165226a449155291a0dcc0c791aaa92352149c3548f93b225e4327548d8dc2522e1018242a9131b841018381048551ee033948528f6026aa43c09b290b00cc01d91b708821acca41c4bf08cd520601b9386a8e710ec0fd86d9046211cc1a68577104d50d68e59475238651cc8c5806728f650d2a27d1c30db207ec8e5806723aa51b449d893312ea274447488910462026c1ac81970066513ca05547f90ba1b640fd843b2772209434585770f3611cc15a947d92765114117547b912e51e648b893d274551ce8e586e128e651de99e947583224552a39d1cb28e3066c8d5546f83820144076546d88761b542bf8472a8d70b3c99c5469a332519e1678240a8cb07ec3ce82f9056a08cca31c34d0755503ea0788eaa8c30624892545f8b365132a2ec0150042054aa2dc6610b990a6e14d828b07c5516633085d2a8af19842e85455832e4492a29d2ed1269514626585d2a89f455489281c101d951360c79154a897005401094498676055aa23c021284151164ba88e8a85f24eca1786f4a8874f24493544192ea23a44cc8233287f1bd4a1ec2b50f3a0be2a1dc6e310ba4ee4a1cc68b0f3550de14f851101cd50d6a11809a8b2b1a6c37d45918b2a16443015433935a1deaa18d4290df550be4ba8998a85b1beca15d3a128534dc44c8542783ba0f8aa12c37523a9508e01b9125025a502c01994218382054aa0fc68b0fe5507621c86a90ace1162a0dc8972833245c49e93a0a6f7066c8e5446f887611ba2d7c443096e)) (q (ReplayFast.packedGroup 6 0xbe221ac5b32332473415d82bd23a21ed433087a9086a1954702544d8db207ec21d912529da08cc47188eb13a6245c494893d1386474436d87b50e0e1a6435991b7289a1162a76c2b5057a474436d87b50e0e0bd4358947787f60d223bed1cb238651b44e191d523a21b743da877ca6cf40e48aa88e1031244949bd80892386462c36c81fb0876017c8cc83ad07560c9c1a6947708e624ec4ba88e926cd51de47083ab075a470c79d8f390b0e47541b79476a9a307ec1a694830466524615a82f2a8ef524408482c703d60ff41f1544f8f962082a26c6b30d62513c8db537ba072020c8aa937b29615096a6889c2a6f7020c8aa88e12386017c00a802103124494a2583ab23a63cec1a6837323aa1f14a3b885102a607140e1866110ea21c43dc884e91c323848d5807722aa0d2ca1248e1a356470c81c88e126f522e648b88b891c346ac02f8015289a020c03e918b21e2065489288e1022651bc85248e18db209340fd94850136238444a91d512ea166c474949301da17341a681e9030153ae35787130f5a1d8aa74c6632741539e1ff834090230d3ca4940eba39a03ac81c881129cb12f405254e38406369aa70c04b013d535605594d4a9b7199c40754258326472a408d1c3087603ac81c91cd29b653848aa948d231601cc36c80a5098a130c8e591b7013a0064019804b284a44942398569126a24ec4e989751252272ca0e845923a6199c35291cf07560d341ba91d5102221443dc87f6a9c3029426294dfa39653660c694d8a84b15dc2bf9425030553762208466a9b746ac05284c523960664a6cd12529af012c04e54d5a9a251b2a69d3a129a303f4a5bd3f9126d526636e8706a8e717e42f985a6905324a44e98073296d19ae024809c8a1f012404f40eba39a03ac41486df0a1e1a643359198a8670d3c118541988820154a3953db8cd2199c331858728120d4c49d93db101d20a68e188292396066ca0c4829905250668d59199012a019c28786630cca0eac1a69433214a52648c59419292550ce1d683ab060a0d340338f3b1e725334892818922aa0dc41b6918b0536524c17982fb11d60ad43ce87b5122e50cc8e84829812a063c0ca9155224a04b4a3790a502265264878918b03b620a40bf859b23a9533e19983aca99b52cc0e081eb075a0eac21094cb86660c9c1f154c989ae14ca9d3c1fb274d20a603283511052524aa60c70f0e7920a64758917127a20a294dc70f253552fe3da91d0a947070407254918f7e0be2a41c36906de0a6a3bec7070e161acc264450f812a02343be91c30a1e4754a48918b29464294a058113233243c4a60915527ee472ca4188e313a624a40cd819723564494a6283ad236e0ceca5f54838dae07ec1179483046153060c891cb296b12e4a1154a3a9221df48e1850f1e763ce48cc94a327ee472c0cd81972356449402881c1025a52cc1d583ad275a0db419983e2a94747548c5915506b206440c4818f239644948d584b9038233741d681eb08420c9c1c6549b838207aa9fbc6df08864fdaa48c77d23861b7c2219491267a46ac0cd91cb27ef12e49fb549982264664a1a90f0a9234554101877d23861b7c79d8f3923324ce41218189031e44948d58365075a0ccc9835435859a4ce23bec50f23aa019c3be94349053019c9d1477d8efa1abc370882923311df68e7850f23aa019c3be9435a31651e48aa81fb0daa50d4852811321e24e8c49d897511d2524c1179483869a0ad4988547988760d64a049493288b511449d543580ce520c8d583ab069a51e4a49477d8a1e475436a806708d6022c3709199267251ac15a943523a224ec387897513561df43bd88510f3a1c1c38586b310ea1984264450fa3321b7428786af105151ce28884648a1f51cca4891c28a13143c2848602a9234cec8e594c926764deaa44c1db030151cea44918b2922472c032819b235651cc1d554958c7a180aa48d4892316473c8cc86dd292246aca5a83aaa923063c0ca9155224a166ca4193d1214a076c08990f0a907063c0ca915528de4492a3cd47911d551ce36c843b069a0dd4a49915511d6160448b893d08e5513e2b691d2a677110c36e84b926755136a2691aaa86b51aca0dd1d113871b449d045cf8382014407240eba39a03ac34c91990b9e1b7c335d4c50e0e46dc3dd86a5239d173ea0d91d50b9e270c8c59199049a46ac0328663238619aca4f87bb0d0a53048cc824d235619ac3dd870b0d3212fc8db86a9286a474aa0cd41911d519ae8ea80650cd6198c8e786a5236e513c8e5946d127625d4474946326cf1efc9b3544f897e508e3df870aa837466434c86dd2929270e2e786990dc21c1c38489c323564cf48aa941b236e1a943dc91cea83712fca5849c3833646648e587bb0972526c8e748e180ca0d4411888e113a22244a51809a9383141c30149ad80ce51b23fbc84710dd173e2e794ad0fed20a63dd870686ff0de41bf83e28fef470c3fb91cb00ce20a4a11809a9053198ca0d47f78cc652422e7d1cf0d4a46dca6291cf0d4a46dc22086a323a61a6479c91c30b9e1a1437086dd2316513c25f948308ce4d043f987f9224a015431083ff039e31e40a18e228b9f019c8e786a5236e1a8c8e986690cc6173c8e587f7112e245c49e946d23aa1f2c41447f78136066c0c881970066502c8d59155224a070419d87f69053) (q (ReplayFast.packedGroup 6 0x203c3e294b923a54f6e10182cd047a0be41a6879d101e199c37a48e7a07203ac19a82512316080c12c91ab2332239c618d3db22a9056607590392386126c19a82512316080c12c91ab233205641b88083047a506c49b89c7114a46640759039066a09448c58083040609648d58371047a0b3487882cb056a3cec79c8181030607440138019026604049838113214a0a6c0e380e282b303ac81c833504a2462c618807f21e20054010915511ce44948e1849b0d9610ec12c91ab23323cec79c944b23a61a74049809527e24754a0489351276274c4ba889b13321bd40ab815302b21e7419381b703824c1c17a90a504f202ac06653f186e60eaa618d155238603ac81c849b066a09648d582512316119c8ea858711ce449410191990de23cec79c80951862132c02c815927e208f41d28327260d4fc60759039066a09448c58f391e76466412c91ab11ce44948e1849b08ce47543788587012a30c4265805902b2265c37384410cf211a41b2836b046e0f8c9f88530a817057407d53f1816a04449b3c6452577135c29649978406090c1208365260d056619981c302b1239e0c4903888cf080ca524335a07203ac19a84a7236e110425791cb0936470c24391991e763ce49b380592696119c34c867d0d0219e435c86bd239e474c95d85770b2e16648ea91550d9251f43e2880f139226a4473899727e21bdc8c5879f010e519c8e852bba576172a9b3d03901d60cd425791cb0936470c2439367275b1664a2b5367a6ce40e24adc56f112b25e42cac9d912b50cd681c945523160194075945523161b34a058443275a15dc19a91cb2072544c892950d22aa167c2d285a3010a4754a7f834d25f251c48db88950b2951c60759361112b26644ba88952a155156a059471066a472ca3a9038a82b10e434f9414a8174eb42bb8335239640e407586f12386133c21d86cb00ce11cc49d89751332065c89293dd26c21a648db89c1888252122cac05901d63cec79c86fb0b2a1a648e78469263a27029d6c335239640e407594712a224eb48ea86c9281604b4a2a808529de4c848c5834d03f6019411888eb122e266ca7c545581d64eb48ea833523961bc48e184cf0afe38aaa05d039066a51548e553adaa2251c48cc90391e763ce41ba9513224a04b49908181003e005402f808500fa07748e190f12a0a502c0e093ad0536038aa89c3352396065c81c5511aa1a4552a87d2cd0859543619a91cb032240e2a7ac43b29e951c619a91cb28e240e2a84d3650c0604d42b154ed838207d26d3c64503e10cd68cc903901d63cec79c833528b615dc2c985970b3247548aa8063031e46aca3e94ff2316080c04386ed1b4e09041b2836b059a062498381e7224a070c0f5547d869a0d64a71918aa66f1b2499b546188721162a19d4cf224920460fd8230869707ec3669432866b40e48e18067069603ac365843b28b615dc239893313a2224449d8975133223a48cc8f3b1e725184a7691d31022462c0fd8231045e0d3415a83a7066a0ca433081f303b6077487883e3057a502c14591d10f6e0bdaa30d0392386019c1a580eb0d9610eca2d857708e624ec4ba899922aa53b48e983ad06765182a2fc3ff07c54f6e1b88083267a08f437382cd0a6120461b883aa88e307ec4e182bd28f90d2e81c806701d646ac1a5918b08e24554a2d859b0aee47541a894fe88e340e403380eb0d9610ec40888eb122e11c21a5d1ab2072019c07586cb08764664101834b0aee11cc49d893312ea27444cc89cb1122517c8ea93dd0cce4f6c4079155069a020c11e82cd032a43c4a849124a8bf40e41a5945f2355540e42e8820869746ac81c80670696020ca818917112e065489293d12a17076c8789509a8de502e852940b2a0f044c04d4471927a11c2122c08304060e04122541b859e506aa4bc6b7292d541644b89172a0724f407595018d964e82a7fc6cd03f608c44758917266f266c4e69336a8eb53bca3a54fd8cca1be2a7dc1c102a153e69b086fb236e1a748e9833b265153be10194eea9ef041c01854f58b0211ca95dc61b090a008426b8639257553c603294f10406462aa79c2030702369aa78c06500c6462c8aa94ef86e2369aa47d48f12b553b634e93dca97f1b2ca1554a58dd652929e6c897279a1be28e6c799268503ae8e680eb090e1c2c8cc87bf23994fde04293f6a977149c30154b1888602142d28484a90b016423353498c5a4d22a26c1b703d5267e4e9899e8a6b135c30145318a6217cc29a537d8d5215b43f5537b83a205fa450c9d11141269e4e389a6a6cf44940c491549c0b076c0bf490d809e027a470c48728b110d64f2890d07850d2e8aa91ab031e40e2075d1cd01d60d2c03d9039010a4554a5d94b0869703ac02f91cd238610ec470843500ee01e403a9155231643c436c91990696472c2c08473127625d447481fb07560d3411982b5057a52fc17c48bba6fa46da3bec3a5064e0ccc17c82d305920f8a21ad1cd01d6470c9bd918b0db240e4470805f26ce466421a91cb0efa065c49d912512ea272c1d683ab298e0cec1a691d523a615fc3e2880e886b473481c94850b6603ac470937b2316470c36c9367233201f4878815b03f60e3c02f8f3b1e720eb41d58305069a0db4a26813b066606841f188bb139e26cc48e897b086a08cc4758917127a270c8e887b50592) (ReplayFast.packedGroup 6 0x26044a7489f922e227a44bc917112d22064ba8880927725d449d494d936e25324a2c9b7128923be4db88ee915b26dc4564943939e250a476c9cf11d922ce4ec88b290f3276443c494b93b2252a480c9e5120104ae4f2812a920f2794483430393520c0a4b7c9a91391255e4e3895684d7274c135489b93a6226a009c9d1002519de4c7867692db263433b4911931619da487c9890ced17964b985e4920325b42f248f192e21792459c96f0bc90f0e48883c290f3243c1e1430392020c0a135c8f104d504ae459812a802721e400948819102004a98ac68b0ec1270e03689c2a5e301dc33552d180e6524a4d6c49913590836353820ca56f01cc9d151cd84aa4d8a8e5c4412695470e220931ca36f11049a051ab81064cf209cc1b302711f5e41b87d684ef081413b42418406090211fc203047d073e0d781ce84430804110421f8402087a10dc20104350876100821c847b080c11e44638882118a234c44108d11c7e41c871e890b110c2424311840e0c422b1c4470ac50866100821883cf06c40f3484f9066213a8ccc3f9256d1196220846488c31104230465d810619728c5c6432399449637494b0a1e3020ca464f3b80fe50d279cc08725e124ce220931482b3188496840eb80da01cc87340bf9e7203ac8e180bf00e6462c0ac893300ee01b4878809d002e3cec16691989e77080c11e817902213ce607591c3017e01b487881591266213603b81db013a00640bf40eb82b224cc07594ef23563ce425d91cb0332449403b84750dda501c221812d0406012c01884df27a2076c42685329e73056449994ef23561bb4101844300ee3ce479d84850b32167c2d191cb03324494025812d0062137c30181c501d924be450892681d7462c8cc8159271e12dc8db84bb2396121c49980771e723cec23a942d28664494075806b266a43c2075c0eb0d3e1b340fd91d3288224ba618c4a318615196332877a909b080c0ac893300ee51a2118c6cd03f62134118543382b22434499542d88ea0d340ac8933207301dc81c5415862606dc0aa42b380f2080c1668240855b0ab41e482b2a2ab17ac29950a58f161f02499c159282a472c8528159282a472c8aa80711266470aa0ac159282a01e4a6c9154a82b45540ac918b00de02fc03d941529bd50663cf86f485b317941e182d912e150560ac806f21494e3e0528158a587013c25b80a2854f0a9c1f151d5815603f28e9c0452829473e0e08151004e038a852c0bf126712eca2c492983a207ca16fc079013902fe0ac80eb0de20b7c05f915500ee029404e804f098d244e0ee817c921b012c470c077013902fe07591c305be472c24b86cb087605642c0818d032611cc89291ab1276012c4ba809d1332008405f86f50d3a51248e940bf85be472c8cc80eb23861b2c21d84970b0211cc49d897511d2064c8d59465017d0b7e0ac82df1177121c052487d8d72506216fc2df117603ac8e186cb1e763ce48cc83ab075a0c1443e86f50f3a0be420f867490fb03aca5f91c28ceb0be496082fa8c4f0be417d8457883e4b0a16fc8e101d602fc8d5824f1176470c365942c817f03ac8e18159231601e405f8487091a24348db42d99302244a05fd18b017e115a121c07904064e3c37382d905be090a22bc1592866449209fc31302ad02fe0ac918b00f203ac8e186cb017e04fc49a893b13a625d4494899908ae472c33590a5007a50548db8459809e027222bc38f02b2022c07585b311761bec12d88ef136e247c4be8655086e1984703413f82b2515c8ea807901d6470c365843b08e650242bb915506e2473a05fc15900f246ac0c591550cba46ac0cc91cb1176062c8aa815900f203ac8e186cb087647548cc92ff0cd6029404e91b7214a00cc31385770b8e11cc499893512760e6c1d189d312ea24a443e89cb08b2115c407813f0cea004c05f8c26926703ac8e186cb08764f744c889d1126611cc2bb85cca8af01e423348eb922e23aaa2ac85d10490d2e127834aa89710940f9543380f2535aa15c04b26d550a626d85188487090ca0dc36507c522ee0ac80eb0d321a7c45d540d82220bcc9e182f9016a1ef415853f189ae14629edc075013d4e463719502a7174e2c37c52ff809e13049b551d18e264a2a8e7c1592073060c00c809c986301149b092df2829239e12793a7109b4e2c37d465d84060e0497f462782b201dc04e8019003a19ac852804501d61a7c365843b1e763ce40bf81830842077c1bb88e7126a24ec4e989751252266422b84590dea138427c856d0f3a473c8e986b7297a1a2c38b871527220f8c301884d0cba072c31348e78406506c4e182410dce474245bd42b0df12296a1486f8866b17e42d8415981d640e419a82592356056403394f12385056681c80eb066a09648d591991e723cec128918b02b2021c376899729de45540c4943282b303ac81c833504a2462c101825923564664618903901d60cd412c91ab11ce44948e186cb0876126c0ac857708e624ec4ba89cb04a2462c9f891d5114a512c8e987c528c6203a452c8e7224a40e4075833504b246ac128918b23324fc48ea809523861b2c21d849b02b215dc2398939135222dc49b89c7114a24ec4ba89cb13324f6c8789455056a03f4080800d0156058485281c12819515681c80eb066a09648d5825123164fc48ea8203048208f43428679069a)))) (q (q (ReplayFast.packedGroup 6 0x247421b40ad809e029404e801f004201dc24380bf015a0454281818d25724adc9b889912866192c0a99329035e0704193833b1d8a42bc34e86f50f3a1e8c17c867505a642b295cd0a3236350848914503a2a6140c95b869b0f4a50ba325d12b286e4242056c38f00d6112424380bf23624adc49b893d26e24fe44ab88eb132202b42a9879d0f4a0be415a80fd020208cc05581610a07424ca1b915a815b192432581f303a203ec08080ad01560ad417c879d0dea154434d850312a2223c21b85b9184546c62439153187e063489191b12842428a8d8c0bf01563124035816702c603ec45093f912a623942a9943d046530fe2dc8c3e91d30a7405285b3098e013c47491af013a01dca9348e9814a0a742d984c7009e027403b801f2a06121c05f88e92352453c95b8581126e4dc44ab89912572045484f9437236250ce34d87a50de94ae624380bf187e154c2a787a509c246c435c8468987f16fc61f48e9aa06121c12788e9257146ee21982c9a52e216a14ec0a5090e02fc03d84b7053a439c8c791870cd6426ca19811501564e8c02082c91256192444e80cf113306dc0fa42c9a30e426ca1994b8853b029425b807b0976121c05f889921ea43cc87686cd0d3e46ec875866b21124e8c97689930dea1e743d187a521f243dc372871313020a74a6b90e0853b3b9c772809d05f20bec00c82c9053a0f8c9bd818d21c54dee1b38182a3771b34127936113264bb49d1866b211122660fd80a5096e01ec25d80bf00d622648eb91b9087219ac853811501564e8c02091bd124e455c450940b00252266052807b090e02fc8dd889929ae01ec335806b03f64dec8ac91292a5a42a29bdc06b0d9a4dec08a909329ff0634848537ba87e1a7c9bd543f924a53fa9bdc92725da22844c986f50f3a0be417d82b5020207440f593330802073a44cc07b29ae01ec335806b03f62264366869f26f6045404e9091003224940c1892725da0d344c28993287e08ca9bdc69f0cd646f404e9091003224940bf892725da07444508993287e040244cc899215146f621c80ab274601049bd8926a377029425b807b0976121c05f91bb2a5201ec33590a1022a01ec33590a101561b34035809d003205fc0c181d1069a03ec45093f91322239411982b5057a46fc17c879d0f621bd434d91bc913313c402080ab022a10e4a95937b0ad2226489480cf009606dc076552b8872045405584f126f654aaa96c045015613c421c81270ad2004ca95c92708a954a6a6b951922a14dee450801301f604949bd552783264562a7fd3a3212151560cc90e0a7231f449c853b7898246d24c5d18300d2465c4c58471276e4694a2a91a0a9fb516c8cd48a5a7421e8c4525455869a5152474c069069623a449d92b729fd51e69b892b6a57353f42439153256e4dc44c893b728f20d34035915925721bf2a92c7d10ac550c636593a10d3e50c2a91c61b0a25548627084ef01ce547e14f91d8a5731e7495c551d83a203ea497c0fd125e1152a8dd15322a2424c03680ab09e2519ea3380fcaa3344840c691b8a88746748ca94432139545e34e86faa74701049d155158d525182a89d19b031a447aa88d19b0b064692a86c6450842079aa7ed1592296457403582bd0f4608bc4728985134e2644a7e877aaa170f141c65509809e11963598464aa0b1e2c29855038d9a1b648e354ff83264712a7cc04f27f953c61a793b6a9d30c1c09c54df80f20282a6cc30b02714cfe99f9192a8a7010436593a328a611caa21c04127461b2ca2154bd80f24cd2a5cc0412746153c37fc95712551bf637f86630df952c68498581214d52960fd834f0696093c11888e30cd221faa49c9910de9523635c93f0a90b01ec980547f8c8e079aa3ec4db01713cd679a8f370c054b6e20f92daa8f30d3c1a8915ea8eb01b4a1a94690cba1b8412082b50202228c9fc92ed126e4e8433186d5238242c4a38c4f126e551a6036909b230e50cc05580fb28cf228c9fc92ed126e53a49b95445822a4272a20c92f01f550d603692b7126e4fe407d80ab213950ce84d84f1230d50b696f93faa82f4fec34f804513264bb4a305409a546075aa03c4df0a654fee34f86f8a7c71b9424253b7a56e4ecea2292d0a74713c49b4539f807a15a42788454a6834d0495b538f8d7211929b1c03d10fd4d6e0cc9128a6a717c42fc852ea69b1acca6e534b8cba43f29a0c93d11d608ba99fd19d267b093c8c15335859e4c9e3738240a58b179c962531d8c721ff2988c6ed09094c0636f8484a58b17ac29752b98dc651fa8e9c60d2699473e964950893cb1bac9d949d98d9a4fea4e9c82f26a5274602891ce91cf1b3447344718da211c24e7c3f727c5272602d93b6938f01f498849b780fa4c9a4d4c2032601263e03a809c931b1104a0b498b80e651e24c4c43b281126063db939e92ff07e499f4975905e4d6a0dec1a70379074e0d481d283b306a40ec4845905e2112107c1f9041d06fe0d381be8373069c0dc41bb834e06ea229c43908a5115621c845492e70e4495c41d78352075a0eac1a903a908ce0fd8232845707ec1154473887611ca117c1fb045d08b60fd822c90af20c442b4859906221624b8c82f258921064178840908720bc421485b9062216a492c4a323a5234e49288d2918f249446348b1924a22c2478c98111e1253e4c0897e922f) (q (ReplayFast.packedGroup 6 0x121c05f92f111c20064027804b030605fc26381d10dda090415a80ff11464bb4894450380f2121c07590e7238a444c3768241056a140a8a5d12d001a01e499a85312296456ea9391aea297003416f804b00f219ac376824129c6029425b9335090e02fc3648bfb058a1a7c493892b25da228444e8957132643dc37a87a3215944b60068079014a121c05f88e1009e131c3768241225a03ac09290e6a25b01e4470801902fe074415a810111464bb40c1804b009e4bc4894c2c526b646ba162d43f0589449e1b88180a2434e249d0511d8bee18042975113a3364cd48ed4f318d061d7a611c079266a19ac8564bfb801a01e437680a5096e121c05f919529c6090416281150cd64282162c079266a46fc15a87a30cca0b1416591a71e623ccc8898bfb06fe154c3248c1503e20ff46138bfd073a305a60ac64503cd1996363895312ae268c4ca877b0cca1bd25fdd151234e47041c38583060a2fec60a839d1845444e8d388e10096066489050fd8e3643ee0588276a1cf439c8e384c52389439e25d84bd23ad049603c84870976466c99a866b23b60494853498ba3ba53cc8ab45038f461b1c34f86f51322268c3bd870f23b21ef462641258f4603ee9d184f104bd02b696f86f4801b02b487480ad2306029400684c5090e140c05f80ad024a466c8a680fb288a0634474c0490cd6511c88f40fb8a0602b405f80a5090e04948a6800d098a466c2c08c48801b02942438503017e4adc9b889910db202b4092914d001a5114024866b003e53f48ce846b090e02fc2d984c70b6650cc8cf85112946544a006c0ad29fa02b405284870a0602fc8ce846b024a45342d984c7009e160424392b700da4dc44c8893927de24dc9fc86d908d650cc4c5919f0d7223a484d81d1020203ec112800d02d9426e32481f291d30a742708468824b4adc49a81fb00da10ec03b92f1288a50d484e81d101564f440bf911f024a4d8a281c0ad230602fc05280ad232e121c25e807b096e19aca22806b232a427427880ab008246749d1892b113a033c0db89570a06153c0e888e89dcf1b6c35787ad0e0d189e1d5862707593b9621081f2931301ec04e47bb89de4da212fc6ff0aa103ae07584bb276d03ae8e284b7237102b60528487017e02b426284bd0986097c7728ee721ce43cc87790ed01d61b643dd90e30b0211cc49a92ed031a4384025809d0042064c8758989299a42224c4c041283a512487d47bba5e223848448033009613c487085691052115214ed2b72712153a12fc0a5015a130c25e84c5090e02fc12f8f271e5246248c6918700da0a748a5858108de24d449b889b27f2255c87b909b032606348c294cd22390a7603b92f111c2426c00c8033022a05fc0e8946884bf029405684c5090e02fc035829d256e24d449b92ed11364fe44ab898904be43dc85380490cd6007c01095212842449c87e80450f764dcc35291d8a1fb449c022937305f61a94a8f50f7822a44a212fc0bf014a121c2628989256e24e44b5893712ae4fe449a889b25da1b6403591a904be045487e804b013a0084a1090932962064c84f90f70b8a159c0ab833b215d43f605f806b014a121c95b893525da226c49b93f912ae24e44b589890db246a412f8115097a43f48898581031a43dc2e28567225a1ac48918530a1ef152c3df8e7284bf02fc05284c50de2121c045912921ee012c04e80212842424ca58825ea1ef02943788487011602fc87e90f72227444c022856908aa13842778185053e456a87ed4ff21f946a649e88eb126e255c9fc893511364bb4035807725e2238400c8033030650741a68233057a46c408a91a8a363507489491a9a15e42b435891238f6a4dda87ed093273e444a4c4c0a5090e02fc95b893727f201ac26184c51312045485080490cd64bc40109151284254624c4c0a5098613148dc86f1011626248a890f78b02097e0c9825e931301dc97888e121420064055951d02fd0a7605280ad097a13148e2829d00924bc48a9866b004206348d8477d89ae144a14ec0a5015a12f426191b5087213148e2806b03f61bc4243808b017e428c08a80ab008213c414e877d071e454c05f825f187e153c4aa815f10fd1df68a9819323510a76020806b03f601dc470804b224615a4a9540ad814a121c05f829d015a1df47728ee721ce43d487990ef2a06130407590ed0d3e20a49d1908925e243dc8718991130a4dc41a5898921d643f4a6883aaa573108c1f150f7a8661bd487b879d053e0bea8c8c45707551df6056829d014a02fc3be945b098d44a6055804109e203ec476c0cf0a9e07440db88e98c9207b23bec487009e13048c691d7238a540c03592b7126e4dc404e93f91322007ca1991d9286e429c08a80ab01fa0ad415e82f90f62476a325c7b705f1140e0559441274502b614e80a5090e02fc2d984c7009e02b487390f521de540c07588e121c61604239893d26e223ac4c8943321ee0d2c8758ee71dca063487085310f620be415a8233069a1df2056c0a5053a16cc263804f090e02fc056918f231201b436593a126e22644a19919111c2452c281811521360a7c28881848a0746242c0808b17f6064c12d88ed123a10dc61140ad814a0a742d984c7009e022c05f950311d20e3c05691c7013a008403b91590b02097c08a90a9031a5084894425f97f6308c12f88ed064f) (ReplayFast.packedGroup 6 0x43b493380450ad2029425e927f24e64adc49a92ed28c2115434c86ad09e2477c86e804d21c30a5c10e4043a30201a48a490f3031a4a0a01ed0f3250601a48a4803d0496477c02688e1031a460201ec6cd21e64a0c45d82b3222201ac03491490086477c02690e124a630c493386c1043a0a5c86e80ab007a23848c0812729494386159911100d2452445d804323be1b3403580a725121a7437d8991130a438411740438d9a01ac02186a121ea25fc13c90f713222614a48822ea1ef1be43ce82faa1eb1b3498d50f3917601a48a480a5098212ec262926724e649fc9428045256e24d4976930f26d24e8c27090dd21620612877c20f23bd42c613c829723be092c4bf434b8c7a5322034c34b24e601ec034928309765382856d4af24cd0d2e02582df23f2029403492830982499c262928524fe0acc888806d0d96121c9d0893525da4e8c86e893d11d6012ca6b807723020d2c92990ad0496477c14b8337043142b603686cb274224f4475822f08e20ad48584069809601a44709180a14718f42d3406980960b7c8fc806924e601ec04f8487096e12f4851928480d3012c16f91f90566444403486d9215a029424388ed127a23aca3182b3222208cc870c2b5057a42c617c87b7250d42b60c99252856701d4159845924cd0ace03a809d056647e40528487215a00cc026804b23be4524356824b250a131425e928324e615a441494608567438492980a5090e01d479d82b3059a4a1436286ed047a42bc939837121ba460403893a1216224d2870d0ad21c2477c871c0751211438612a8247250a3cec8fc50ad80ea43848569267009e130405050ada1c2263c052848709761314939928524fe1b2c85650e180ea4a0c871914921c24a1479d91f921da499c0228569131e01348ef86ad014a121c25e9461105249ca876c04f09860282870d0e12506438c8a48c3124ce43ae03a8458a1c701d4a6b50e18d8a1b3415991f8a1634bb49d1927ea15f01d433550ad8092437461187a3250e429e91382d50c95428e93f926721461a7c36686fb13264bb49d1866b21b904fe023813f041d428e12591df1213013404e451d8d9a09441174315912622449878985041e4db4117881107de0c54131841310f224241af45178a2e17ac28e50a18eaa1f0284fd2f509ae179c296509385c24c9a848c03102de0442611d42d274503fe210838681d715843e98138801b029400680eb184643bc03c80ff21c612ec879809d0096063487050898626055207fc4bb29de43ac03c80ff21e5308e075800d00f2029424380bf013a00cc0278049009643b484490e109e243a499a90f90da2308c87a84c521e615a422a892726e211b4476857f2696438a611c6d10f461a7c05693a291db01c4a7a40ffa9ae5152075c00d00f2029424380bf01d6131425e86e10986090415a866b01fe0454a2294d7013a428c85090a71846424401986d1138615a449a893725da269c22a94610a86519207fc00d01d601e433586e104820ad405284c3097a131424380bf222601b407f88ed2126429c05584f10082519a849c0790dc2090415a866b11da01b485694b1212611bc49a893725da4fe407e818d00064244a0e90af0326427c19d83aca15b01b4055804101fa546c9fc8581126e11ba476c06d215a23b4a5b846e81ff444c03680bf001a03ac03c866b0dc2090415a80a50986131424390f10cba43dca3580ff214e477405586d529a503fe036912922564f440e880ff28ea4fe4020893728da42c2895d12b213e0664848512b80da02ac02080fd11424fe42b4893728da44ba894c06d214253548e05113801a03ac05284bd00f214c4a359196a1ef029407584bd0a6142b68dc858122a12fee149892f8e2e43ea450c0ab09e224ba075c0bf11420294243800d00f203ac5fd84c12159439e32888b312f142b6036866b288542a628884689deb04b49944bfb81d611ac05284c7001a013c16f498b8f464682450c0eb08d6003403c93350a610496375824081f707041a340eb814a049425d85b321ce03ac0068487017e465c03c93350cd6472485187a3022a03ea092c0bf024a003403c866b014a121c04e804f098e1bb4120944511424672476d151214201a48ea48a1856a465484e80ab2746010427889271256228444e895711da03fa451c2750d2d19962f885f90a650406a37909c81ff040400480fe824b003403c80a529ae049404e866b009e131ca7794e306d630540f59333039e0ff41d64125801a01e405f8125022a199433590a68ccb02fc09281150cca003405f811500f219ac8498193213d1996006807929ae029424380bf25e2308c85190a921221b1c3d18bfb0a07249434f80ac858b264c37a4125801a140c0928069058a262c8e242c5824a01a40048503001a01e4a6b9335014a121c05f88a322be45648a9915d0dd612dca718bfb0d8e0b141204125801a029405f866501d6439c09291c48ccb44b48ad8503001a01e499a8531001a01e499a80a5090e02fc25b86ed29c62fec120866b05be012ca1f89271256228444e895721ee42b485886c7058b0de420f82b50d3e1e8c33286f50aa2264c27792ed124a0b1477a912b1dee0a6c3de82fa8a07003403c9335014a121c05f85032296002403488a30a6245648ae86ed17f61e8c12082b50cca1544278866b2125228e0068079014a))) (q (ReplayFast.packedGroup 6 0x46fa8e0c339043d46fe02d94dc80c700f48438063200a0a8486e928700064a1406686a124fe452e01a86c702321e8c9e6809aa00b000c94288b7807a0cf484345938b26163c30142a180064a1401e908705420cf6256927e8543000c94282a123be1a8494386c7019a22dc19e838b13321bea45bc03d210e017c031806500c246048fc911103b64f0c1669226867b452c066803d210e026c00192850542477c350914b116e49cc94386c7019a00f4843927f0f46045c37c911113262644040930f130a25fc1078279062627448a48189032a0cf48c09253278653bc8e242a1a296033401e90870542444403090052353026c804c11724fd40168df9226867b00f4843818923510a8602988b724e6110c1008081015e00c419e9149007a421c8049005244e0a5c9e093d70c46469c09a82a0867b489c8049005052e0704a5989d1067a0cac14a83e3230207740f551bf80a60e2c4cc91c0a30f0af428e514b807a421c01c803b23be499c3609227052e452a0a8c1c1025a0cdc0a848b7807a421c033928700064a1436380cd237e00cc02a805324ce477c34f88b7250e000c942803d210e019c363918700064a14913879d019a23744bf827905f5471615a851d23f147069438003250a1b1c0668297043a1a6437d51bfa4fe00f48438067250e000c94280cd114a1a6435091df21c2489a452c6c7114946e63d1927e8007000c91351b580b24ad28d8c4b529b942b601e9087095612848569282a34f1484a5d51598d6a44be19b821e8d570c6c35551138d5a4dca355c6ab041d3cee24793a091cb1ab4a384003a4fe2394933803d210e000c86e80cd023213c428b8bf691cb239400190dd019a4a1c01e908724fe04645fa84b524e6270e368803502324e1a472c48728450d9e26c871e81fb076ca4d4003a4fe00f4843836724a6000c8fc8f3b2222045c8899159007a421c79d911100c2033494380fd24ce00ec04d889126e2270ca5a927281fb00f484394af032a4522001d253019a4a1c01e908700ca1b4c8979111022e0af411788e527f203f40019129094212ac0ca9267250652bc8a4512fa50e1b4c01e908724a603340579113225e469c93984b922b146a60ed9180a34f4a1c369803d210e019406693a129e224f48c088eb03b601f4117915b856a0442897c0af007a421c0329253225e076c8ad807d022249cc15a9340a2b700f484393f722b144be111925323020e24896c34f19b9444e01e9087090e1284933836b80aa4d321b3c367225e47e21b3c03d210e49fc1b59113052e477c01c80cd250e40248029129222202bc896918103b601f41d583ad02220db41b392c0a29700f48438033007208748ef4997810e265a894c6d300ca045c15e809b272608ba066d287007a421c0669129250a0dac8ad90dd00a6477c12482532295456e9139129250a00cc00a803d210e456c8fc8249049a477c929805b00ae499c8a4915d24e649fc27892b7126a4bb422a83ad0ada0ce49445189832e4a0a8c3c93b2741457e36f84b90e11457601e90870312065c8c093f72505456e01e90871e764ce488882b500c202ac089942524e61b8401e9087201240148ad9181031e06249299149299e265a8adc03d210e43c49fb925322b3066c9415129802a00f4843825104b2095c8fc9253244e477c02d805700a6499c8a490dd094e44a4939806722b246041b8823d056a0b3488880ab022650928acc03d0312421a894c03d210e0964929825123f253bc150c1892301033694382a121ba4564066436b807a421c1b5912924e5456601e8099210d0dae01e9087298a499c199c4a124fd033601e9087006a4024802808f012a033494282b323be07e4124825323f2489c92986e11e7643c48889181015606240c89149250652bc93383ad08720ccc4cb808724e6270c49a893710fe4fe4a0542b3807a421c80490050d6a087c10e83fb052a460415991f9049a494c913828906d50ace04182b286d70a548c09009200a0c941f1836d07550a5601e9087031e062492983372291033601e9087012a00d4804900504a2096412b91f924a6489c8ef82950042021c041807f24e6460488881890156270c8a48935066e226c10c815104f206dc0664295852a265c33c821f043a0c94144930707c60dac11e4295852a0cc410c51538dda09028a8c28907c50a8601e90870542477c12b824904a64a148a5d1f9244e494c897d0f1230244b601e9087201240140c494cd229144ae01e90872253125493f51138f7e0bea150c03d210e44a492982a123f209448895129807a421c12c9113a44e4a1414b893085434024802922705420a5c10e93e90cf219ec1928997260e007c11f827706d60f8a150c331054143e69b992df0df143de35f821ea1eb011c246820f262e4f72879c3fb25a924c635a821c910b011c35690ed063224c4442820e807b00f491350ed8ad25182150c2a10431140e2c0849108e50ace37086b504bf522c120821f08ae0872050c6c1043d010e1e882ae807b22ec01e91f9056652f4021853080d31b0410e4043807a47e4a5e928700f201a48a4804321ba012405084b7097612f49339283250a49fc36387a30a05010e01e91f9297a4a1c03491490566444493f8115014a12dc25d84bd24ce4a0c942892509e21e8c12f403da1e64a0c45d8069229200f4942804300ee) (q (ReplayFast.packedGroup 6 0x4f8e21793d5a52e21629e6c8fb057d4ede375823ea73f098c4e753638abe04e29adc07f0479494ea71853093b7494c4ed534b883a18d442d4e1f8e5e387a993d205108e482298dc4df01714c5e35d821ca60f1a14a1c53038c2a210a972c37101064be2115c7d304554a260779302a50f1aec10d48ff91a223fa942c2630509211639b861510894a0e30a8974a4ff04ec2b852738ed6216a933c63b10c5494e4ae8572a44f08d49ea51f9910225b28efc74f0e861a5a8e0c41110b146f62a187a6a3630fcc3f188409127224c2c651a98ee2216a8c4c5f30a31460635c94dca2bb23c44ef5159915e21028a4d2bd108544ae33184fa86470fcc1918840a2471b9c11f5111a53e216a877c24923d143b623f8696a1bb08941ae50ad82760d1a853c9df129e19324d7c9af10b5424e20e885921134a840ec5087a6ca1fe2482c14103790c8e4828322a0130d24803c3d70555400e1e882aa92cb1774280491790162162479c16706bd237e27e894d1185224e4b289ec8cc7245c4ef421980ae0862325c15b0ffe0e1a1e1c6b504350d3e45688ce867b107ca0d82ee86671ad4026821c862b12f4a4242f5808e1aac972941c85b301f495742bb8ff21fcc182945e8567156416c422b825e0c4201ec6cd00ca14741158810800700f4853800284570bfc20982c311fa0f0a0a8c56d2a29018e03f9092807b00f4843864b23f2018c0a88249062a015c8ef415186660acc01e9087222201840a8926700760aec04d8891130a192c8fc822b10220d3417a92850d3e0e9c19982b3007a421c888806102a2499c01d82bb0136224c987806306260cdc87742f58c9647e401e908722220184159815124ce00ec15d809b112226141158811069a0ccc449930f00c647748ef83a90d5a0c4c107422b86660acc01e9087222201840a8926700760aec04d8893261e018c32591f90cc61b3494291dd23be083c18983a9007a421c0a8926700760acc88880610576026c449930f0c9647e436692850d8a22444c28003069a08ac15a92270f6a0bd43834333a4a60ccc159803d210e4444030815124ce00ec15d809b1126226c03181b70382437405580cf09e249fa199c2b3007a421c888806102a2499c01d82bb0136224c98780630666015c8ef86ad2112083a199c03d210e018c0c780ed23010aee46f911085670544933803d0666421a0a8c0630c9647e401e908722220184801900700b20acc18a8151250652bc942834f23be00e415d833d11bf00f4804908685771a8401c86cd00c2224c448930f130a25fc107851d10220bfc1f782b7057622de21a88f305090d3e32591f900c6016418a815125060acc86e803d210e444436089c9239253742709273090e49fc08b829d0c9253b218ac0630c9647e401e90870492093412891df24a64564942415180c6444401e9087062a4a1493f8117215a054218ac03d210e4444257900902a30c5415990dd00c6016401e90872222018404d8191033600e48c0925302a2477a18ac64b23f200f4843911100c222441c589851332237c94286cd095e0c5440888b7069e494a46fc89126e2018c02c864b23f21acc93f90ad256e46c493943158716266432591f9007a421c36684af0df50ace159928500c6016418a92b525121a7432591f9007a421c1289111022602ac01a806129ba118c36084e123be237c449833d867a026a46fc03d210e00d444d930f019e505410743158c9647e401e908705664a14366911104a2121c0668891130a0184408838b13320d3c18a9252869f192c8fc86cd007a421c128806300b20d3c8c086fb025a1a8434e91df11be4a2218ac64b23f200f4843911105664a143668251019a0e2c4cc88b70df50ace888803d210e044c01a806300b2192c8fc94af25060c5493986d909324e1c12482b323bd0c5603186b300b246c2031c03d210e452418a8062a163014c10e4315a29200f4843831523114016986820e862b00f48439111201200f48438189062922de34c86a10d3a477c944805b23810c568889005250a489c01e9087006e018432591f904a222dc04d8891130a07ec1c786cd10225204939927f00060d34449930f25da400c8039181010a16640c193e3003212cc93391bd0d3e518486e83150ada42c48ef92890d7e0872802d227007a421c8ae92730c9647e489191df049200dc8888061225646a400187b5200a121c385500580061ed4448937111264bb432591f9200a4adc9395005a00a4a0c25c870aa00b00f48438037200a1a6435990eca247000c35a9123244d43b68769266a3bb015c8ac413f8d5a04fa8edc3e30f9f1f3c188425f8d82016c12f51d980ae1afc19f821ea3ab015423151c989665372325c64b244d471e35e8468a38b504c26851b984ee0f8a38dc71b04ed192e00182cf0c9540169bb800285eb000c3da803d210e1a6435a91df00724db413c82f4854304c42b142958d1619ec3fc40cd806a0184a834063832a494a001c063071626648028003250a033494391b90df9018e0319181200a0a8486e928700064a1436380cd007a421c14a805f00ca018403391f9222249cc93f87a31846499c8e3928303b647128e3c59909664c428e2c03d210e065c0cd914924a60dc497c4295a00a00f484382a121ba00d4066809b023249fa031c03d210e018c8ef818f052a0eb492951bf8d82) (ReplayFast.packedGroup 6 0x4a7c31a94f303ae1ffc0ad85aaa9eb182429f8652a94b185ca5254f3883a2162a78c61102860fe40de49178c62245aa1ec4610c4650f21a9c63525464a7c0eb835310b14db630b936ca9db109408781e6a9ab485c0c89166a9a714b430194d18dd2167424254cd8c5a1942a46d48d0a2952ee315860d0ca152e60bc950ca6a34d440eb54b783b20d3c09054b58c66058c0eb54b38b721952a3fc65128f74d1c42c546d8b6a4b1a803c3fb200e0d0aa0fc619037d50662a1811ea7a705840e953bd837e4e9646389e110854e2e03f93bca6834d04299537d80b246029b6c0c7037d4d069e180810a594cde0a693aaa62f10a4a3f528f8a0e143430143638d961a7c9ee803b13262644976937128c216dc062436186c60ee41b0451d80ca14728afc69f015a51ea09fd30f027d456e02c8468a2a71a6ca0c514b8d6616ba87fc077264142a687490ff0492406a849c16302ce329a7bdc1b3036a3dea7e4c6b7283d3f0e03988a49f674e2c1174fa79f663f247e1849d1f4d3ece8498fb309223eb2849c48b09123f627c7c0750a5d3e060398f8088e301cc2384f8b808e1ab49b64f85804a4e927c0c6d926813dee100805300613dd635c805521513dc60a3820e9edb1a7c9b94f678e2621743d7879a9e97014c7a54f598dc21c1a79fc0850b4d3a6e02d8f109d2f3a6c74b8eb69e4f20741c6488391064df274dce9b1eb2092479f4e9b84a2095c7934e979d36092c74b4f4b8d760a9410e4f1185324c5a77dd2b326d93ba60d981b50406021c01848d78d5a011c46b936c9d9318040d785ef036a03a407180550a253a7e0418371047936b631a81d88dff1bfc9b94c7d8d36094437c4c77957214b25a8c61907f2210a55dd2a508612ae60439152953312b4350825722952a5647b891e94734a3c5f449c3835e23760d881ea8bfb12544e143d3888614b21e5c04f230107be0d781b103dd08c631a909284430f4c1ec933b27ee0e1a10dc057044103463458766818b019c23940c18e264e52004c0d104363d9c06280091f02034410d8f671d920f741e58dad0bfa080410182a91e563d2c01f86a104aa1b341188a990df62a544c9899101964bb406093731ee212dc7b645fd80123e04068821b1ece36b42fe85b3036606d401884410886131c0048f8101a2086c7b38dad013e17f6027804d00963db47958efb04aa2212118c1af040228e41258f2a843703440048f81036606c410d817f02fa0d341b883751e963e3c2fe8c7d18ee237411888d900ca264c74f92ed157117f62fe85b30bee169c2218f8f0d9a15dc0d981b5036236b401882011e561a841258231266e01ac4758ee922b608b210dc0d11e222aec10d8b509b5b12a47ba4abb9576034263ec4af09463a7c0278f6c98ef092c1288f2b009a3a7a55dcf111576012c5a8c18d1df52aee78881911d3d2ae6027804b1eda249477d48dd8d3e1a847b6805b1e55236636486fa81a303447bd421b836606bc0a94187836606d434893d2827b04644fd40d1835e06c433081ee818b066c74f40c184063d2c03986d904023cac0d981b1130a4dc4476946d08e63c447c78577030e0dd41a68f67048e4b42004c009293e18042fb86db0dbe14b2047c6830ecd0026062808f1eda016c0278f2b1d3e0304004825704923e047a586b3097e1b843844009818a3e14764808f1eda030402d8f2b04fa013c74f8033041a236446e889d071604f47c08f7509ea046425680d10012026a10bc79f0ded04f625f86010bde14648db40c180b23bec02780c11d3d023e7648f85018a0f2c1ee82af0c0217bc22486a509f2146c55c827d1e56013402b8e9f1df6023c060c1971ef5023e02b8efb035e023c10d86bf1f1615b46d6814118f9023e0268e9f042e023c253848f1f02457c7b8408f80ae3bec0268e9f087200cc0d79373124e2aec5a88ceb18ee023c060813c9577015c77d804d1d3e06cc0d781b103123c440bf85c703dd2ae62f786010892146c7648f8509f20f2c1ee82af1a8504f609e8012935724ec4d548c98c5e2322525c4430a6d03161e583dd055e18042f78f851d92031428c8f2b04fa2ae427a8f74818b3b247c283cb07ba0abc30081b3035e17bc0da8201263e00c428d8f6d09f22aec52580c514214f2624393c8a7274e4c04d54b1881e10c255cc1b3036a2ae455d8030a70f123c9c341d582c6075212fc6ed010e097aa57c3390435529606581bea94716f461a47418e821d3434b5491888e110c2d4548588ea043ca82548188160d6ca3ac4311216247238cc8390e32180aa38c20504060b92a35c17102ee00c2a34c5d30b59088619f8220a8cf09cc17554658882111428954638e961cfc34b545f8fde1fc434b545b812a048aa2ac6850cf21fe2a24c60d2869511e306943525ce1942a21c655023e51064588982a87f073c8da8516a87b1af48da94dd287303740e745f38bf217cc2d548c983b20a1e464865085070a1c1d98282a86f03bc29b43358c7a0cd429b543587ea03140df542f885221d2a16d25f20f6123c9355425a3f648042529048a0b312242509058a84748bc82b84ad24554fbe41793eea843164c297541b8ab2162a942c5590b6e15ca853c3e92509088635f822085db178c271857085d30bb41e882e892eb18248538974a82b1d44289540b8ac61f441c453f9a6ca158a9f7d15d1085))))) (q (q (q (ReplayFast.packedGroup 6 0x3636183830907ae0f4c4138475251614c434b810b020a568c06d80309acb0bf421481b1106a4b5c48395a90c8e1e1caab82450ffe55d46b288192b6e23ca6b2c30907ae0f4c41391df08ea0aac94582130d2d136633e868b09b24cda479cd8d11e63592adbd2071eca478415c8434ab671fcc1a1559787da565cad987d9131a1d3cadac8410c2a145c72755b38fe6565aa90c3fb051e5482ad8c2b10f7a0aa2ad1c3fb0e9e084c15853cd881a4cac13193cd12313b263c381f308460c1441a81b10c8e555c40d881507a6568c0fa81b107fa4b5c1fe83d30362355caa18e4f09ae532476486230a26042c082860308b6117401887f302620d12ad1c81d1036108c182883507f64b5c1f18271191e1c0c10983412b2217344c684d12b46131aad7c7f306894ba6974873cab5b05340a78030ab1321dc73f84270f12190cac4918aab0306bc32184d70c465604296558983e6562408794c9266d56ae3f98346ab530e646ef55a7a54a074aad2d2cd0865568e23c94d6997f32fc737840f2b4352d4acfd2a50865567638187c0ab374a940ec55998ada505aacbc3fb06860d1410981c525921a5aacac5630c0526a60828030848b09144d4959380fe4c5a67ecdd31afa33f4112839723c10f261eb83c907ba228aac8c3d707920d0a081c1030061292e2228a4aab1f0c243eb488391060542ac6c343068a015c10e4ac5958a2b1c34b558b884e555cac4c26d021e53b4ac3c65d05dd561626e871eaafb0c1c018557987f64b0496b954f86121a5a163c2c71c0d55163f9954eaa6b03bc08d53a587ee18649d29536858f0b1c39083ed071e10dc48d92a91086184473155278c46073a26cc3fd0c464b5c964869706121f441f184d90c053b265de8bc10e8139067a58348991f206ca93488d911a2482163ce7f1b7621dc720838f0c861e1c1638ec909ae14b41798c8ea65b190c26b852d08ee11d441a93f10c064d0421488630fa2209a647c7c1096a10dc28b8513123602ec31188bf191d3b261f6838f086e246c47a957898c717e429642c78f0e190c1e98835084e318ca6484d71d92043c2968477265a1efc16395452a6a0ff40f8532d89ae429425a932d0a25318e3c38c632afa0eaa631c38f18c6462c3c3864307a6429438184db075555fe1738d4105d5136e1fe81af060a55fa26cc4d909b609daac1c42903e554d696b953507c5560641a93430c061ba43e8859d104d323ea0f8c8e9d9317bc3008ec90a3155fe213883510362054451557d860a109c1c7883518c606bc1fe83e3058e07cc32381e7298e4d0aabdc05509a1228e96b88a307c50d7617e83d706ba088c177553586520c9418495350d2d55e66ca8d571c9e098c4cd557780a624c2abac40d2ae94cde6ab95431c9d350603f948a99034b3421b4c6387da10dc48d88bf18c63204a9b8d4098c74aa445f928326da318a720ce07266e1d5439083ed071e10dc48d92a91c8155d62058d64aad70c241f15337aad61e1c99b81f2aae703e40ec55718cfa19e441353378c860f4c1f6838f036210a443187bf086e246c95494c7182a042c99b556f86120d2299bc83522a20fec96b83ab03ea0c14a41881510360f8c1388697266e1b0c3ec833b108218140e7533784e20fec4c6845f266e0d22a97d52f069155ae3c387c10e061c0432183d32ad607caab6c3e325ae09c434b556b8c860fec41a81b108524b5caad886304e21a5c40a83aa87a711141e9555b87f6556aab4cabb26b9559e96493aaa63f084498f809d099545461fd832522a1559602a8468aac7009c0c152b3a566083aab0c7d10d2d557e03a93169c83210c30886151c81557605a8276aab70aacaacc32507c5555e323842910c555563f589bf1221554e308872d108555461fd862301c2073c19b82acaa9f07041a4554d8f2a1a5aa93c8150d2d266e39b952686cf09c41b3489f8df6227c4cd554b8c660762aa4c76b0f4d551e20080e1055d55163c78366aa870fb494189cf13c20eecaa0c88f086554fe21083e2aa7b09c438f50e180a64382a9dc16b0c66075a955c72b0a864aaca9cc72b260554de30c9434aa6b116c361553392e218644629434aa630e8c21b552f87ae0ac2a96c32b056154ae3ed8986aa530ab4158826d05f1549e0648284aa4307041a0551f8efe1e0c34b40ff860a03faa8ec63d0a65546e1fd82f10426546613682aaaa2b0324a2d478588ea16b23c0c7810f0a1a5aa5fc399085950fe311943ea6931224a5f515f90624d221b1c48d06c53f0e257915e98fb124c7e147f78f7a1fda2ebc6cd18f90bb62eb82ec932f1bb44cb48a58926229287ac6ad21e9308e24f8c22a8a7124ca295431891a50c2a1ec6bd287946a620d91a8a91b135ca46546d8c5651b28a9c6c722a5544e34e88d89e77019c79d41d58c660752482c3f11209140e03885029c0b01f4702518780ca461a472c03f11c94dee099937a825706ac095533d84aa4cf2181c1ff060509ae0fe826aa94b0fd4a5254f38c6a53ca48bc417122d542631c94c8a83f0fe4a0f55078c364fc2889c04722253d9e3718f66a95f1afca5751b18c2246c20a8c04502a121161fb8844a39301648e4483f915e20faa76c64529d9541635e915a9dd3110c774406980b601a2a81c4c32a114c460439310a9ff20cc0d78405109e1d5c3a286030aba1a5aa7ec41d2546) (ReplayFast.packedGroup 6 0x4a7c6ef8bbd1cfe245c737958508fe14c2152c07500f20b9211cccfd058e20cc1fd964503de07d40f992c125ae1894152832f065a073c11c95218c8a4b2211cc8330c4a54843a3826d2b2e3594081960f28be08e41725645a89633f667e82c7106607bc0fa8625054a211ca90c3fb067e5484af6c3d7065a0aaa19fc3fb055a0cae19f81ce854b189441983fb109e57b41eb82a52c8a0d1a152c3fb06560a92af6c3fb07c60a441a14ee5abda381a67ecee507a207cc67e942eaab7044c8244cfd858e07d41fd87531c0e0aacaa395a90412084c902965f23f6344c21b891f11de33f4111809504b533f667e84ef23fd0a9615281ce8bdf20cc1fd955b055617bc19c884e8ba323842e8809cac770fec192963aacc340d4125903eacbf11a44e480550551565e1fd82112b2d585e1fd82112c2d59761fd83e305120d02b2dc6e70f3559663c9945eacaf031c0dd565581aa02e2b29c3f926d959463b5934aa57f0fe495f564f88ee14c2ac2d1df2b0a1a5ab26c4d72c594d462ac9350ac971e6417755c7883a18d4ae3934aac93043c1775647a546074ab22c1c10551590e2469070ac2b1074b0a56418a5216b2b1fc305070558f62f481ceaabf01dcaaf42c7858e381a9dec3f90c324ef2b1dc29107c5422e4d48c14a037406c8458119220d58e63d98530ac6f3a847b582591f0558d680d900f022a4132b19c4d70a6d58c67b58f4d049a3a82b17c6dd10c558b623a962b8c7a14b2631c63d18c558a61f185ff0171589e375807f0481589603a809d2c47005c088416b8c66107448b816b2b8d588620c9606ac3f1524090561d93520c1c1f1561b8d6e0d1ab0cc3fb0422053c1a0560f81b6583a485c07703050d864858360ac2f0124154561584da0b944f180ef0ed64a869508dacac2701dc03a81e6a2c340e48b056118032060ab07c3fb03820354abe8340ac1b42f482781132211582e24386faac1304ec1a456078ee255cc950d2a1269558163ff876b10ad55e62139578ac0755044f056018c6246a2163c2c710ed57fe2e081a4abf74fd447055bb85e209b497b551b8e9e546a163c2c705e209b4adac1f325ef109497b559781b60aa2963c5b7258d524e0bc838686bf05841af42c7858e39f28a8d5b51c610b1eafd82c6a087170473145d180ea3052163d5ed086e246c95495ed06260b1c0528d132b760fb40fa81af2926025471885d11cfe32fe31e8423103a57ba2e8c5d1197e39fc73784210c8e20d43c385bb10c6413c1b991510f7e410c81d824b2101524e18281f5035e0fec04a8ea3209221c40f987b70846191caab92d707c6548440a881b04e2565a9add12326b5437631a935c9013185427a88428603202442b90dd0eea0c04a49480990062024a49c87b29250b061348773058157f6070862327e1410e8219046ab7756ecafdc85110e157e69a985a8abef4edc79c823d010616b2addc313058e56a4add83ab014a4124677c095012e33baaddc3ab2b754d6e79c935b0a61410e82184a9208956eead48313058e07cc05281f51a26025482d88710f7e417c3de90611d4606bc1fd8429048a4104125903705120a5c1f19011065613d4add54bf881652fa46dc8db0fd557d61eb8348abe70fb442055f1903a218aaf7c78710c557b61d18d12abd7246421b5521835e54841f152f78f164bdaae6c76b2b994c0e981827eaaf31e543c79578abd30fac20686132b4a06f2af3d0a707d223d4ae255e588ee1322af1c84f28be09d613a958498c7318c2d455e189ba1e3438f55df88ea1322aeed5a526d9212642492c928bd55fe8c5957f0dd60b9aaedc3ff240a213ca2f8795240e555c3cf86dd240557661048342abaf109c32392c90d2e040c3ca82eeabab1ffc8c542458852191c89182452aad574e32194c8aba3219473e55cf87d64db2ae6c0ef299156eeadd81ceab9711d4298447d88fa16b2ae4c7892b01571e95081d68c9753cc32581d6ab8719143c595c2ab8b246c21955c3821e5322ae0c2072af94a269a592891b5956fe27c922aa313179c8c4558b8f32562aadec83904e20f8aaddc6231c9d55ce31a9572ab732234090552781c2549aadbd5a5257d4b3e96788ce9353042c4d455b58a7a393aa69d4c909ae042ca6955b388320762aced2a9108553de08694f69acb06cc18392c0821318641fc8d650379040e0848102ab130b1c70340eb87fa0c1c0a6834501d61fcaa1cc14f28714c7e882935b23c14c0e10483409d9303e420c954a9acb23148cc48f391ee230a163c2c703e513669e1801527810b1eac48e7f1b760b1c43b8ec903ea1e1caab84290c8e06c441a83fd1aca23cc1f18d8d0dd211d426c88269b1b4a2c298810504ed23cead484292aea0fb42188919120e191c3c39557048a1ffc41782fd1b1a23cc17995b69b1b11d429684d7266d35961fe957507da56a4218891b2552246421486470f0e555c12283d3036220bc41a8d6507c6363434286790e0211dc29684d726060a24ad9530387da1f0467e87212605363641a83fd07c609c496b957507da10c448d92a91b1a0a6c144828d06861f644c695b49b1b09c41fe87871b1a1f2c1a2834305220a3c8ff9205217213d40e2932d1c9d36368ef959d0d2d359621481b1106a0ff496b87872aae191c1e983d7060e35943de87bf1b1a11dc298810b020a00c498f80db0561)) (q (ReplayFast.packedGroup 6 0x333618283fd199a0534ac45645846a489c03e82e8999b53dc6665205a40a464c13e90b8a1134d2c20e86352111146e35e851aab130d04b39821caad71aec3b054879072521aa69c7910f2e1a5a6cac17502de00c238ec3d7021e53b438e808305c934461eb82ea999b0ba4a33823500610d5620b863529e60d540eb499b906e55aa497c05100a60d1a38ec2eb05ca1c6e373948a8e2f02d438d40fb81f608e4ac4883307fe07d40d7862503e6266c323842910ca0bdca69830507c61c740e7833b066e213c38b8277003e02d4a6b9317298e0dc44318ee70602344a38ed589106607cc4cd842907fe07d40d794d3060a0f8c13080fb0472219417b86471b2a18941c780bb125e02c487e884f04ee218c19c87ef0fe21c741b98375103a526430193170ac603bc7038021081a10dc3358919123e0c0447d88ad199a3444161811f0f42579ab1ac4290c8e57664319575a62e42ee2d28530933707ccac481f50c4a06bc11c83ff1066534c182842105e60f8c4cd884f125e1c5c0e78277003e02d4a6b901bac6a406c08981172175266e07d94d3047256240fa8833060a0ffc0d781f308420f8c43a92d70c4a0e3c3f787f10676073c05d80b104ee1c74703899b012a344a4cdc437123e22b408d80ef0c8a266aa69c3ab01f550e6aaf809ea64f188c1fe9438a607555c323883529a52a5609c908a8e1b535c33581ce865b1f2c38687f281f708e4ac480fb10ca0bdc0f9842903ea189441983fd035e0cb418283e304c2355c7728e0707d210dc48d88f51b2a1034981884f0e4259a2196c1f503e606bc1fe9589106603ec214823910ca0bdc3128d57065a213c3908e0707d255d4b3b95a912363d947b488f52cd20bf443c82631b290cb611c81f52b1203ec43282f703e6355c214883307fa06bc3ec8e0707d255d4b3b95a912364c9c981826104f60f8c196919281f707cc0fa95890c4a20cc1fe81af1b2a591407d9679109e1c84703840d07d259dc54a95d8acf307d4ac48d95047259141318e07081a0fa4b3b891b1dca0bcc98144138abe180a07dcd9503ea0ff4ac4964504c621d42098e0707d259dcad4891b2cf2598c07d80c91c9d59ee09d81a4acf359e473f53039ed24c0ab3cc23903ea56246ca964504c6104c70383e92b5259dc48d883105e64c0e3ec88f50c4a0ff47b2932710f20bf498181cf2172086c13e9192abb30c14aec567787d210caac4d58910ed59d646695d1a68a0682ac4c8712b12574207dc8f504fe082407d834703823b3aac4cd9510e221440fa83132b1207ccb228263139e191c41a81af0f0e555c727862329a554d6a9a9316a1db14cc29884dd21d9224e318880b122e16dc2ac816711252dde0d792c90c462dda858d67321620d02325c635083a4a8c94f864aace70d0435f834483bf077c8e7567188420e1205bc6450a6214b40f080b6acdf137c29b55d9884259a207dc8f507fa576413f8ecd041203eab36c4dd0ecd59ae0428182a6070ff405d81c126054b0626b85330efe4b02a9fc3052a7d576647a95d910f159a61a183e30412098414053518c6616dc9a8519189ae46421a7c34f0235599e0988152acc71884b31566592365972b31c751109d59860138152acbf27b446894b491e723cc142565d882210ca114c229044e47e2b2cc07d02f9591611c8d56abb30bf4aec827eac774fc4289962f80aa4f5aaebc64103cd564e04a819cab0f10cc966823aaaf34af48cc5493860a524a9f0c4ef2225266e5e0951f0a6521161fb884527c2266aaa8c6452991378637488228827104c20d8de0a86f088c15f542384aa47a2823c3052c7e589c1c340b78bfe02dc26e91b8a06741048198255208d4b0629987830d2e1d048c8c6bd0a25407608c901ca2a31b6cb1750ef929622b4280811f09a650da163c78d2cb10aee94881228477184c11d423984720b1c41981ef23220b1c0fa862503e607bc11c883307f60aec17c8753109e0eac19d832919fb108414d81ce85770b1c0fa862503e607bc11c883307f60aec3ac87530e8e0eac182842107c64b5cb1d884710ea0d24323814f029a4b241608c8f2756564c1c6430186024674877905085770b1c70381f50c4a07cc0f7823910660fec4279551067e1fbc3f883390652036c1d582ab0842081413882c1057621d432392c9191e0e349ca95568577344c1c78437123e22b405d82ba977703bc08f4301acc2094412b91828583077c0ba816f2acd0aee5e08697012a048c3c191510e021f02137c61307d608ee0a181bc847308e4163883307f607bc0fa81f30c4a33f496b823b04da0bc46b292c1061221d432392c904de213c3ac8747053255e434b83472aae1bac0a795d684df20cc312864725924b046b2826d07f64b5c3f8832f2af2073caab80db0206561c98b423b858e20cc1fd81ef19fa4b5c0fa862503e608e417c8753109e1fbc3f882c1060a0aecb2e95bd2c3209bc0a6823b004a1a1c964824103be58fa11dd45f006208ec0ba963e85830b1c1fd81f50c4a08e417c8753109e21943df879d1c0e56a4aba8ddf1a2610dc48f88ef1232241c47d929f1b2a2eec5df8e7f1cc6089404a825d0582096c35083012bfa121c727943d014a112ca114cfd858e07d431281f303de08e441983fb07a21084212842903c2079417c92c90ea6213c3db87ef0fe2381cad484371232) (q (ReplayFast.packedGroup 6 0x20d4214830507c61e1caab881b102a4b5c321862329924b249818d8d2aba1d0432b84b52dc30bcc3e056dfa80e3652b39c3fd029e56beb3995aea65b18ac2c449638f0e555c1fe8835035e10a496b88650c86192499692ef021e53b452596db2ac655c4563915503c61d9c2e696dd184e258c69a8df501921cdc86b56dd8b72380a886d10d20ba044c86256dba9da043c85dc7872aae006400a90bb03054cb61fe8835035e10a496b87872aae190c4e784d70c4614b430192c9260611dc3e887412659273e4e78c26acdf1504a2149cf92c6273c6b855ab829e0134ad549cf9a6a098c4e78df4aac71694b37946aa2ab007cab150ff8f0e190c87f9155039d5b663488687104d0ade20c81a9056d5b5ea5296d5a59a59da943c069250e4fa428b56d395720e32b68c1632cea52d215bd2a3120e10d40e982b706b55b3e1208388a5bb1abc96e56cd87da4a9ab65c7212bf95b2635f87f49f0b5a5c7c28696ad8f072428993c0ac4701d4b11809e82670dec0994973881625cab62c02700420442ab0d2c92ac2180a7c2cf8500560442b61c529098d5b06103802d004605fc1c6413382665afe3e983109247248c48b55278802549ab5ec0c705764db2b5dc0f9296d55ce20d95728c97107c32556a5ad4a535a132c10f03e502f613280bd05095ae60989328ad6f015c15452738baa49cab5ac17929d95ace1f38432ad630fb442156af8c8206bc84581c12d5b157c09c83db0c054de63749378ad5714f409156a9828e4a12b53c26307de21e2aa3c7552a8d0d7e17f839506bd5a960108156ad47065494256a181b6073ab4fc8f510f20c5c1404905873e3204482569d88060f8a4b9c39112e55a6e35e87f8ad331aec3af56978052008c08856958e8e1d6464756938c861a5c647879310c5489e1fc9226ad231f542af8310ab531074ad4568f861a0e12b46c5e722a95a2e208967cad1315843eb548185fe0e44a405289a5464a7c94443238fc618440a38322ad0f11d426755dd87d657720a4c149118a46c2b42c39f2a1e2412b41c7dd130d5a0602480e4aca719e43cd563b82ce105aaa6d54d12315846951929f1b5a4d2c0779610ac53135c1678532ac231dac17755f18f96208aaedc4232be1574636f8696ab3b18843a893f0ab1b18843a884d72c7555fe3e5945510454eee99592a712361754ace4717aba2230216dc2db0e2d105e20b880b2776245a6a0c6bb1a810b961bb82e4aaf3014caadc6b5043d55369518daca8eb095c9014d41809a087a325d2a3253e192c1eb928892e751d44b943f18dc235020a4c3f10c2605240de553ba9da19746665487881610c2944c41d2511489eb2988c52a71442e20a953a8143016c05050f78d621fd2772c3ed1cff55e42164e418032008404e4d55855e0aac677c05321ed1fb6014801b01c91fa6029805106811e566ef8e7f101639ba3c7c7ed0cce1fa23c4d0c320b6044c885471dacd614c226dc3e9050108e685c955b2209086e3c7954c83c759fcb0880e681f707d40d7878907fe20cc07d81f3084a4b5c3128cef04360c1443a8647259208e44278e41039e053c0a681e32c5205d498b4239835e20cc312864725920ffc2128305290e4b5c3f8945f09b61e54aab421b847233bc17d81f5035e1e241ff883301f607cc21292d70c4a563410d81cf029e05340f1887507564c5c85c910511c2556a10dc3ff0c4a086c42782fb03e6109438e8e408437563417d81af07fe20cc0f9842525ae189442388750756191c9648ee5039e086c1978d55290e576a772c1af1066189432392c905f60ffc21292d72afd39060e08e4099df07cc3c481f50c4a0ffc07d8239021e53b43c58cef109e1ef41748b7706e2489a677c1f5035e1e24419862503e6191496480fb29da056c3c5810f1dca0ffc21292d7108e578cb2790431c0e10dc48e934519de068aabfc62507fe42c4abf9681109d55fe18483d7079e1fc443a94d32afd078e0f192c902055a060e08f4b068d086e0e7821b240942c60e090b0acff007c00a80e6abf300ac00e80e2ab9318d420e81d686a710741a954df8092537a6d6c41d1b5956d638084770995410e8218e308cc713fc3319282ab031e64ac055a988624a9486e558dab5237141cd8ce6a66f1e2ca6447899cfa1e2407d81f31c0e08e417d95c304724cda977c647021e135c3cc8532a15b1f648564d3188ea211631e95f88f13211469881f301f621c443b87892aae0dcc6664d319cfa21c407d887703ea08e469880fb0472572499b4d3183e607d469895c925ee37cc13089ce999b043c6665253829a4d8a666c78b05d12dde92982e8958f1a2c3418826908b39f40fa92ef01f6107c18283fd035e08e40f992270fb221c441a864707c609846668ac7108a2dda666c877083e1e246665227ab6a0c14913841f07fa06bc1a2814f029a0704b14867f2b1958a6018810304e658a2adac41f040651c40ed963ea44f05d491352ef90ee4bbc1eb95b501f559e63758826a5df59e40fa83fd035e03ec43888350f124b5c1f1827303e6191c9778345029e05340e292c9020600c498b808305d14bbe07d87892aae191c1fe81af106a0f8c13992d70f964bbc33f86792ce6209c0a7814d28d6040c0f3567d9246216ab3cd44b01f559a6139931a999b0b9c18283fd2316136cb39814f19990b9e102820305cd) (ReplayFast.packedGroup 6 0xc24aca51858c4a1d4c3a88e05a782073a09ec649282647bc1fe81af08ea0204324953d0f8213448e186b908d242842889185039e0534702844303e60784087908b15724b5c1808ecb1d4204f47bb553da3de11d423b85270a42110c07586490f725314a9e56c78c46144aa00d58928020d1aa9ec3fd10e24fe4312884f005a05340e7945f2a7a5b1a8f7c6492826053c1fe93272dca1f0426891ef039e1894b75c0eb2dd3192443856e58c9203ac290852708ea0ff400c87b927f306bc43896e30c4a4fe442756e3835e21c49df86250c055b8629c8c3aadbf0c142118382811f19e404755bf881e10caab6c5b90b8638aa088c017002a0442ab2c3fb2ad92d7eadf92408b7b2d7c2de8b94aab30eac1a352b9a4d249d424d9078a0130fec80451f78d7211828f7c6b92ac926ae4d58776850f18bc14381d6a35f103cacd4c8f991e218a198c3312ab1463e41a830525714616034890909a140f60ed8138a06740f48c791850496095c819518fa07a09641279032a30b40dc1289184a07b40f48c7824704a640ca8c7d1ef0492417a81ed1af231e093481e51d78a8e14e45fb518da3ae463412582572089463681d82512319475e8eb9081049247dab0ec5c319e50a260d883fb25ae0a24108961cadb71af43f9552f87f6015402c952eadb31b1c37c51e9adb247848f48259207d5b66b6c9051049e4122b6cc251049a480aaf5d2a32bd559ce24286850ac557d69da82ad05560144afa563d8b3a469ab0dc5bf0b86388a075c0eb2c0719240fa55f387d20fb456755ab8c1657caabec0d507fa06bc96b9567051e583aab8d2a326b9559e1fe81af25ae55f41f15563929e194a95ed2bd086d528e61f8475125f528c62147e98fd224bca0086b70d621f02911c2bd244554ee3aa95fca9ab0fb4b0195f2a92f16fc65b5483a42e413c250920ea84b4aa4941537ba44242f413e919aa65b16fc6fd5253883223226c6c54119d5301e06494428e3b182c30486071c8d18163c3864300ea0f4c0184537839e00c42f4813881d7192407581f2864b17e429b40eb8c0a0c941d5864308521e1caab83fd106a06bc96b864901d6532452593172ac655c42e684691b1a301c38e4d8d8c861e1caab83fd106a06bc21492d714964c5cab190388e3b190c3c3955707fa20d40d7842925ae292c98b95631b1a053438e4d8d8c9217344b18a95985e413c0ca9134868b0d143e595ae81d7181419283ab0c8610a43c3955707fa20d40d792d710ca076c07583d324a503aeab880eb2db226a2192c605064a0ff441a81af08524b5c3c3955710ca190c1828815265a0f8c0858a951b1a56ba54ac643197e20d41fe81af08524b5c19283050f0e555c1f18605265a042c1ba809d152a363432485cd12c643fe8b4904f031244d26c6c1af029a0714ab34a958f0e555c1ba83fd106a06bc21492d7265a0c14321948307a626a40a6963d0271209e4a786548c0b0c943c395570ffe0ff43218649002a053c993821101b6073cad885eb0c0a0f5c1a49619292e0e3c15687bf0756119c2968cbf08d6504c4138c272dba37d46748541017e49d412591f4904f10dc490894f1232257c4b186550ca23634315854118910c961fe8835035e10a496b87872aae190c324832525de043ca768a4b104e558c996957122aa039c87f85cd08d22a54603c7bf0a6213448924a958f0e54ecaab49638b7216fc72e48278f0e0c94a76955710ca5b6c182881506ea59ca192c96307fa20d40d7842925ae1e1caab8865104e0c141f18a95265a301cb718324a65b1e1c3218a4b2dbd301e082955d0d1a19ec4d48d9501d50c960d783fd106a10a418283e3102a4b5c1ba93172aba4f04346867b064a422c3f9814d06912a560d783fd106a10a418283e30f0e555c40d88150c8632fc3ff8017002a053c993967304ee0e3c1ba867b05e62a546038c0f081a10c448d92a92dc92a561fe86490b9a1fcc1a4843700d2242448c895f152a13242358d8d0a8242eea6a904c9b1b392c72285b70ab24cb254ac4851b19209e3c39557085206bc3218835104e4c9c26b862329925b84b169302904f258c4328827073234ac6f38d6718364e7c6ea48278c8610a43c3955707fa20d40d792d7152a292c98b90bb2ac62b1c8aa82771336209c3748530a17742ec98b4c2fa40241240cb9130952b10a43c39557106a1924ad5937b2dc22a54a1c84630ba6586c1799201284a16fc617561ba782042c4b184371242253cb0d56e187fa06bc96b8ac72aba266c1f18827060e1a1c4d4561b85e6027485c904903b604648b181910ca94dee1fe81050c8610a441a81af25ae1e1caab937b07a651ac929c9a9060e494a54ac3fd106a06bc21492d70f0e190c23a8d8d07a65872192c3fd035e4b5c192833707c6073caae81db0bd21a3454a537b82160ff40d792d7158e55744cd83e3104e0c1c9bd86872115301e1f483ed180d56ae21483ab0f0e555c43296e11026053c32482f32262076c8b1818d0312480482485d3098a0134ad5961b0f815b861fe81af0f0e190cab88ac70ece55744cd882722a25b82b73c5eb0a5956e6adc8436adcb314461d92831809273e2a385411c39258e1fe8835035e10a496b87872aae21943218963060a20541f189cf021e53b41398a4b06ea59cc6ca49cf92c65b8c4e756dfadbe4c5ab71c1af07fa)))) (q (q (ReplayFast.packedGroup 6 0xfa49ab47e98c9203ac43883ff277e19140d880b70c4a2fdc97b82e929da1094a3883d704e6020c3f490b1039d2fde5fb961d12c647a4a5c95f697ef487c900904f241e09642538cf297e70ffcb694bf180ca27624fdc9fb0efe1e0c3c587b30d4e191405b80eb0c9221c470286250c424b140748ab9203647a45f28bf117e62ffc5f78bf708365b5a702c64910e20ffc9df81b12592213c3f887ef10924e548f48aa893f7191405b85330a621f042f585ff09ba1b7c3538645036202dc075864910e20ffc7029589109e24c43f888490e1211d425c96e5290658344fd519187fe1dfc3c184d70c42598c80491912b125372b69c849109d1a9e3539602ad5f18b42089356ab1b485c827921f23ce09446c64997a056063481046a787fa19140d880b701d60c4c3248871277e189442792c90fe21fbc19d8339039e56343db87bf299214cc29884dd09be504c4cb80e7003600ccac490ed2c9e258c35356978caa4ace28284368d4f46341798d8d056a02fc93a91f524ee41e428e86a7256556361fe864901d619144388625109e06c49df958d0f061dfc42482052beb169c1d5558d816e19141fe80eb0c9221c4312884f0676073c70287c0a00f009c00c80e69c0b5324299853109ba137c36f958901cd148e4e49006816f192407580b70f5e148c3c1877f0a5638141fd87b72b1a517e10096d2a76b0fecafa45ef87f611042f7966306725b4ca2f45ef88820fec4e482ab276a0f4402c85eeab1b07d4223c44710e154f6312884ea3df47a46c64e05816e14ac3bf87830a461e2c3d780eb0c9221c41ff8e052d2e07c4223d6e30c4a111ca9e4e058c9203ac43883ff277e02dc16d852b0efe1e0c29187af036207840ed83e325ae3814310958d264e4fc4a3296af0611381632481f5277e21c41ff81b103c24b5c0ed810b2dc6381431291ef088e5624b5756eb86020cc47c18ea104a23d32b07c41122bd54fe2fa85ff0a59461604b81a28d23129c92e45a7836254fa145ca110a722832144c4470d221a1c41185a684cb0154a6e40b78c9207cc05b91850c9203ac4388753277e0fec0d88645021607841e9828925ae07d48f7828b04ca583ab73c3eb037d55b6ab69263091e49bab70d07922f606248a156d3840a0aaab37c48d20e555b624d84a724b137c630486071be135e630486071af1520e900904f04a6466a980c3ed2cb9475e35d87668a6f0ff4ad695c10a6d30de3048607186d09961ff8833035e18941f18329109d02de05b864904c936368eb8d8d17e947be1ff883303ea07cc31281050fd2073a899c18f22d124be499846123961af41a347e9838a4b24ad640b78c9202dc0fa45bd831e45ea09ec0eb10e102de05b813d0c9247bc3f485bd12c624bc31e83d32b2a07cc082810b2b5a44ca8f7c3fd264e135c31193010f821d443a6918123de070497a47e987fa19240f780b7027a174c07787e9106618940f98645020a042c0f083d325ae485cad681cf017655b23f4c3fd0fd259bc8fb9482acdf1f048db94828fd31fa49e055ed8d621ad41a15483a42e483ca41904f217a13c408c8c2caadb4fe4b3785471c39461632480eb10e20ffc9df813d0ba607bc0fa81f303b6189432281050216078496492d72b5a461429685f90b5255b487f51858c9207d4075887107fe18940f9810b277e07bc0f092d7020a191496495ad039e076c09e85d30a424614b57932721fe528c89995958a82151cabec5bf1c2d4fe6b708c34816f192413280b6a26744cc0cb904ca6031ee49a68512816f19240758871277e4c041d5864903ea0c141ff81af0c4a07cc0ed80b7021e0784b1e96d2a6030eac32493bf01d621c409e93009c0b21c41ff862527f200640a68e04a6030c1432481f507fe06bc05b91858c4a06bc0409301234e1f04b39813100324612a97c60b0c0e37f2a90c80b1c0551fe316841126a9397e20894d49b4f16fc2dc8e5e8bef16fc6ff4527a2e649341ac91ec867f016ca97426584ca0bca09ec52707f651fc09e85e701d619244388753109e1fc419f84cb08d2135cafe8da70a590cfe32480eb10e20fec3a985e7109e1fbc3f893bf0f7e1c04af6833f0bee5484057877d01c954861fd82af21e60f441ee82712aca54847c245f787f6110423484d70a5a17dcab283d105560804ac2433f87f6179c42787f12bfa0cfc23484c9035e1fbc3f886492b2a55f2af6c3fb2bd9578e304860716dd55f62e681f30c7a042c0f083d32af9565619485cd03e618f40f083d32ac9149eb01947f027a03ac32496e7099611041fe85e710e21d2c3e0884f05e6578caca810d020e149ab73c7b928fe04f407583fd0bce1924438884f2bc6073c9e084d70a5a19140f956e5972a16d45d755e387fa06bc19780b6ab2b0ff40d78329016f07cc08780b6a8ff1924075813d28fe07d2ac4c01b003a553e1ff953da8be213aa3fc01b003a179c0d783fd029e073c06d80552b6a132c3dc870328fe578c438547f803600740888645016e4a2caa745e78bce5b9a09ec13d2c055006316947e8a4f5704ac4413d87fa04f43de847508ee149c290844301d61924b75862527f2213c016945f2bc61c7c13882f2a3df0874a0051c3a336479c124904ea013188428945ef803608442f7827128be4022184c3070611034633e80d08e971d2c3a88468827b04f4b01430987b6) (q (ReplayFast.packedGroup 6 0x111e41c88370886111a39cc99f2a561ce2b82c7a31f115c0e2cd9701906e20d43758820adfb20dc41a96fc9bc320dc41a8de0adff3abc2548eb4adfb1ba4b7dc5971041528634f84a7294156ceac495b30d3a3e32ad9cf77095a56cc37c556b906e20ccab548a5a5be5532062c0c52b1201947b988a52df63e32452c69d2a263e443718f89114a3ddab7dc6c1106e20cc775c3390ff50316ac4806513224dc40628f890dca54047b940c5a30e3bac4c893710d821104366806510220d3428e82b5107217fc1f085f50bda08044e38f132822059c7c880c526f23dcab64c89126e24e742bb8824aad70ce4b6447b18f6255aab7cc837106a20844118577069a4ecab7bc19b1fd95bd60ca8f08ade720cc41a886ea7674ecc9ce55d1907220dc22195d0ade3014c14b93c0addf1afca0756ed88864de277ccf57032e3be2b72c035006e3b0aa07c83710661fca8e4cf5d00063fbc03284af13b13fc6a0794a89e1b56243608441107217fc1f085f50bda08049bc86e51e1a40343cf80029e1b562437284492dca3ffc7af869b00ca239c2578ff12392065478656e58f3e066c7f791c9032a3c2ab71c0350232026ab69c839106a1e6c15a8f80ad1313e49b9566fa37e3ebab34c7b71ebd55ae41c88332ad53fc67e58fb71fe21b94ac4556b853255aab2bc18f1e4158ee24d84a71f51589e8df8ea6842f1a6c10b55f5abea3edc24f8fdcabeb128c2548faea3931b048e455b7ab6e124c24f8fa8ab6f3f142468faeab671e8c7b9958d8dca3e22ac4c839106e080422086c10d2d56167e68fb9091e3ae237fc69f0d3a3efa2aac4ef0d4a1bfc2aa556f8d3e12349ee55638afe1b54407554d8d9a1bea7d9c6cd1f650ade20783e705fe10b415b891885cb0f5c172471782861c5c11d550d881a53fe21983b3058551c6207862f26ad323e20f8c8ea3a7246c49088bf2552253c8e99198a5cf050c95f92e728e133be19c8ceea9470d344c292d0a91f0a5c034539d8db24e72a3dc3ed2b6d51c62da94baa7ab104431893d52601514645f92be987318b4ab191c0986751446198539187151462a385411c355086316947a985b15142a58c2ca7df181c315948f250920fe1f3872d107d4ede30f81cea76b0bfcb1d5347aa9a10da99cc3ed0e5a4524b3b52798f4e222c4be4827904e2482929d34b268e1952911c7930c8614b24edd1b10fc6276a90ec07f26710ba61748530a3eb589c9db51e7883650028f2c6172cad1e460839668861f0c3cb4442758f2209d201ec2510079471631294fe91430454450519187da4fba887c63d2841424603e90909f870ff4ad695c106913816a09945094970fac5254d8d9b1a2bc49298a909b1b33f420e841b14d133f6316950d0ca133462cc85ee97ff41ac24f908097e7442491191e69497543c0df49fba09a09248f240b78c9202dc0f949978bea14ba462c8c5250524be20794b4909303e4ad947e98bea17fc299474b8c7a16a2192c5f1064917be0428484888f1bb434b43298b8638f2174d51d090902de19482e90c9203ac05b84470f6e0fec3d7945f0efe1e0c32281b1277e21c45f98523a8264b12223c3290f661edc29180b70f161e0c70291e9088e5874a384523888e0ca43db82e907f61ebca2f877f0f061e2c3d98645036202dc075879d0c924efc438919117e621242f48625258a0cfc9da844317fe084c19b951f2b1e4494ac694a3132e56548f2920d243248743668fc2888f0ca43d987b70c9203ac17487af0f061dfc26884cf0a3e111c32281b107f6517c9df887117e621243108522888f0feca2f864510e2111c2f7433f867e118a353c69704e25612194c6490d4e174c05b83290a610caeab6874a865302dc32294c90d4e0ca449782e90c9203ac4388753277e06c43f489fb05e214cc5ff85eb2dc607d419590331b1a587493c9275221e41e48fa925d057a129c668432b87f60a5c19549fb85d2192407588710ea602dc0d88645277e1f043f4c75307f61efc36f853328be17ac26e8bf2865302dc19485308e9741acb37908086530ba40d886450c924efc0758871016e14cc26e87530bd65b8c3a5832906760fec0d883ab19fa07d23a5c75307f61f04a2f86df10911a9e32480eb016e0ba432294c92c9e14c429985eb0bfe13741fd8645036221c43a996e317e656243f8945f08d21efc8e245c98cf21212174c0b70c9217243a582e90c9202dc2e486a70c8a1ebca6487bd0f721fa2174c0b70c8a17243d7864901d614cc26f84dd0bfe14c43de887107fe27ec17494ef29d927ee13b95f48d4f1ebc322853309ba532452587b92c9e1a9c268874b8f5e504c29846a78d721d9c42383ff0e96272400d80592ade518a2e4c0b70c8a27ec3db853309ba17fc2f58a4b036203ac324887107fe5b8c3f887ef0d4e5b4c42490ed2c9e1722b69c1b125ae109417946a7816e19144fd87b729921a9c3df864901d65b4c0fa56e387fe213ab69c6450a66137c26e85ff0bd614c452581b107fa21c442787f10fde5b4c17994ed084a449404292d72b5a43b40e79311265e078ab69c4d12c9e56242345563aac627b2a3dd47b0ca554368888976a90718b48e053b78cba54349db5471a42e487c8279109095a045c5fa5123879e0f141a14e05a2460904210817518292ffe79c94b926211fa649786490fd207d25fbc62d0822) (ReplayFast.packedGroup 6 0x13bc27888291fee3d2c76e48299a065c7437f872309de13c43db971308d617fc2fa88051fee3b7c6638c228e475c7437f971319e234147c188051fee1a9445d94a91eb61c8cb7888291db93416678971308d622ec6828e1b099601344c787229a0b5c746788d0329525c4c402805f08d617fc2fa87a51eba094475d90e30a5d340e611971c99e35c743db8f832e3a1edc611c46b0bfe17d429780631e9a017c1288c22998f014c14b93c10a5d20a641496889847438c7504805907220ccb4c46ffae2611ac41c88330dfe3ee435a880528623eea402c6ff1f723ebc23588390bfe17d441a88050f3a1e847de8f6f15471b6c4cbc79b05aa14ba402d71d0e421bfc7dc86b51f5e5c4c41c83df106e0f3410086db0d2e007410e88051daa0abc27a87b516f1201637f8fb90d6a308a391c46b0bfe265a37fcfaf2e2622ec36586ff1dda2aac49d89991ede0a64a198fba853320e441986bb05321d9a37fc05f08d6438c75382511ea2018ca9f405fae2622ec02f8faf100a3c0c8ec87231f721b2c37f8aa31daa3d2c7dd87a50df226449b88aab27623bb2555c06d2a012a8e02f87231f72201478180571f5e5c4c2358f6f1e223eec27a87a519fe1edca9f472380be5c4c41c88330d6a1c8c7dd8aa30ebd201602f9713107220cc4028fbb0d761d7c3d7971c900b017c7d79713117620e441b8833106a080439087231f721b2c34d87a50df226445558a9b19ea33ac678873709ea331c76a82970f82340cb8b93951f8220147a84d03917620cc35f82132e2a3efa555c05f0e463ee436588bb1f5e11ac26384cb155619e435f8d031f823414b7c8f509a0b04eca2b97032b32062c78c4d0380be1c8c7dc869b0d9622ec7d787a50df22644b89846b0bfe17d44198835100a5c747a88ced80c614ba555c72300be3ee434d86cb11763ebc3d286f913225c4c41c8837106620d46768fc12e3a20147a88aab272920169b88985087607ec968939d100a202c43d8d1b0e4e3412676c05f0e463ee434d8faf107220dc1008aab0d2e1bac3718f5118fa3ef2391c8bb04021ad4391846b107220dc54d869718b71b6ca9f47238d6a017c7d788bb107220dc1008aa30e461e847de8f6f0db652a4b698f50984743847b74aa388d61ec63d9953e8e4734543808aab0d2d017eb8987b100be13bc680405f8e461ad43d8805f2e2622ec100940f107220dc4198fe719e615b46808d0b15461cac34b87011a0d1c8e3d8805f008a5c4c45d88330e461afc61186cb18b63f9c2b68d0b19f21caca0b4c5b8f764b7c7914c239fc23fec277856d19f11c8e3d886a500be0114b89843b117620e441b8833106a08046118c5b1fc213bc6818aa1153a34149b98cff0e461a5c49387a10d8a26147fc887b272a1b8c7ad8ffd10064b4262dcc230f625c4c62d84ef0f4a33fa62dc7b10d4a22ec7bb90e11db65a2497689932add308e3d886a500be011445d883710661e7462d86cb0df2505c4c9856d25da1eec6114c5b8f3a1ec4352805f008a5c4c23588bb106e08047f084ef19d62a849b984cb125601344d0821d04f25304a8f8ff88f63017cb8988bb107220dc41987b11fc61aec3af879d0f723f8436594170ada308e3f98fe68f63017cb8988bb2dde1ec46118ee10ada33b45518c5b26923fda62dc839106e20cc1008f4b0d763b7434b87010ebd308e09d83cd0bda02ec27881cf19f2050c62d47b1ae265bbc02f86cb2e3213c46118cf90f4615b47c6900b0f624002b8cc05f2e265bbc36588bb1dc215b467c94170a862fe2b52d3952a7d3c8e36587a527f53b868008f4b1dc1017eb8c80572e2611ac45d805f2d4a5c8c76d9727099633ac27c8f231fc55c9eb928fe309f23402b92c6b5107220cc3dc875eae473d2c7f18f772e2611ac45d883321c20a5c35a84cb19ea33ac39b8cc6ad4b017cb898f772d4a3b6cb90c29703095a9602f97192d4a3f8c27c971aad130104b4456a580ae3c8e7888f7680bf5c64b8d84ef09e23c8c02f54318ebe1eb4a9f53498d6a4d2476f4f2380ae1ad47918f4b269343847c34f239dbe3c44765405f89e213bcb52805f014a3c8c76e8e8f00ce4d24ab74f239e963e7475d818f28de3c8a02fc05708d6132c02f8e4102a5017e2788057013a017c0e094311db95c7e3358edead4b476423588bb106644bc19b86bb20025c54b5284ca9f1f17fc2fa8f8f01395c76235953eae375c4c6805719ae263c1c68084ef09e23c2c7a58ec2ae2f4dc441c883715361a5c37592b71ea15c5667a8ced0fc63352b52c04d066e5a92b2dc803130d52a641c8835059e596a897c057225d4ffe12694a89177121c45d971512664ffcb8b8495091e3ebab8bceaf09123a9a9ffc8bb090e5c5449993ff1d563ea42508fc4ae2b121c8df97138bfe17b428a8f4b0a2558eeb1d8eab091a3a9a9c2d3851d5e126c7e25711a91e24cab84cfcd1f7212247f0566f895212447e65627ac4e59bc7e584891fb959be24e848b1f89589e7d48faf09223eda9ffc4872cde4ffcb13566fae125c2c243966f237e3ee2b87d70b1f05523e2ff85ed1d36523c28c566fae12121c256966eae1b1c3c3cf873cac4f5c242439626ae135c2424f84a7090e4ffc7575709ae165c2475c848727fd5c2e10086b52ba15c262508fe0ae0f595c7cd55999f363e4c7d08eff0f4a5662a95c03b0f75))) (q (ReplayFast.packedGroup 6 0x141008f831f0e094435d84471e99017eb89805f05663f3c14c8f728567017c7d482b31f9a029c002808b09965c4c45d85ff0bea13bca958ceb25da09444c98f5319da454c7e842b3800a017c7d4803b014e5c4c45d82010d6a0b3c7e786a509de4dcc49589a1056609e41e18fd106a21e749bb43c38f425302159c05f1f52029c1678fcf09de001401d88bb0d4a4dcc49389850d6a10e441c883704020f0c498801d0d2e1b7437082b31faa3d4c7e993ff06723e521a8c839106e1b6c34b87b316f10b3eb899724800b017c002970b1ee6001402f970b1d560ccc13c8fa90d6a029cb8988bb107217fc2fa883504020a648708fcf1dae1a94277968912562684167879d0f422a8c7e842cf907220dca608fd10db61ed45bc8696800b017c0028eab009b01347c74005ae26001433882cf1d760a6475042cf80f61bfc3f3971f0dfe1e3c16787e71fde080441b883908863ffc37286970d7e40042b3869f00f6029cb8988bb106a010427893a325da264c1a8879d0f363e1c29482b5266a3bcc7ae806b11410d4645d86f50d9a0d447ae47e788865c4c41c883704021aec14c958d0d2d1e3e2218839106e08047dd8fbd0d761b9434b46ffae261bfc39ccfbb0e470a647b746ff91761b1c05387a30d3e1bd44c992ed274601ecb89971f1e960a6476542cf80f601341674671800a5c4c336cff705323e0a002c2c5000913de99a8453859a1fa21a8cab90f16390a167c4bb014505467b08f570ace1edc7214005859e110c0539713117620e441b82011d723af4753869b0f4a1b9421c84ef0d2e1afc75f84f71d1e1bfca19899313224bb44dd87bb02a2114c0028e930e7219c41a88e9d1d420a5c9f48313066e1f9c751824f0cd91bfe75c86cd0d923a747608087266a119cb1b8d0089ef1e9434d93a325da264c37a86cd1d3a0d4604393351d410b3e05388bb058a3ae475386c71d420b3c74793a325da264ca1942cf8ed65c4cb7887e8858b01344c442b38d8a1b6c36e86e11fa23f547a9870f0f8a07ec43d421d84a201947d942198bae3d32069d6fd000502aea0e92df26c1029eb8980a701a63f8a053c0a71f5e017c7e2970b1fc21a7c45d80ab1fca1c8c8a940ab843a3e5c02f8fc52e163f840538faf0d3e22ec41c88350dca0b14055879d0f363ddc14b82cf1db63d5445296888157029c10088371072017c7e284430dca1a5c10a82132e163f8410e8f97058a02ac7f38faf11761bf44c9899125da054478382190d9a1b247aa8fe9010e197478e818f29ae3aba10ccfe71f5e4bb40a88f071fc21a7c21c8833056608647ee941d0ace00142298d0b19ae1c9cb4142b39f2e3f847f38faf0d3e10e44198fe90f8a0acca718f5503f6239c1a8887b25c61c9c67042b387aa0f6c9e28386843b017c7e2970b1fc202ac7f380a704f23ebc74588bb105a08747aa94e3010e0d341b98fe905663f9499a8f7685671b243e2869f08721c3c3cf915327d6264c4c8885510a6267c9768987101a5c3439d81fd000a07fc40784e909ee20f41599460843b017c7e280ab1fce029c7d7821d042a5c2c7f0869f11761bfc391c99325da5a2444e46ffaa9a09444c48eae843b5c2c7f086cd03f61a7c21c8443117620e42ff883707c217d42f6820126f244bc34b8fe91e0e1b943e2815125363f92055c05f1f8a5c2c7f084431f5e22ec41c85ff106e0f842fa85ed1066080435f91d9088e4de434b8f070d8a1b947f2879f1dd63fa47aa869f07aa0f6c7cb8385049e0d447f88cdd18623abc25d8fdc814f017c7e2970b1fc25c4c45d80a71db608740558fe2858b09641278f771d5e52f47aa421d907220cc8eb40ab9f5e20cc27c8e551f5e1a7cb4492ed1326454c7f284f91a861cb47bb87b71ca5029e02f8fc52e163f847d7971311763d2c02993e91fc6087418986bf1fce029c19b8f070ada0544055892d137e1e3c395872d1a85029e02f8fc52e163f84029821d0d7e3f9c33c8f4b1fc63ebc34f84392e2622ec41980a7058a345c41b88350dfe5bec7f446ffaa261f1436489910cdb19b46648a930e4e21ea336c7290e6e2a7443d42c59fce3ebc4198fdd0ace33e466587371a15086641b88352df502ae34f815111064bb433682c480bf5c4c391805f1db63ddc23585ff0bea331a053cf9704b23abcb908f7680bf5c4c02f86ff0e4620a47f0846b014e034c0558fe30d3e1b2c45d85ff0bea5a2497689931846086419b8f97049e3d548a98ced1fc9308e34f968925da264c27c8fe710663c1c2b68d3d1c8e1cb437a40d385323dda055c2790dfe1c8c4148fe10d3e22ec7f180ab1fca1c3c3cf80d31db613e4974968881a71c8c06940ab8e4602ac44ecedb01a70a5c7bb40ab8e463f8c13c86ff10523f8434f805f08d622ec2ff85f507aa010427c9689125633b444e8f5504a23abc02690e31dde02ac06981b711c2079c0f540a78d3e22ec2ff85f50d7e3ddc14c90e11fc63b6c27c96891256268461182792e1a3f946768f5504a2093c0534c238d7e0874a57804d1f2e096475740a79d5e029c7cb482988d654fc391846b0f6620e436d85ff0bea20d43cd852f05aa3dda391c6ff2e2611ac41c85ff106e17d441a82012e3a1c8c35a86db0d2e007449888290f661e6c297806305aa043c7c383d5106a13bc5c2961514e520a641c88330f5a1d7a391c6ff0e46) (q (ReplayFast.packedGroup 6 0xfe430c8bb30ab208ec0a1866d918225742b846058b8e1a5227bc02f0b66186427b84e10b9e25e4328862d0ce22f7227bc66d088222fc954860486e72d8c0178619088213dc1b986ff171a1c8c4bc88bf2552507c5a880bb0e42145c5b747238b66110c328862f0c5a29e45d28b6f26ce1e1c5c8854b142d1bfe1678b6e86e713dc5b183730cdb25e4336802f0b6618642218bc116fe1944317862d15122f749b38787179a152c515466d859e2dfa017c66d005d1bbe20884308cdb28ac00e81b700560b3c0728b7f088219b235ac01d036e00ac16780e50882285c5b7866d818e13dc76986590cd900be01786958d2a05245c642cf8c360b3a34aca2101f62bfa336c4411daa19b2341c6590cdb197c964402f888200bc3368979117e4aa42e78605a83e2d4405d87210a2e53c45b7402f8882110c26486290c5e18b434186b505121a54221802f003a111401586050a5d0a26a488443051205e454846b58c521a0c31786b50886524422289f903b614ba35ac54b17991a0e316862b0c52110c2228bb90a5a1e1c5d6854b143519c6221844516fe14fc32183e1179919b630c86510bfb16fc5cc45cf87f222fc9548809283d15b64fc854114e513de27884ef27790f863c3852c86e722fc95492bf0ada46621a8c7d90276042219cc8350c764b22174c23b16ad0b3e222844128ca145439080bb27790b162b3856902110ace22184410956126492b429d809255ea14cd2250b0e45a2056d3a3093e02b212fc6790d061d8a10ed6610b9d05460308117095a026a069c6a10df1029e1fb872d0c16210a02dc7132ca61d7a002c05b00063ba412f4003800600144e4948f1eed017e4768f14809b0fe44578b508007013402f8005014e000c069970b2e1e3a6c7fb40d381a60012001c005014e017c00180d39f9e3a6c7b94003800a054410080050d82111c7a680052b121b94b8280a10532080436084470de2034c15985f5088217b441c85ff07c24de410e8339014e017c36288bb00ca000c04d838b133256ca14cc00500be3aec74d8ea0843b0874750821d014e0014ac482990dda3dca14cc21d014e0a64b878f72853308740538f73000a56243608441117620e42ff83e10bea17b410093790dca5c147b58f4d00ca27647c8421d814e017c00286c1088220e42ff83e10bea17b410097111d363f3c75d8f9d2e16111c9bc84b31fee3c348e440a7800a05442358839000a110441b86c12d4a029a062c661277d029e75082b3014e1e7402f88bb1f0e20142708f4d0f3a20cc41a829d0c9221b2053c05f000a562445d80a7018a0acc7c38f831e9a3d2c36d8ecb1f1217f4b1892b723ba24dc77e8957032e15447bf84e1097e24ca062c46b18b63ae2053c0a71d421bc423580052b121bbc02f80a1117620d403380d3018a0874159809b006a0a62159c05f02320a667c38f4b1d95087644894a32d91031602f8f5d1ebe3d2c2fe8ec6814f3a847a6800501421bc406980672b121b8c235805f1176000c7c38f911e9627647658f6b02324e4c06240038de2001436088bb006e029c7a580031e1627648978f9c814f001436088bb006a5b9489780a680bf017c10e8ea1009b0b1402642198a82394a053cedd1d8e3b8c5f88ed080bf029c04580052b12086410e970f18b6133c02f421d82a2001210cc0a701160014ac486f100be11dc26740a7800a029c0a8d48f1391029e0029589014e1b9c02f84b3097e1b1405088bb02a21e9434d80d30df226449b88f73256e3d320a8c00500be12fc7c140d381160f7c1f083d52dd658da053c00500be12cca9f405fa37e001602f81511572021c27b805f2e163e0c100805f02a2111c35f869929c6034cb8580050116029cb8988bb0f4a3dbc277952b25da264c7c682192c6e0dcc7c886c90de90866675951309a25bf47c8415182a23dbc05380d31176001402f970b02a23e0c3d2952b25da264c10c415181a6017cb858005014e22ec0a88fb900761a9427793731256255c10e8833106a153c2a886490f3a21ca10ec05f2e1600140539713022e046477896f11db905460698005014e5c4c45d8839106a1e9434d81511ea209442eb821d13220ad44c2971b09ea3b5487096f10cf23bb48c38fbd0f6e1e6a0a8c0a701a61e9402f80052e2622ec277952b25da264c2eb829904b23d3cab594330d921b1c7b18f5f2dfa054214cc8bb000a034c05387a52a564bb44c985d709de5c4c67f93fb0d8e59a2069c05f2e16110c00280a72e2622ec41c88370402034c14c8fbb1fee00ec2788edf05663ffc37286970d7e40041678f5d0d9a09440328f872de23bcc08b809b07162664a8b42cf8532017c1598fff010e4cd47c342b385323e1c14c805f05663d7455c876b08a50ace14c80a701a63eec2788edf00be5c2c7fb800500765c4c45d825122523bccb788f868533034c05397131e960a6415984f11d950aceb89872281a75c4c39c805f2e165c4c33680050076022c02f970b014e0b3c268971311761a7c9b492ed13260acc06988050fce1e74b6c40d38d3e0acc45d80d32a9a3d72069c69f0566017c45d8201088e1afc800951301a50ace02f8005014e5c4c45d82b304a20a647ae96fd010e4cd40018fff0d921e8c37a42cf80be5c2c0029713117617fc67582b305323fdc1288f5d15721bb40439335059a0ba2159c05f2e16) (ReplayFast.packedGroup 6 0x18348af8653075e25e445f8805037900be0f6844508820f4c05196c7005d028e05181ed0f5a1d5439083d307c21dac221844105c62f8c51a860b0a8e2da4263878b0b661d8c6c642e383da0b8c4f688d106722a3451895730f162bb219cc2e313da23444f392a903da182c42183f714ca27fcab9878b15610b8e31681ed0ed64d2c42d841b0f1629a2051c441088a07b41e987210eaa028c17186230a2a02ec1f0852b06722f8c568878b15da2d2420895e68673182c19c88428a57110422281ed07a61c843aa80a305c6188c28a80bb07c227544ee929f11ee14ac56a8b4f214e570c578452b83da1dac31684f790b6104420d878b15b10ce61f683f7156d0b8e0f683e10ed6298452d8a3d0c5a182c1fb878b108628fc4ea841b2221028e0f687ad0eaa0f4c32480a303da0f845f18ad10c5a110c22082e316ce131c2d9944714610b8e2a38a308567103cb3b41ed83da0acc19c885e85670acc33081f485ab103421941ed8ed61a3434384410f3627e40f6886d05aa0b8c50684f7178218e4982861b0c520a7c7bb89c3259113de5288a8317a21074306915e85c70b54343868d0f3627e44368a8317a20acc2d9876b08861114171852f0c72494c5e042d58d1a1a1c222844305aa0b8c297886d0c7a2eb43cd89f915062f4420e876b2cbe4d2a171c1ed0d1a19fc22284410a562624b6388530ec10b56343868d0f3627e44368a8317a207b427b82e305c20b54b0a44f7941a2944221844508824b1429785130c721d745e08bcf09ee1512436c1ed0d0e1a343cd89f90cfe110c222886d0c72186c314852f05c60b8416a89c3259220cc3b08a0d118a5854341486d945607b4343868d0f3627e415985b30ed611142208bc10a9626c443696c70e4226ee93c86549363152c31689bb24a6110422286230a2a02ecb638721141a286c53289b111ea26bc1dd83af050926ee2228441131219544bb929f269626ec4624a1b888a1104b6387210f4d21b62228441131226ec34141ed856619840f6478f80060aaa0f6c86d03da18e431e85cd056507b6343868d0f361114221852f10660b543c792c90c3a214c4fc81ec942f58ecac246838d062f8a42fc85f10a621da159c6870cfe110c22082b30e0e131a159c2b316c5283622284410c46038428a49f988861114322810f0a5d276696781d893771d7480449898d1a19fc22284412bf2145428b86210ec125360ca911a92670fb4a9c493187da4d52496c92f254a52c2495c60d07d651c2473c4e921cd00ae3218443004a1114015937f0a5915162a28a250a8e2d6a2a2c54b0a8a283246fcc330a7e30b224dc49b20d12376327894d12f90f8632183e08a0b1414218402f94ae00bc5eb48c5946e00bc54648bb88325aea457c7bd109d0f4e31083d2914b06949a2891d0861228649781632ce922760ab81ce91231d4ca8c4883880a073a43cc3ed22b10fce1f988af2361214e41981af0c4a4b2241ed2cd037920a61f694be900b00bc0a18b9e8fcf106c67e47b5882250023d0c5410ca5197e0ad818903ce03bc08e43d3888a1104a0a42e98cbe0ba43d983d28d0700bc530465f87a618e422184450a5e1a34343865f0d061e6c08787a110664b240d781ea8f431a0c437478f804a00749d780088d070ce441a88dd0d050ce60d7861f06710ba62218441098e0acc59182b30886111431c83d30a5e1dac07782e9035e187c0f4833914de2da420792a085d30acc22184450c7214bc52483eb03d6076ca768adb05d2103445f891b085a0e8c54d42e985660ba23b1ca9101f22bc214cc29924251d7e31b85a8856700742438025013e0aca39cc8950ae11c8eab68499095e129492d46ff8c7e180a34ac48b092e41b2159c2b30d291ad625190748d2b110c220869520d641cc24490788d2b110c2208695092a128492c46958886110492e848f24d118a630d946487a718e41e9402f805e028c3308443088218a47d386828c53110c220962685670acc22184410d29173e2539642814700bc2438025003a028c01785cf0c511a5634a9067092241a234ac49d091641c2314c4870d0e19fc22184410c5241a4838848d0d2918a624386870cfe110c3148489093e1c2483a4629890e1a1c33f84430882419c249870920d9173e01784870d0e19fc22184410c52173c4bc82b30caa128424a84ad0e12496a159c4a50565173e0178441117e4aa42e7941f16a202ec390851701322a82314c02f01322a9a2e7c02f090e1a1c33f84430882173c314925709361a56384942c86e72314a5242cf83fa07fc43c42c592f222fca78428985e243ca017c2890d2a198432f8373005e0b3c1628fdd1fb21ad2167c01d036e00ac16780e5005e2dbc50b80c71db23b6c35ac659259119c604e84c885130dcc01782890caa0b145cc428985122dfc2208979117e4aa4a0f8b5101761c8428b428986e60a244bc8629917e4aa4a0f84f916a10a2601786190caa194c2d986290c5e18ac31682890ce20f86221844507c10a261448bb88ce32f349138a2a8c0b031c46f4373805e0dcc30c86950c0a507c45f89790caa194c2d986290c5e18ac221844515122ecc29781db29211816221802f08820fe430c80bb0c0a2dfc28b909f0e421dac3d792ad179918160638a2a86e711047d78fad0d0500be5b1837309ee00bc35a8b8c805f00bc27b86050b66)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc41686fb132226644c2838b0a3a1dcc1348fe51e8a3a3401c820f12fe05441f7803c818b0d340378003106620d47948f551ebe3d340fc86a100721e8c06286c701a6002c0338993132a3d4c98789571bc225fc7b18279041a261c3878f5d0f7a1d9443984e10c921532106c835100638f2037c00304a2095c794406b800208bc10b8567131228ac0018833106a01ac7a28f5f0d9a0194408898510de26443ce80d280d700041178217000620cc41a86c700de0194408806b130a3cb405f89910f46175c43787bd1e8501be11786c70002085c4c48003107217fc2f688331e523d547a686a100721e8c0698993261e083c4bf831304f201bc763820d057a3d72037c98900de0002062c0031e5200e436387a301a6264c987897f04f21a84107831315323b1c037c0c513a23be2035c6c7102226144c88833106a034c01fc79d10dd000600e80a5045e085c2b3898914560e3c001882d1d423abc74e8ebd1d323a240fd86cd0f461a8412580d318fa264c4c88eab25da4c3c4c289a300d63a44040803f017602bc37b800b000201bc107897f1d2a0fbc13c91251d82089c11682b906ae0ad49e182f702f21ef42428ebb0d124f8484880551d4d0d5e41688351b9e370c42a8773085e261c48c87c90869089e1f7800b03f6089c1ab82ff0ec2596c3bc47618e221c3c45b46f780063a6412586cd01a6264c987803f010226444c286a11f66204415a834d1bc24f0c760941103b63a5201fc0031d3220e42ff85ed10663a3c01f820d12fe3aec13c82bd8f7a214c3b0406b857a01ac7d9422f8ace08bc0528eb8845f159c7f0898914563fe40018f411eb6092410b803922520e3c9df8833106a338c67a8cf717ea4c049a381191236325c45f81e9283e316210bc567042e03147f08fed144259ba10bc9890ace085c7aa89f913d612b424f96fd1d3a3d444ee822e842f000c41988350d9a085c05f86a1049621bc3ce86f7132626449878985014a3abc03280391022083c1a6930c842f159c27982172dfa02944ff421789e6127c2568493042e3f047608fd513ba28c2279c0a51435085e2b3898913f620d4419886f0f7a127c256838f000617fc2f682170fb227742898fbb1e66092c6748d191a2e340420884f310f1277641b88332db5085e2b3898913f620d4419886f0f7a28ac1c78a25045e085c75f422f87aa0f6c51883ab13ba280a10bc7c50d9a07ec001882d106620d475e8e991d123aec125870f042e264c4c8930f130e2614003800b17b62cfc5ea897f041e08bc42a83ed085e0c5c51ad6a7123528c600183cd07b601eca70939893f728ac0018f4d1eee3cb44fd86cd04965c1425486a10dee3dfc4c896fd130a3e44a0893ad1e2528ae5158f831eee28c42548a34946328ac5184a35818a3dfa518cf8300063cb47a6824b19e528ae41988350f6e21ba512c0030d421a747a34a2194423f847f6849d09563ee45068eb8944357d45068a1badfe12b42578fdc941b01ec22c4989941a018c2ff85f5131214ba508d42512352836a9f8989810e4c442fa85fb29de119c4c44a03ab6e5c224ffd3851fc23ae424a8fcc88a7114c55c49fb9f063ddc2498f7293f33d6c7a984931ea927ae7aa84a91ead262606285aa8acf262436f85ff0bda0314a62870b293e500c28987bf1efe3ddc7c38f6f1f1a13bc24e85671c2d277697f838c9363000c7a68f2d04923a824c4c833106a54fc3d9886e8f631ec4385493180f6143a46bc679104123161ea83db0ffe0e149b74899881e0fac30695a5037d221e1cf892c8377050c0dd486d8f0e4c0a42fd32b254a55ca429c7650d721452421ccdb073e33a2413cf752d36213a402d6dd1c0d002600e8f7b00111f2e00c93f28f431f2cb47478f8f1e1e8486884ef21991e8627a84f924b91e3e93b90d709e249923b1c5bf1a991a361f393548bfb07e4356804723f100962089676803b00942fe801c8cff192443a43e18a965a5a015c54b104d00765a0801d0cfe192452b8bdd07c200aa343c541104d007633f8a57145606bc3418bd710662e6430394cd12ee260c951888f0d0e0f9c1f48b07159a4a3458d845715d255cc00e8a888d0f2e64303947e8d071044316860b126119fe32488988ce3152c32a46298d3e02b22b6c3eb0ddd0f861f0887710ea191c42944458c5a46a2221c62d0f41007600e8443088a19142964545a882193a295c3f5047513de20e94b488830254a5b40a3a67e028c123942287a7221c421433980ce235a176c3df0f1d0ba624984ad20cd0a2e4fd80be83db18442ac814713b5028e8f0824b240500be2ac814305da240200ec01d004b2f0433082e8803b00bc00e8609004a2ca200ec01d067218b40518652804b007419c802f0ed6578cb07401d8ed60ce41e981ed005e28443c58a030836182467e828b0886009400e84410b6619c21e9c3390c5a00bc0f6876b088611142a0878b15be106c42d89eb13da27bc47e88d1111e55cc2b686450a5e03bca7f8b2885170a2c2a0854716a50ce60f683e1005e2e143d987b70f5e0f84221844107a62da426384cb0b660ce404584412436483432a84f912fa22b40918a3487a7110c22085392432483424692108673150451a42e387464aca051c1ed0ed625dc94f84f6805f07b42228441005e1ebcb63402f83da0f4c01781ed07c21dac341862d14ae) (ReplayFast.packedGroup 6 0xb6602a8f7508d21af4427401d803a0b62279c01d191d114e00e8fc2888f0074ab2442f803a1a9a1e9c01d2a9d0f2600e95c08727007429b4363803a559a1abc01d2b590c7e00e9694863b00746ca42f5803a5a4a163c01d29a5086e00e821a857b007416342b9803a4b02134c01d21d9096600e951e84a30074845423d803a53da117c01d1351040e00e8102845b00744514227803a0f22060c01d0181085e00e91de82a300748e2413f803a1e02092c01d28d5031600e9462815b00743a040ab803a4242037c01d275501ae00e869680630074018405f8c1618b41e94001a8b2000201fc61113b5007e0278462800300fc0008003106e0f3441983db003e1af48da83410fe9007e00e803f000208bc00183db079a0d0c6d580c500b2085c101801f00be020c957405f845e000c1ed83cd00020d0c6d588351c7a017c2fa83d50bf601ac2d583871c56373440583931f4501ae11785f50002000c1ed83cd068636ac4198e3b106a38f410b88370bf62794b808ab929da32b4a7e89d52362388a00fc01d007e0004117800307b60f341a18dab018a016409d88331c7620d471e805f042e080c03785f507aa17ec00f802700d6422c65680ab0f2202b4b8094fd117a4afc0e08c78815b0f5411785f5106a38f400083db0bf616ac1c38e2b02d63732055c125070e08f2035c01f0de217fc2fa942b2c6e4cd463b80470f21017e1178cf2808f04b4a7d403f845e085c101806f000200fc7cc8fb700d6111c023899300be449478f818f0459017e0018f3d1f32095435088d91fe9011e0018f3d008e3e6412a86a125da4c3c107805f02a101ae0018f3d008e3e6412a86a1106e20cc7e590f527ba0c4c0a8899325da1fec02fc6b71fde1eec7ee403f845e085c0378001007e01ac350805f1f263ea412a86cb27ba264c4c8930f26e24734476819b1e063c64753804b0106027a02fc6a1015a3e54365805f04ae3dac75194bd1f3e02ac37a87a31f2d02ae365899313224bb49b8892511da3bfca158f1480bf1b2c350836327ba30c4751899313223bfc055937100bd02b635088370bea20d42fd825505ea02b409f83631fa6094402386a1106e20cc976930f041e0c4c3fd86b71f9e1eec7e2413f90663aac75f822721e902b612a86a1106e17d441a85fb015a04fc128c99311b227947ea413f910a3c1405581931e3502b603c8255110a0bd435090f527ba0c4c4c992ed29c2537c41b88331e1e3b0c3fd96890d6e3c2a055c12d009604fa035c0030bfe17d42f685fb1e5e3ccc79a86cb017e02ac74c806b1e5902ae12c836280d71a7c00194df297a3b147a287a3015900fe10b8001000600fc79680031e5e01ac0cd8e98807f085c1018447045e01bc000803f00d602ac128879d295209a47de87a31f5d09a612a8699008e0bd41348f8b261e264c9b088d90d8e3af4806818f224a3c92134c79d0d3220cc13c82690d6e1d9480584e10d8e4b847b642698bfe17b4419851304d23ffc3d18fe284d31cb470f42518406111c03580ab04aa1a6437888330dfa264c976930f04a238dc134804726e63e2c270873704f21d940cd8eba84a301ac10184470d32000c3de86c304a209a60cd8ea684a320cc023820f044f0c4c3b440ab8d323e4c751804704ae089c05587bd0f6e3e747cb8f9f09de1b1c87c40ab808e089c34c88331c6e52a47cf86c701564fec87c8fa113261adc9878f9d0e6e3e2a113c79d29523e7c363879f01563e7435b8fa0807f00047b5806f04aa085c10184470d3208bc41988351ede011c113820f261e264c01f86fc844f08bc00082510626089c7c6425180060f341ed87d906360d0c6d5422d845a3ad2117c4f300dd08b60358f7e842f01bc0528a1b000201bc6798003045a085c797422d800609541278f28844f20cc3b4421784aa092c7a741519f320c6c7f9406f80de05443df96f282a301bc00088371066029410b90f700063dac79681511d423ddc1298cd5094212547b794c51ee5085e1e683db2bda085cae887b0842f1a24384420d873256a20a8c0031ed63cb418d8f8c818b000c0628f2f1e8e0c7477b40c5a7060c6c18f8efe80df3e0c0018f4100023e6c0528eb904a600e40378f5b00ca03144ff81511ffa4e9c471930f0d563fec7f084a113ba3ee20a8cf9b224a595a062c001014a01bc7ad80031f363d0475c825307aa0f6c4628ffd018a44947908383225903160008f9b014a01bc7ad80031e823ae412988c51ffa20e42ff85f5106a54fc3db86e3132d01be75c97071d7201bc98885992dee3e6a037cf9b1d7201bc00183cd07b603140a891b506864ca20a8d6f51f3503167cd812d2de901be75c8fcd00ce3ee450b81951e1201bca378edc80df000c7a082531fc223949c696e280d752f4229403d813e012c0e74001800620d411780010d421a6c5128f2d0fee3d0a000c0011312159c5158217045e01bc03580c5069a000c01e8151132626449879371044e08347a44227800620d46f088250aee4e7479b820d807240120a8c6cd106620d401f86f8807b08bc4c485671456085c000806f00d6031401e89932a9900f61068151045e26242b38a2b042e0004037806b018a1b340fd930f007a261a106c21716c105464c48217045e0004037820d00d5034e9ba842e807b26242b38a2b042e08bc000806f00d6031441a8cf70d9a)) (q (ReplayFast.packedGroup 6 0x1414328492b84065b02457c8332d39224606393bc9097052459547f7884e0f8a3f6c6890d021c1a215c3eb081e18bc4958433022a566a0f2c4031121039607288330856100c0f281ef25ad0796425842103ba07840f288af12e210ac20182030036081401182010ea60ac4a2f87b70f7e1fb43fb81c1013a0eac8198a9f0a8227e23f6d4c90fd925c60728bbc8fe72bec5998bc70fe629f23fbc403040a08043ae80e1056110ae215801b0052038c073897110961d440e4877d038e28ac0e0869308420eac3fb882693e702dc07d497181ca07cc00d80290856038c51580e5285d22be42580e5285e0394544484b81ca07ca410c4050c4a22ba3fdc60d252910ae07281f508560bcc072944b145510ae00d8023013a10aa3fbc2070402539a215c0e503ea07cc51581e1203503964358b3d01ca28ac2158425083e109c5398bd9150a10dc48c92a321ba2c5a3c2c5c70f091d8623a876088570394515842b0842219c2048ae517b22f24b038a84885703944338a2b03d210aa3f9c3e71435175e208840d15dd06e63ae950681cb07ac0d886610cb2219c435883301ca1fcc2eb92d707fe06e22ebc1eb0d1e1a243498409084a10840f081dd0f36208c29985f314a6031caee8b4b0bae2c34a9090de81cb06c4419868f0d12006c10282070052038c072840314ca0f8c4c081e12a111fce0f58b7b0362219c43588330d1e1a2410282072a0e212c1f1842503c21e6ca8441b994a62cf458180c707d606e22ebcb3715ae1dc45a543b9840608144fd43858ee2571a1a8c14117850d061fd834082a75904aab41418282294c0a98bd30772042410182070402175c3fd83510fe60f141c2881d10411fce10087fb0fe62acc58f897110d22c523f9c3eb0816521c3fb8e7e8baf29cc101820704020d441e2963f070a20743f989f282132f4c0848a5287732f4c529810917a6054c1dc8a5282a72984529810914a629842eb841102a51fce2058411149205e458f4153871e294c340801b005a1a4c103820102a61fcc51b8349144a21a441045d7871e0fac2188e7f12361f6445f92bf0276042451b94f10bae28c2530c38f0282294c530840f0822102c5458bdf15462c72530c7b1173528c65b58373157928961c783fb179225c456449f38c320fac21987f729a915b6309929287730fec1a8414194a615b45e98141077228fc30c89f315920fec4828b0293e7186437d8a26877328fc1cf8b0307f62b244348bc92a66289a0a0c869005a008c0bf814107720e3c5128a30877318641f58a85081e24b4b428af882830ee495f813b02821f648cc89e1111e10dc016802302fe080c1c796df10522c5a1dcc02d004605fc10188c713c22d44640838f2dbe0d441fd83b8828308041a38a37071e05042078a7f14c625c695e8970828318641f5843112364aa44f9892d14fe4ce4531410994d205040844a37840e0804a3b47f78fb2246c3fb834686a3081c100834306a20d024f9cac312e22eaa410ca8315a51fee20883eb0c3239fc85687fa8adb294c1f5868903ee1a4c4108a3717b210444f98bd3175e18c453087b10f7615b40268e7f12321a8c94f885b23821c3c40388012aa92986101838f14c20e22541c6190df628ca51bca5317b229cc2b68919253e28da539c399162d28de5d78917162d0ee6541839914e50c8e51b83b9064528fe0d88a3e8f630fac3d84aa78d562462551c4210406081c0bc8f26827b04f443b4aa1881e102c5354a9d8c16194254dc62d10b52a662df86f695274a0c5bd4a9187fa4eda546c60b29a928fe41a842925ad050651f8140951328ac0fa4a798e424fc2441c625110528c65188a7895072ad41cc8ab294f32bcc1cf8b0c94e72c743968b1494d329a45814a6fa326412412491e094d31f8c5ca4a658eba100ca2f4a618406008c016820702fe59c40c14a5b963a2accaa18b0e94af2c949cf8ad694a30e4421b4a4da602292e48d85f5917e4aa42fa4a49881e10445474a41882228de51b91b0828329340a08af6947f050c0a38a40947b025caff4a3793c2223cb594a31872a0e6457a489185e22242515c1af1066101496b4a258d12080c349820707060e242118820944324642ea9408943718d44d14a17a35e10da501c81d231527fe1e2838293f7107c17749f993f240bc8b88195223127e64fc9025031e44e24fcc18b0312416a4f5c1212882194a4f2c69520cd0b9e17582e70205277631e84750ff9276e55d81d6935320bc30888b29347103cacf8848932f2464b5949898a8e19524bfc6090a8251c2492c8450a62056c3b595c691db510409048e58b721942471c62b0ded23662af81710b55231640c881300d522de2dc94ba914718bc424489587da4524219488d8c4a1d7407093f0910b11d43a54879912a15ca42ac4112d6520b613680d5020e4c6a3fdc3eb107a15b23fbc13b28a11fd644681228f7710441f386192d091ec6a87823a8f03058c9a847798f261e3403542a3807209240328efb10210a4614882a307c51d869a992ea8e83124c2a693892a011bee6409434837305041cf8c8103711be638986e500d506fe08d9291037d1bde30386508d5718d429b46a7917a27542fa45d78c32292c2eb804c8d2f117406e85148beb507c5a885d78176159e39095068a6f1074951929f1b5a216c077876b2a11144e2ac862b0b15) (q (ReplayFast.packedGroup 6 0x2dca1a8c141005a21a40f782070d1220d43408693084e08b40be81f103961ef40e393f105e208041a88a07156a2b445928541017d0d460a0802d10d207bc1038689106a1a043498427045a05f40f881cb0f7a071c9f882e305e20d4448d92a915262b221a8c02d028221a40f782070d1220d43408693084e08b41f28433081e2a12171c0e517a505f60878203040a109cb2541418282039443b414181ca21bc0168835084e0bec07285d70213050459e402d81ca042443787f3072e04241a880e5109605f40168ad682fb0e5c586402d8fe6039417180e506a204241cb87f31096281c53680f901ca0d4408483970fe6212c53686930d021a3c3448f85140e2cdc41a8023005a05f40f585d702c2260487285432a122c92425cabb1542212c5168aeb15162c7407c88a3a51a0584ad3484b95762a841f6884b0baa184453a8a1313462b82425c3ed0866246c9548141112a1c8455b80e1179254e45bd47f386a207cc51f840103e90e5e1cb87f303e90e5e1a88109035e10041cb87f301ca21ca3f9c10906a2039417181eb035e10044378397906a108c96b42e395762cf2084c35102120b8c1cb8a3f0802291421482070d121a0441a86930362111c57a80e510962d121cbc35102122a5c56b8a0705c620d434786890d021a4c7c28a6d01f20e5c1128b0d0846175c43481f08baf06bc20092d6872f281c101886922022ccc0f8854114ae2c92084ca2701ca0d441718109080228fc41a81af25ae108c1cb8869106a06bc20092d708120fb42198919254628fc52b8bbd0bae2b744bf8a668baf228c5424397945a2bac5568a8b163a03e41cb8a170c5e21a45e1410985c60d44072814103e228fc1fd810885c70d4407282e316962bbc5ef85d72656246c45f92a914f2295c5c1861529aa22543ec8721156e070451b8ad885c72cf407283510bae289c3f98aeb155a28045e1862d05c6294c0f883eb2bba18342198b811232246c3aa929f117e216cb73876b017627ca171caeb14022f0c52b8b810c120b8c2214a0195762a2c07c83a3268d1fce07283510bae289c00d802314022aec0a08a57013a29fc30a8e5f112a1f643908ab7038228dc55483ad0fe529fe538885f15b92806980891b255222fc0728351140229e652992bf233204ec3ec8a37021128061a885d71402295e0708755156d2806980891b2552246494f83ed144e0d443ce827903ee280456e8b73153e27c430594832b5629fc44a86cf0f8a1a8c3b9899d2981280620093011242253c48d92a9040e080430a8e5f112a1f643908ab703820d242218ad515f51fce1018201080f1efc819435186a2426c17b86930d021a3c34483511f0a03942038a2d13fa281c4fb8a01143a4cac48c891b25524a0c5078adb0d5628ca203c2f70d261a04347868906a23e14072801b00521edc52b840701ce29e457180fb15b61fca53cc6930d021a3c3448f852a11295e34786890d021a4c55a8acf155e2b144348ad2880f0bdc3de87b706a203942038a1b94ae1a4c340868f0d123e1430f88690cb2286c56b8aeb2a86532456e4a1b94f22d145458bdf2be6286a53cd39f14f22b7c9f88b8295bf4e7c42f93f114e129e6a648b2494af07c40a08a6d140e2d1455a8ad7148a54dc45e8869254655cc5a54351803600a41a88adf14ae281c55a8ad716664e7c0f48b25148a038c30d8a7927492b7e0728b4486a3295c1a84ad9961646c45d0435181ca2aec1a88a1d15c603ec9958afb12364aa456ad1b117112aee0f4814086a30d440f48bc294af192407282f70f7a006c014840701c607240738abb10e1101e17b87bd0f6e03940f9840714ae28b456c8a1c94af039417b87b70f7a07cc4f98a5715a927ce34093f10a2e4d9c31185af13e60422203c64503de1a045038b45156a2b5c9cf8b2529924fc428b936703c217b431185af25ae27cc2034a578052006c07380e510e221444948adf17a62b645038a5715692b6607282f710e203ac51f840703962b64513954315912b7e07289f714da2a2c34986810d1e1a247c282f714c62a3caa18a7115b71e1cae94aaf955e217c5314ad98f7a4fc45bd4ad58d1e1a243408693143a2f0c5718ac5273e2dca568c01b040a008c0148427152e0d8c1058af4959b0fec8c74327a68a0c9a55ec72b0c2a104444a4abb8efa135c32281b1005a1a4c41a886d0f0e1424b168562956f0814100840105612ace305889481cb03945134ab1884a22ba555c203040229ba1e4c621109d0df610883c886ef0df41bb83e295470c2c9b146638e6e198a544c2f125a92a0e202953c8307006400a818286cb0dc41b281389443103cb3b8a21267129fe3168411074659f2539d13b03124172436c1b110d9144e2da85128523000c14846978c461a5a443c3e7110d06ee30981ba8d2b126434a45cf893e173a172c3cf05c929a61ca93b494cb1eb496e48d98c822362023c051008d0f362498aaa844f0f4411342ed879a0bb21b3c74906cd29860018f2c87bb0fbcb4f422983f608a2160c3dd05810d761e7835c94630ff485841e3a2aa078a134c63d04d10cfe8fb833e885f0964217430987b20c224b9c3e712e528ae1f39480859b0b34b1442f588460bd2198c00306610d7e20a835e844f0f7c1134a25861a1f5a4fdc40502b21d74070952723b254a24fcc63d266d25c613695468a0b) (ReplayFast.packedGroup 6 0x2ec4334877117951a2607c8bb10cd310740b594b516322cfc57392a3110e246458282b308ae2b2a2f2c1a9087e10f42f288d303ad08ee31a841d04631a3c0a5c0ef03b208c446887ff13da594423a8141a8e658b2007cbd50df2003c31a8bda801f1be411d814b0d12003c52f81410c22293a0a0c1a90281114648c9300801f1a2420783ed001e567c3bc400f835220bc40184510c2a10f421f89a9109606a4417880308a218541f6823b0cc20e8c0c9818f254e0704243800f000e19bc33487f30fda12dc25a9079202e420408a889f019d1fb621c925d0fda4332401c40f07da57123f9c43b24d2433c3f6c11514511a265a681a9087e10f43f6841d0fe5052e37c882f035210fc21e814b169a107434488b30fe7279c46594f303ae52d43ff815b0f0a2cc2344c6111659052e37c814b0cc2200c207882f035210fc21e89011166246446587f30d12075a401c611172d1a2621c843b0326063c8a0913f096e409a0a5c23b035219cc0088007087e19bc21e88030ef2232c46692a311a226a4444891913da2cb41f6840f1052276cb59819902961a2445a880d101e47045d1480383162cfc41781a9087e10f41f694b11232246c48089a90c2a200a425c3ed29622464401cba30a6e2db23f9c3ed296108ee41781a9087e10f430c83f9120222cc45e891911964afc11d8779031652c45964779ab92075c2078b4c8df31de42ea8b3f03a207ac207886907da10cc44a891b0e424aa45e586f9267257f4565477994521de459f47ed93522cb23bcc86907da103c4d196cd01de0fb457387990866542448d92a90df11c561f694d5086615ac48d945114a91c4630a872b23211be65e5953916f91ade2ae82c68d27137415e4141905e10fc21e81410bc91a3e23a89248d1310fc21d81630b151a0647081ca834b02541d081a48baf0704b5b81568663190caf7428f851e0cc2081c10303cd13ce075887681a71044418826307d2034a029c26d078e0c2c1558a8900a6008a229d3ed1085114621e843f1165110e235931c885f1d14014403f8b7e46c401f89df0bb6253c54c43d3872a0e646d243b99b76398c3f18e7c872f013c261934c843b014410e4393a5de570c43a43598c12110a0c1c18326d50d5e2c1857f22dd0d560cc902084930d5482e824923590d56123824d20750d4e02b955a86a309b4177431f879e4b62061c72b01850c7631c92ba85eb45bc8bc857f22e50b8e46d820e85a31adc38a80288037006c37c42c780361de215ec01b1189007600d801c8573006c279427b80365742135c01b08a509a600d842e84b7006c1e9425980360e4a128c01b2ac1092e00d8356847b006cb76422f80360c7a10dc01b0639085e00d82f4840f006c16342058036086a101c01b0579080600d82b883ef006c13441ef803609620e5c01b04a1054600d823c827f006c11741038036040a092c01b042d042600d8150818b006c09f40ad80360492055c01b018901ae00d80ac8063006c055402d80362632014c01b00d5008e018801b95520804101802d0036008c04e83010fda07dc43581f7039608041d686810d26081c08483fd2a8a006c0118aa9013a07dc34481cb0402080c0168301293e08141d6929d0fda1ecc4d881ef005207a41b1841f1592286c51341f783962aa4101802d0036008c04e83ad136207bc10281f303ea0ff42d341ef8756072e0168aa90036008c0e5809d1555072e55483a3167905f60c6819922c505a60c6819720550506447930081cb4d74952928c8187185444a402d84060814016814105e20b8c0be878b06a2030c5368a07156a2d2c07284d7039603bc1688dad0462584446887ff117a27b4a9b8a4502d22cbc48b892b1619072e1a88a6d07725474586816b165d0396016814105e2030c55a8a97140e0b8c072868f0d02080c00d820100521d9c0738b250e6e032485590b70f7e092c86d40c382fa00b40a0878b06a229240e582e307da0bc407284331232246c95188bf018607bc5478ad32a6e29740b48bb70c66442c0ec8b1f01de0ee20b4c14109ae00b43c5827b05a25472061c3ed0f160d44524843312364aa448c82030036081401480e704b605a4b08841f0186296a0b4cad32a862e0a061c1a9253e4a8c3c5835114920fb4417879d056a1a04101801b03ee36b4ae494f326960d5407a80f106b205a43678803086a1c443bd89a504d6550c4f8887f130e2dac23480c308a242ca1a8c203040a1094b24425b94e24a0c53141ef85c64c0448d88bf12324a7c0e58141005a1e2c17895c303de298ca9b8a5304b60b4413d8a7b27aa245c3ff892b14d509ee31181af09ae1a24340801b0d26081cb168001045a071ca6e92f484b7135ca8483b92a3a29f45358a7b1016520a0f7c14109ae0b8c9808919253e4a8c20881cb005a1e2c1788203040a18d4b0881d729e61aac20f82d12a3a096c0b581ef1585096e5898b110b061a0a0f7d30112324a7ca7984110c6a4a8c0eb8dad035224844a7891f11de0fb4417835302d60d541ac8ba7154a10d43058653156609ec08b825a83970504016878b02fa0b8c1788203040a28cc4fe93011232246c9549283141e570c26b89f72c22107c1688a052a3a05ac50c417d828200b43de886903de081c34488350d021a4c213822d05c60bc4347817d03e2072c0e393f106a22ccc5628a1d2a86)))) (q (q (ReplayFast.packedGroup 6 0x10444418625106618b441881af087210fc21e88030ca2439c4bc89830b2a223c21d8a830fb215bc2e4443b887210ec288850b1f62164c7d24797850e1a3c52a862d106210e421f843b087a1e5c16c90e7077e3ec47d28f010b32062c78b471594aa0a1c34787150c5a20c40078439087e10ec21e879705b2439c7d894131f491c5631687149007181c40145cb8b962822401ca151006549c39ccabf07d2104431684331232248494f894f10b619543b585472c9a2d5237bc439087e181c39c86f6866b120419a47799eea2a0a336d1a70b610a1e34784bb0cda1de45ea8bdb167e2e5c4588a87081e18bc3038439087e0a1c1df86f712f216540c5857091632cfc514886517960f841c7839f0732236c582477989762ec2336cbb117b622c43bc8a29167e22c454388c5160a19b45cb48c5918a0e3c1cc88db96322346214881d292523161f080eb179522d6431878710ed22c600788b1143d22ce07789dc916303ec57e866d171522ae2af8171029a53a23bcc62f0ef1229600781f4909758e42654803801e1e5c5c5860f16e91e5e303860916d91de60d4843d087e20bc30588b312f22a72336c6110cd9192e17d864a8e2b101421c843f2cc61f645cb860712b61942353c43f087a06a487343bf887e10f432883bf12ee0edc1da8900877f10fc21e8505077a0efc87345cb887210f430485410e2912ee25d8b968b9359dc55f44bb89761a3a16cc4050c4a0b6444180592a0a11a435c8a8289771a9c3188577001e10e421d86070ef217247d88fa50b9612ec4018ea48b931a9c3bc86070c6215dc007843b0f2e172c7e385c910063ac23cbc6a70ef2181c318843b0f2e200e3288439087e10ec4bb897912be16542c581890ae11e5e3cb8fc709823aa23cbc4b3096e3ac22e4c07b0b9216ba3bcc6070c6220c421f843d21cd1c5646e84fc8d4f003c0fa86a70e2a18443368439087e1de42b8859512f2238c0078afd001e03ec50f47798d1e18ac37b8611105e10fc21d843d12ee260c4af8901111e162c1de83b5031610c459f4715801e10e421f8bc517c218ac30386f712f216542b8814709e62c22353c68f0c5615dc30384050c4a003c21c843f087a1bdc2e6897712f216542b8856f02761f640e78a831eea3ed47d889008d1f003c5df46898a1e538444145378902027a007c00f167d11460a3868e864f0c9c8c2423b8d561a9a007c00f04762d840f487970e2908ee543868904762df44348bdb0c6a21ac29b845117a91a260078bcb14521de45b08549012e1a243cbc5c1172d1de60078b61145216cc5e58549012e1de41f28947128602ec45889b3024203bc3cb95072a121c84aa4479784762df2344c43908761a222f7c4d70c3606c431c94ed021e54243fe87970bde167c2f2c0010c0508ee2f2823b17951a2683c926929f249722f2c8690bc918168e591d5276d17962f288030c0919b621c843f23621f8c9c046058cc213840078439087e10f40f4884b0cda183c34486050a7a025c3bc89411296165427e856f0ae203243ec81471476290c19f80a520d5200e00788030bca212e0078b5503d2212c52745e58bca2e5c00788038b822d822f2cbdb082220c411d8803171e2a0431a84390c1e10fc21e81a9120225642b8893f001e2d6421d85e50312288c29e84b090071984401800f16aa285429e8a15001e2d5421c843b24ba49a4a7c889f812e41e2425c6051429200e3078bdb106210fc21e8a87035218d4480891910d64c045ea46058a7a18123bcc4390876025c25847158e2a2952388c46308c200542e4468f812e2292336c66d13e91a263478a4687cb025c21c843b024612c44a188aa847708ec3078b96847710e411d8831087a10fc3448635035224044a4877909f61c8427e80bb12321c44401861d081e003c2f28433086e0f941f5884f14aa220c33091b503261e3a388c43f087a1c42401c23b0d1218d4418840f035210fc21e884b14b2185c1f58802909708ec344800f16ca14ec44f88b50cc253e45178097109641e245ac00f16ca18d4207843b0cc228bc93480970b7652dc5da80ef1249227e0078b650a7610e421d92570872003c5b2853b145e227c04b9068913f01ec007809f09c21a2411d840f001e2d9429d86350f3a10e4024804b15224edc58483e5080219841cf89db0eca1e3c0c6913c909717045ce423b8ef208ec5ea886717b508ee21c843d04751de6007884a8d131de4344484b8a76150c50547798ef228a2401c8f1124210ca11dc3ed0c2a08ea3f9c7ff0df3059c4b9400f8df2003c4338b3f172e0fac1378bdb0fdb22fcb32400f801e2f523bcc5430c091c565cb868f887210fc2ba466d887210fc50a85758c26050c336826e84771cac8959538801f003c3448b3f0c3208ec31b868f001e10e421f8a8717b62e5c0a1826f118222fc4ae891b0aea1f8c5828429265620a45738b19103a576c18294b902f20b841c6423b801e1a245d88b970b6e08ea22fc4750e96318c422855d0abe1eccb6181ef08be04fa347cb3f08221a3c37c81b7172e1c5411d46f9801e1a22347c00f0c32184452781e914ed1a2654381e914a908ee30c8439087e050c33694f0801f003c433823a8c0b10e421e95cf0c2e181211dc23b17b519a63908a82847728a431a841d001e20cc33081d110d608ec0f581af0d1236b446889ed10b6) (q (ReplayFast.packedGroup 6 0xf8c0979581159a0c34394820505711ca63ad82b100ae055a15cc3670571087e02b821e8647380c19181ab0ace1ca440187290f1620fc1f6843312324a8c178826d197639e49448dad083e03bc5bb48039c96200c41fc411081e32f2401c3ed0866246c9548919253e1854a9c889529aa2ea473a8cb90e4e1cc49a594f3041a1b3c3e2880f12de22c2394c7290f8f103c65d47299c960fb4219891b255221a4a9c8e728647159c136832305e24bda191c1ab0ace380c1918c488bfb218c22b8db6864707a4ac585fd0646104498095dd0e2917f663f8c89157a32322b3ce0303561ca448785671b2218e443488a50c364cac48c85e104c63124995891911f6135c20685fd26821dac16180f9197517f620683ed27e21c8447888948acf243c3948e03035617f440185671b1e347c99c86111b09159e62487c718924cac48c88fb2546135c31c88031a9e32e413180f910920b0c2ea876b112a4d042b347c79006354499c872d0c2220fc65a45fd921e31240d585fd1b1e347ca9987c6914b2374452473d8e7a268446d464b8c965372487cd910bfa1ca47018c4903d64cac48d92a907da57f439096b111e3175430889a3196917f67018729035617f446eca4b265517f645281aa800f001c2fe4013800e004a46dc007121d2316003896c9173001c4c34677800e19da458c007122121ee003887a9103001c440487f800e21fa394c1ab1c0622c439448b598fe550c63048b191623124725800f1b2122ce20895dc916336444528c4910d239e442f8cba914b07a4645486387323772394ce030e5206aa41fc3ed01f24eea3e4ce492a86353a394c7290f9239cc40183ed0866205648d92a92a72392a401c40f081a327a394cc490e5231249138e4a8f931f240f48c888f931f241f6843312364aa4a9c81e918fd1f2620687c783d2319a394ce49001e363a38ac91b117e09bc71f45e199361aac6a9442d99761aac73c43f3812e587a1eed50723024c12191ce75244e393218bc0970a7a4092184c72b0a86274c3d383b3075e4ac2144c42503621d541fd826d05e2546c144899b05da037c0628d6505cd0b8e04b96aa853b354472e83f72aa508a614e80e72782501a08fc0f9023e229c45492a31296259442441ab835631247388e0101f636d41cf83231cb508261f6840d085a246c41793390e5a098c41f85d907b906ae73b81f503e63124701887705c6150418b81aa83ff0bc44b841ad8b7e38fa0d5cc490bc219141f987150f8e246448d891f124223d42ca92a9115a253c0d58d930c5a2a646c241ab800e188c30596b10e421df422493f101761ccc39495ab0fb24a7c26b83ed105e1034131827f041207e4184862d10b6216454c876b0eea1f140ff94c9122206ac0d680ef12de4f3408d8229101d0c26311860b1cc216fc8d88a99061236e23e3d32b2602364a38acc490cdf15047254229812208a22f0c3f30bc254ec6a986830b7e351a2f0c0070a82182c6bd8e4d16e21034995862d1cbe2acc48c86a3253e216c42c87750ee60f0c3e2899c85c73124337954305c60c5eae18e4a85c7182c5fb954307da20bc1f98d931c9a103499582630c4653549ab8ab31232246c48f89210bc21c8439988f5115a253c21a93f10caa1f1c05d85bf28b6048c13f8091062e0b8a337c66f2b763542337c3f307da182cb578d93265624844a7866f0ca9086e2108c150e2a086c2ff83df2ca90fce0758d911b6e10341cf83f31cb9176e1cc968a8613176c1fe83092c1215c23cbc3a31a1d1de62068d928e734d9c2d780b6860f0bc41368401084a06c4a8d899b2b2e031417582e7029a359418385fb20791c5610d82c10def137cb2a46a7aa66489c69f468f9aa20dcc72541ff800e4a7c20d8263086a216c42c827f03fe1f243ba83172aa919ce1cc95688cdf16fc730444181f21064220464d997605846ee4053824a014a325c0190ac517ce20892992351172e3a9864503620564310959d09ae40249b286bd01be07bc13494dd08ee4d9a2e4c4850042158a2b7c56f2aad001e00381b7114915be29493168847108c40e84ba8a731acc163450b8846205443144fb8aba563a007c40d2bb9001e0078007177d02ce05980228977190c45a443fa53e050221ec0bb0276220a21dc641035e135c4ee86030d2e157c09f44398c8202b40f343e582a64c5a1dfd6770c9624621dec5f32a39050623a885b10b21dac3ff8140850f1b740cfc16d0e0d002e202800b287a1de444140dd81ae0374011416d8d621abc54140118c46135c4ee86972c5a01f401182c7015e5232003c0070b7e2e5a003c2870d1e001c3418b3e800f12ec003868f050e18b4418843f087a2e1c30390e7077a0ed49aa8b30800f0a1c3478007168e10443168831173a10fc21e86071532439c4c183b52a81001e143868f0c5a295425d83e5027610ec00386f7142a223439c400b80b246d48c08a82800f04ec3168831087210fc21e800700161824326897712f224044a584fb0e422a0ca828faa800f04ec316800700171bdc5b640078c12150429c862d10621a9c33980110016001c33786510f6a0efc4bd839907464d1440789cd112e22e404d816d033d10ee1f2813b050e1a3c31686f716590f9652a82870d1e18b444180bb0e2a10ec59c85cb164e28242a583e5288622cc590443b94aa1a3c14387972a4e) (ReplayFast.packedGroup 6 0x52e4abf88a5104e0cd2452c0151149230e1d6871528aa07cc0f28625106619040d781e103b6042c12088a5027e157c8d385b12afe0c2c1c148a58e2a515412083ad05b2036c44194d700ae21d442382ad0f7e40cc702878f19c9209e2af8171104e236219ac157066a220c3b580d519fa102421c423f8c9221c432481f3114a19040d788330c4a1c5416c88c308a60eb4324871528aa07cc46d94b92afe21d4a2a94b9047e1f3c20081af0c921d4c46e817703ba22bc03780db1106535c02b82ad0f6e1efc2988e05206611d4b0e910c91bb30541e88d550f6e14c4a0983bc91b719240f981db027e042c06d82411106535c02b88750c921d4c15687bf086e40cc702892108be253cb0e94cc9187157c0b88603116a504c29088d9297255fa45ac74b0b6216cc3ff87b4866b055c44180d5004602b419a48a58c5a114c21b891912424a7c4a79483299a194c3ff85b32b2a043c3b041e584da10940d7871503ca22bc3e7817129d907fe0ff89fa91471574975481581aa20520f2c401035e09b420f82b910ea1d4c0f28a830d7e1fe241fc5bf1cd5209ea0985b08ff70c2c45747d39c76112c73446879b8239ac72b96b30b7e1a1a38aca830ea621d237bc39f0b7e1412337c26d05e20aa22fec7e3194915b661d853f1899159e09f81770acb02b403786f689a7008400a8156835b009c09791b88227092482290b50226440a0acc19d035a21ac0ac442dac5e1df20ecd67b110506a6640826e82b307640f58e03189206740d681a903b2219c73c841102b2322c6a8856d1cb9056626b86390c3a20cc0d88159239e53b42b38c8b1cba10ae1f59586872710140ac80e10eba50fa0ecce03035a06740d48867111a07a465d8d51085a0aca0d4ce73033a06b421588671c0631240d481d918fe0fac72684110e290766624819d035a380c21581a9189206740d681d90822577464541d99066219c64683eb2b9e577446188bf077620fc47b891b050a06c421b8d53073e17f20d4ce4b1cba07a443383930a8606bc31c88330c1e0b6433781d9086e24749a28919253e20c465d8db7035218d49a3934b028e03bc3b5853309a634341d68901034a1594915466f8a8620fc65d863501ca377422b8d510cde343448f88ad2a291f1e1308284885710ac73947158e2a10ca215cc491c061f1c0d68c4908561f4cb108d908fa707a465d442b833a0e4e4338e7884034d94b4d41ad835a39ba0f8c4d726ca08020d6c82703e2209c2158393035a380c3fd862d082206743a8862127e219143be805527ae53243b587830efe216c12d89ef0fa655023fdc827085606b47018393033a3124ae188651b2632343fd8d52904f06741c981ad03e61ce63a88a83080a06bc31093f109ae19143be93650d7a07bc39c882688570e4c0ce81ad1c06312444685cb08550d9e1b380288857322c2158cba91330fa49aa466facee35420d6c8991c06312433788a306b206b432a48a39306223c21b83a31a1922660ce839310ca39e2431c7910045205606d80228fa70fac1f38c6c87270e4c737479788221834949439383e6380c3cb87d31ce631246a885dd0726392a2eec3e90a961824064872f10c653d42ee850112a2223c47c881490c70fa44bc898311ea223c40ac285077659da3e9ce0318921e5c7398d911aa21034b3b8921129e258c338428581921cbc142479783ea1e5c43a47c9812a0e840d1479783e6562c3cb47a38eb21d1c01447979cde21d47018c49033a07cc7398625080620cc3d18797085206bc182918f12c60f841c796190582411c98b479783b21e5a3e3cd911c96003c64547258eda1c943d347a390c61e5e4b183e08ef30dfc3e9967886c30d844f4442b88562262396c67d26291ca630187d50ac51a9e95293008bc32a9c219456788221de2191c88111890a7622e805c84bb103c451419d833a39da102c0a5206506ae31a840f018618541f6889529aa10cc398872712324a7c8e0934b0d9e1f14396419d8356380c0ce820504ba0a74191883f2cee10b621689188647354c98085e112310a761f6832312364aa4434829d1ce509760d58205033a159c7018c4925de09740f487971232246c94f88bf2a6e570c646841119124ce493987288d1f1844b58425d9aa607a45268c60840b3124701819d0356159c10286a70d1e0ad412e879d0f46550c72547a388220fb42198919253e34fc5608c9b0c2a4d2ca79889529aa1c3c36787c50e621cb63bd89a711b5097620883ed189210cc48f88ef12364aa448c929f25461f1c3b287c92a7234fc657872d144236b49a594f302b603bc3b587ff25b60bec67d8223012a0e8c12e87a324351f1e1f687c72a8637441068cae8f8f34a41068c9a8d1f31240f4868f11691a9e72695431aa5081662483ed10d208143e4881506471f1c219420590d231243e481e90d4e22d20ecc39f1b6d067662481ab1c06159c191820503b207ac394876b03b253b40ad819d0bea246c3cbc43726021e5a0cec3ed191a31742088095074610dcb45891d0baa4d14a6a819d034615ac642484988b61df2401c7eb137e22c2394c10f2a110ae641b933083b307a441f83ed0866246448d92a3253e4aa4afe81d90e421dacb5885d50c22216c73041d983d257f4a84872101de5ac42ea861103b232d2102d2ef03d6109c31d883504da06bc20080e12a4e))) (q (ReplayFast.packedGroup 6 0xb1c0b689428067077402e834500b619240198cbf2a76472c1e78813103209a409281f310ca04b421482150a2a03ac02b8769055a1efc36143cf8f0e555c97c80eb09a500cea15812d0c9207cc214958b02f2145412283cf0066053c02b80590b4a0e9c11f91ed245a48dc82e86d904924e1a1e7c6490852555c0bc84bb0422223411cc3a7047e237c91e41dd8c920774312805b047216943a187870bcd08e632481dd0c4a016cac184ba83bb10041e781ce82a7188c07084d703b9047646a8f8a811341ec83f879f20f9017632481f30112017402d8865023a16ccac58153262e52e410a85eb047e0e9c46d82f904711ade35b860282a7189441a81af03b6251c06d888300ae054c2d5c8650802204c40c86be823b016c0448865111a086402e808900b6047498b94b9042a17ac11f83a711b61e2208ec65512fa22b4044888d05b2016c02e84fb0c4a18fc41a81af0c9203bc08581db0b5602ec06d8815023a251c2af808b0cda38140b682bc8b57016c02e80890b56220c0ed842910ca189431f8835080206bcaed881d12a21e4c33685150aba015c35fc7a32a5116ae02d81db111a0b6427d86250c7e20d420081af0c9208fc1d385ab2aae19b43c9855d113a00a491e865f91b605b470245ab90ca100440988190acf0af43d18a830d7e54a227dc747052a2a0a02ec64900ba07ca108c2030f262a0c3d1885d09f50176044805b085222ac44682d90a2a036c108814f11b6017228ac56703950f4e8bd865f228508fe3da83d31b8d022632481f3047e16ac996874300b6022465f87b48113016c3a18089085208fc3b485ab0fde1e742d988510c9209e4ac58787197e12ec12283a71026206413486992aea1cec28a95948e774914920924323d61c3c36981fb0eee26944cf88b90e761f743ed8db2904f16fc6c347efaa761d0a2fec5fd196d08662a582188f6b0f4c3da474982f605cc01145ab8c9207cc02d8649085216ac11f874907a612ec40e87b5873e36823a4c23f0b561d0ca9d84371242253c32a85411caa36c401f8e448e87192443b46879ace20a46cc46858732379a2f6c3991acd16ae11f8da51c22166601f8dfa89e7369470887e31bf508fe02d864909e502263a1874f057a1ebcaab405b8112016c62941e586221a14a45408980b60d1432481f30b32016c0448c37299a260c44787b50ffe1924b748715047e51540f285ab183652e40bc810b075a5b3a2d5c41107a610c41f38c16847f166402d8089186e53344c1888f0c925ba4455928d183652e4210813f0216036c11f459980b6309a2b2c5bf188d14560ed845e87a331443f18c16879f08540f943458b7e310a19fc3d72a590cbe182838c865b1d6c3a48028822723e401141038c16181c6224089911a1924488405b8c9207cc32081131156016c0709527264e243c19681e707a251f4125848100b6549c08980e1065a19240f9864111564c9c48781e707a251f412594b902060cbc2e980a52bee0222197c05b13ba0cb6089805b264e19240f988ab027d077628a937d0a31016e32481f3022622ac20081dd00b6070406a80db004604fc0e58481079e0cb438a87ef0fe221d40f78530864b174ca3485a9136a0c92196d4b9090219041d595af068a15742d84307a6a616c202dc1dd0c9207cc08988ab0c8210042b28883039e1c742f48307065a03bc0f0813f04220cbc2d994130b62179c371805b0efe0cfc1eb8349005a017404585230a82395c2d887ff116a479c6b4452391da195219fc401035e266cad18268865f084420081cf0bd2221419f80a500b90cb63208401039e52e40f383cf07a24c6c2918401039e17a444185a90b561204196825904220d22183c401039e17b444181af060e040c22b8211065e54a22b2c1dd0c9207cc08988ab0c82053c08181cb07a221c445584010e2a4c2415482b10ea60be219fc401287a0cfa24dd42d0b9e126c92b432f9f9255620eec1130c9207cc455821502ee077411f887080b71e6c02d8826847f06bc441814f0e2a01bc19788ae842b035447841138c9224ac11f864903e6044c10a8599128253b42b245d1873e10da2ccd41303e6190416c87150b3216c4abf881708421fe40b68e0511b617422ccc7150c4a20cc0d785f90aba157c3fc816d221e381446d813e842b192410a88708acb1a1c6cd4215847e19240f9811329da10040d788330c4a1c54a2a821529721084085894701b60eb412081cf0706015c1eb95b110e908563248715107e53b4320957f11b216ac2d6855d09023ce43fc88a502da085446d918d1a31044e324817902ee076c2b2811310e2076c2b285d30b320b6446d884b10e9044e41f864910e2036c1d381e50e2a236c4419455221a015c97e8113108515960bb81710ac925460d7855f061619b40e293629293064491e4947827e157c8d3874a913b17a42af889c92874ca402584cc8d0f10343434103884a040a4a0cda91bfe385401fc147007d24fe32a9441024508fe324823f12572234488d53b10e5243e0bb81db015a23e6037947c847f08fc47bc6070c1239122f5c17702e201bc2f548f181b602b2477d437071917ae0b88401015a055c06a81cf0bd602e246ec6ad0545236e06d88c38096220a452c15700460354441482784e20ac211fc23f2dd10cd62fc962c847f08fc996864903e6190438a81e51186) (q (ReplayFast.packedGroup 6 0x101404f81792bb62074a5c83e50f1a0b6c16c81ad1c0a0ae40b682168d331cdc5594693881a59da2d5c3e913ad1696b1c85ea88e325e4877897c83c3357c6a183591306223c9468d2a819b14549fe409f8c9207cc06680330c92027c082810b03c203ac05b8871280a07d41a3c24b11050786238809f819a027c23a864903c203ac29892c510e21e0c3d7877f04b50786066809f08ea192431e803310ea21dca1781f505b207841d585310996080c1a341e18c4a18f48a8816d03c25474349955683c31e34a75825a819b19240f983a7047e027c32493bf0e8e00cc06680ef0b4a1a6443881f5036211d40ed81e105b206b426587b90b5506b63128405036218f428a9405027e220c12484dd03591a6623a863d0f0e0914aab928b057a1a6438187c10d764c7c051920323fa47fc63e92068b4b0334238c09f0c9221d443b942f03ea18f416c83250c4a1014085870d077b11d426540cd813e11d431e8649019a4c5c0fa887110ea14c49a987af128216c2066c09f08ea19249df87470c7a00cc0b880cd0a6214bc3d7877f0f0e137c3e78870819b05dc0b881b108ea121c9df863d0aee21d443b942f048a07d40668325a2a2067a066c625080a1c341d3823f23d2441490191fd20924784036846f08e224f449d9207112e2664a1d80cd241642e4a8989d121fa476c40f409f8c9207cc2d28649124a0ef407580b710e20c94085809f0a2a07d2192c1f50ba61454192809e8a2b012446143bd924a06c42d28649077a24443dc851510ca07d42d5c63d0c4a2a0c0b6892b0bf214842d585b0925718f484345158b4a24443d989250c921d1c43885150ba6318a28ac3a7047e1454b0d920092230ef449287470c9224ac488938b28d10ef649285a50c924c5c0fa887112a21ecc3dc9639150611fcaf885d3077925463248925262e21c40fa85a50e8e1924495853128d21ebc4a0d3c7150524ae79c8910924b271c0bb85a50c92249407580b710e2027ca158049110607d2492c6490e8e1694492887102ee05c49df863d006624ac48887b30f7214cc26f84dd0f9f09dc0fa81b1080a2a0c3e7942692573ce497e87830a6124461d38911014a47ba492c63d0f0e10a4aec45a58c9207cc324887710ea4efc0d8942f0b4a575c0fa86250ba60f94a1d963d18c5169632489c710ea06c443b93bf0c7a07d431285d3107e167c2d286030a3e555a488c23f074e47fa487d1510e0923e69e7801a8e8f00cc179400984da002237fc7470dfd23c6b12876091db1dacae54347ac260d1a44ec04f08d11f9e3b887e6910320540e093628e3311d488e87188e0b05b4382471988ea18f4ae5889d26a61c6240fd0552412065489b4817989e14fc61e42afaa4e03841574369902e207c1b44823904616b207ac6dd0e0d03c62df8e4480a703d40788880801308d4029800907c51cee03e92fa80a70c3411b805286d30da439d46ff906a1bfa36ec47b0dba16b246dd1e91572133a1a3d4d712120d1a31fc63f2bb5236626784c90a6f1acc9bb432580f618f429b855d0649235632a86530b8618b471e4269861e09a2411c55d1045229631e95db103a5902451c63d2bb6207445182c6910b1574442489d88ea4b120b9c815038205cc551483f8c7a14c4297947309ba20fa442c817144920fe37193a8902716b42ae93b88fef131c26787ef809e471a1aaca95185e066c1aa47db8cf23cc23dad04f032640aa3cfc1b326151e6e89a9201031645a238cc7190f350abe15482af225d1ddeb62811102ad0abe15786bb05511d1e2fd969107c51d0e2ff962d000102e60118815017114de44285370e951ceeade80288d872eeca5c465f895e128c83442c5858a2a622f5c4c7009e133a2f4c24902a1179e0f7847f257516ae36e95f08b3711d463145978892145a0a0c5b3028115be40e83888acf20741f24539a37e0ab228ac5970add13ee1368ab0887737d40638c74829716cc23a9497107e18bc207814b1249104e99591b11ac50f46951929f1b5a57349a543cf809e4e3a19cc3d11885096609f8112849306cc20940338066580a089c11301b2008a11cc4cf09920846359846882a720d413687f680bb11d4b1695df0a72133a02dc1532a4d00ce019805b00ba21940758c51188600fc60b40338c9207cc02d88350c9208e42e980330393188c21d403380b61924019823904224c5c085863f035e09240e081c9102a5ab426e8743057a0b640b68e411c09092611c864900b600cc108881910264c5c082810b0802092412c874309f6159a124c05b0c9200cc11c82110492015c2d588768493192444188768423504c98b810b085218fcaab84bb0b621e343c9888d05b208442ae855f0052197c45242398066016c98b810b00ba0d1441a83e504920ce411c874b0abe2052124c88d0e8508e602d83e5103a4c5c02e8835080206bc19c874b0bd2157c4a381cf0492053c2438238867306bc2ce91a70c4a1d0a0eec7b72aad00ce02d81dd0066166c19c8cbf079d0ce632481f300b600cc2cd86490ba6504c0ee812d08521454aab84bb00960164265821582da4dda019c03308ea121c0ee812d00ba0d1402d8649042a20740f9824984f210a4ac58515048a053c025805700b20e9c11f91ed235a48b491b905d04920ce210ac03303ba04b402d864903e64bac2ae847508521454aab84bb029e) (ReplayFast.packedGroup 6 0xc3c4cd813f0396242c149828d0b9a5832117c76b12fa222c4bc8595068d086e2a087a10b721824315864f12ee257caab87ff1b8e059ca368dfa80630d6484d958b08a6182461387a10b721504315864f12fa22b44bc85950c8e10a404f864903ea189416c85cd045e1e4c42e8fd71fb64974018878f21a2211c3d184eb061a1c543eb40318176036c06a81c1043600c41e943479c1619cc3ec86690f4d08be3238429036220d4aab850b103608bc54187d90ce60c143f88446802f005c00a80db068d114e6138359013e192443b854101d61e842dc864909e617343b4927a85b70b6c229471d82ce058c5f54453958e555a21ec39f07c10d6621e8453013e05642a094b31306223ca9883591a310c8e2b886d50f8a0c8a229cc5306b3027c21e84530e3a580c3b183591306223ca9886090a822fdc667476386b2260c44795310c1215040ac8c391016337c1ac8983111e54c43b196e910661f3e0d7845719a51d8e1ac8983111e25dc47d86090a8230e43ff84110c920b541d98437071e07cc07fc3052c320ff421080ff265e05bc0ba822300de0afc2d380ef0bfe02e2181c30311611d1e4058c1a8e3b10f404f8c490c1216e4a668983111e54c45fe456d988609bc5f444db817613ac2b64453887a136c1ac8983111e114c21b44db887a027c60b86090c5a0f9c1cf841112c61412190c3e70416136c1e08320887b384c21e8c271a6a150438e47158aae439a377cd3512ea3842361c79f02ad10f6613835912fa22b42a09603013e056432496e90e2a1f646748dfb012a0f7c21e81228ce73694b548dfa8acb027c0ac453f900e200a1ddc917194d0c9e2df83e083c310442078cb2813f027c84d853f0c9221d40f08565077623b484d809f187653b4a42815b0d860c9c70e45db881e19ca2b2c1e11be910fe087843e81971cbc06541e1a136027c0f0853f8f32043cb1a41e1a136027c01987cf03c214fc2a08565102e237c601810f2d6a18b41f495cb18321dac2ed4565908607863e7909b013e1bbc0f096b50ec60fa42b285dd1bca0e643a394868acb5ad42b28763806630246ad8d2d07321d8c1f046ef8f9e426c304809f03c20eec37783e91bd20e64a438921129e521446a46ef8066357c0f0c3bb0c121f3c3778bf700660782377c7cf006618241dd86ef1812159660e83e908160e642b284308ddf18b43298983111e30141f486ef116b0e6460d47cf8cfe1f3c421c5412136027ca4293f88f9f384c0198d35184e1c76304862d0ca625f4456951519d10eee84d96b5013d032e1f496d70776032a341c41f273517de1cc8ca68adb49fc441454588223312004c0030011113e6df92831a49113642183a127c910fe3c58b768197529406588f2866b22fc29542e38b861514171414b85b64a2caae4141aa66320a078c43f1179027e04f844d089e15b407881410e3a052c36194cd1306223c3418d810d2600cc6a2414b9cb2388465983ed0b864f9a0a0c09f0e3a113c2b68e5701e215b4226844f029632c2078c5f701e2273c9fc40f1889e113404f856d0f9e00cc31e8475028205e438e8e5701e222d43b583348283113c226809f11c615b43e788ed086205043058e54828324844a78919253e395c31681412999238e1f483ed1a891b0e2e1957c8adb027c36142af88020aba05cc06f0171086610c856c889f138422748c3a60e23e22b3c1790acd0cfe1fd833e913316d447141ed8b6e07b23d0c03302b10ade1c882b68ea7103c4ed454787f2474a1efc5b927dd0b061ef82c085cf109417343bd81de1994a7e421788061d4c427409f813e113c2fb8e1d0a8e30ea0d6c6071131027e84d82172c060b642028625118600cc23a88330c7a027c21094b9035a56d426587030f661ee41d6921d2516213c3d08028842f192443a9603085200cc23a88330c7a0b6404f81792972207431f81ad077a16c43c6816d0aba085a476c3991ba91c66ae587190dc61d82473c40d081e328240fc40d0822103c651444f8bee1504226844f0066314460786991809113e2fb854127f2207c43286090bee150422680331192303c6298c050c5a0fa43499355089e2462464c40d0822304a461c0331066027c05b8421035a52e240fc5f70a7e1504626444f8b6610fa0a5c4110296113a3e7c40d0822360a078c0f119f90c1e31e8306889f232467e80ef11d911366fa85f70a82309a191c44f089a0c8a3bfc7af15051a6620686988bef17dc84d47479242253c32a85bf1ccd17de2fb864910e217dc361c6490846027a2fbc6c30e8e17dc41986490066366c208862d013e1084a5c81f510ea06b405b8d790ca6260c44796b31ac51596490894f0aca1952361c0330e8e17dc41986490d8618b404f8421297207d40d68875016e1dfc490894f11ee194a3bfc40d0d265acc69246c380661d1c2fb8d5f0d26395c48f8921115a253c32a86c30ac917de3a385f71ad235d4304862d0ca625f445680331a3a302c361c6c3013d17de3a3864103621924019809f02f252e40fa8df10c9221d431280ef106617dc6fb8c1f0c5a106c8af942113d61dac3ff80970cda0cd46f545f78c4a03bc41985f7106218b420d915f28421dac3ff866d265a0b642ae85f90aae58ac23f858f01563f5c92e88e724ed17de2fb8d39180e30aa361c0c90d851d1e21488330c8206c432480332c06))))) (q (q (q (ReplayFast.packedGroup 6 0x37fa0ddc60d1ac216e445b875512f222fc2ca8e6d0ab2050c0dd85710176165a05bc6450362172c05b405f883620c43ce84e10c1a069c0ce8e1107f216e4a5d8cfd23ce017c4bc87730eea200410141298c8a06dc0d88279016e06743158129037a16e4a2392e7188d06f63158c550b72511a094c1b1036e191413c80b7033a09142dc841b1062098c1fa860d034e52ec67e91e700be25dc4bc89830ee6202c3998435117e0b3c10c8129037909160ce862b1b4e52eca238979066a3112078c02b1c2606c432281b7006602dc316841b01e235741628d4881e318b412280f1288e0b1462140f18c5a16cc1a2961b01e25122122cc511cd216fca234203a5520b3c42086a30e7906b62ad8920805700ac6b1802b181e00ac09e83ff1a4219240d68c69025610e439c85cd12c6365c17b8564835b18343cb944925261bec6cd88bf08160e3c07589791ace365c468867102b216d46c340a78c0e3622015c02b035a029a0fec3a7240106b660b8833081a04ac0d68c6f0e7222346de8d250a9659dc490894f04fe52cc2858daa835b305c30683eb252a0b5469283c31241029e0158c170056103405387a1035a36fc55993590e421504afe8db0835b18ac6df8c6f2656151c6d940a78056580c69182d51242253c48d92a91a4a113c6df80a71b62182c0fe827f012237046d58159106a0722015c02b027a580c0f8840d0b1204240ac862b187e30140d68c4282130bdc32288330c9222ac04f81c9068a4c9c26b85d3027e52e443a824517e6080c3c981088b131ce4095402b805604f41ffd60303e3223409540b78c420ffcace9663016e07c402493d6805704f409596030c921ce417b843902b218ac4b185cd081a16243038d491cca00ac3494589a6aa0fa46ac85658a96485a21cc73905ee4c9c41986491156072409f961b0ba650bc43a84392872035cb0641fd8d3207f209ec6490279156e4a788988aa31e7433f450b839205620fec40d03f90f0e4a780910f4107f63498919123624845468ab3253e23d44a781fc84ff170c4c441fd8d460fb4305862d10b6520ca66865315321dd43b987c50b861fac4dc89bd10f626844ab81fd03f607e41e18551279a045413f45018c324ce2274c4fd09d101fe55c824100fe14c21e3c3c72a1513f627e865f060513f624e84a9095641b2275d07b2572125c83844e997fe41e2273c08502fd136e0c4914489ab04b49cb4169a1fe05a488a8191204111c61e389fe84bf097ca554453ac0a1d82223c1632b8d104e47f93d887ef16dc38b43b587320ed21e9c9190bbe55c21dbc39f25965aca1dac411124503d607a870a84e309c4af043b387ee4aaa1c8c80909ce457217fc40d07220bfc51a85aa87630e4417f80d286b314cc29884df08f2092a1a3c5c72bbd0c8e20187590d62213a181d25f24ea129483d42e3875a1a0c1d542db84da107c3fd42c186561c8c4f24293a3f647fc27890b8851b17544ec422f835e10040a9421b86c60b6c13b412b91ee004c09585650122260c44795311a010866418841b23ce24544008807060504ae0098df4805f22f401788c081ff092c0e7402f92ba069c01740918c562392009c0ff21360d6404888650c12027c00981590b7218ac3288983111e25dc4af812b043253b48c5815b0ffe4b1c43282e31cc908661498d96825703fc84d835901222194b0184050c12027c00981590b7218ac3288983111e25e42ca88350c920ad4206869305ee5acc94684331a4a34ac1db83b50b4e0b642e68d49241e156487384db09d242f45fd922081ff0d6484d958b2c0602444328609013e004c0ac85b90c5619444c1888f085220d410c80ff1b2e08bc14640ff8c1205642dc862b0ca2260c447840d2a625acc21b928d08660ecc1db83b1076a337c1c784050c4a18242dc862b0ca225dc47d8d1517fa04ac00b85a7060a03fc8fa82c1070504ae30485b90c5619444be888b0e4a22b44bc859512ee257c5808db30ab2439c26a84db283224fc07b818f032a5a8c2c6812b0646144a048c64910ee024400983590c12027c0ac85b90c5619444c1888f12f24aa407585d1089d024600983592136182404f960302b216e431586511306223cac5821b106a024411786868437562c04f81590b7218ac3288983111e25e495480eb043636642098d8685c754c45fe85dd199d0a4e69085dd181d0a362f683e1181d08be6cb8c0f2a620f843e7839f1ac5086e2dc862b0ca2260c4478091aa624cac68b4031881a5aca009c03106b2426c61385410c12027c0ac96dd0c5619544bb897912be252c1178865002653b48c5815b0ffe1634a3685e31a5e0324280872f1bf1004e04f8359184e00c40ac96dd045e2194009876b0435004e04f8359184e426c01881592dba08bc43285410caa25e44a5897712be18ac30495570ffe0a3406482e3288624fc0778091011a4c5c0ad946d0b1a178c2ad850109fa1cbc39a9461166a35bc49380f300250a361ac909b2aae1ffc04f8c270062580c0ac96dd045e219417b85410caa25e42ca897712be18ac32386090c920b642e68d2f241e3df47bc85590b12439c23584db09d211c2117c5410c561bba10dc5411c1634d439789ba8063114c2018609184e1e842dc85410c56193c1ac909b085206c404f864910ca00c4b01862504361e4c3c6885d045e080c00b825b0f46) (q (ReplayFast.packedGroup 6 0x3de82491ff023242e2078c40100de205415440eb8bfa330a069c2f100121e2c0868b76817b18e4301409f88220efa048c00701f502363a38c52807f001c3ca40338c66268a018c00710d6219470440078256001c84d95c30a1500ae26b9494802706bc3c58012801310040d7882d0f160bc4136841f0572154411b8009024a0aaa009c63d069604340464007ac06426c095850b0e72001c015809f00660f9c1cf8013104e0ffa009c007213600ac07b8446800f19240fa80070c5a004c095841b213600ac28580310ca202440ac803f0ed62a6c4f7888f10aa4cb201fc64503624d9c240808c806304ac84d850b0e7254ec003862d00262a64018827f09ae191420d802b0bb2182c167952f1c4a098c1f7869307620e7c34b89191bb65a2c069929f11f610843b582fd10b2532407887ff01de05bc4774013800e18b420d8977253e216c3b5909b0056260c4478855025619140d88649002654ec39c94c9021602340ac8805007d023695d862309ae1d0c124847f0c0603742ae80ea807f001c316841b12ee4a7c42d876b0256426c32292bb08d65324077802b1306223c42a87730eea21644bd934512f216544af88fb006229a440085992a5e2d0c6fe8d37028e144c9428263034a05943f282bf0cee23ac4084013800e18b420d8977253e216c3b98775213600ac4c1888f10aa11144bd934512f2165447a812b0c46135c3228031002606c459a8df90c0e16fc01f81471c1a20cc44686031a66155c13183ef0ae615c43ec87df0fca2a0c462872126260a0418d8a3d222500c6b0180310256001c20d862d213600ac39c8345035a040c3464031800e106c316909b005600c430385bf0a0a1f9c6124031988215046104007a13600ac003803f01ee39aa003c64903ea03dc0038e8702561ce484d400783fa426c01580f7000e38547368e85073e0c9a003c83301ee04ac311909b005606c432284d7111a180c2ab800702b2072419480311c1e399c71c840d07ce0e7c228403181ee0ca484d802b0a9619544be897b130622b49a2888f006237fc6f78147147a0fcc1ca80ef29723722003c0f70b72001c3038dff087a399a003c5b901ee02444bc897d12f6260c47a859511164d1444780311bfe383c69c814703e215c42a5826307de1f643ef808d15061c8405e82810f4e0c643b6876f0342057c003450b81ee19fa282c3e70ded111e6ce803f1b1500ce0198d73007e35aa1f0c771088d07f662980f781ee426c0fe802a87af462c3cc83d683fb4bbc09541f18c0e22642ac85b510f106b6614803f184103de32481f50a0a0e7c1f3812b01ee219441a81ad1cca313430381470b7e10dc9f3891d124233049a2894f147a22642858e34835b14141cf812b01ee2194189883503e2426c0d683e112c60724b0d41ad8c920d1462181fd086e06b40ac4505984e4cb46fd814701ee2194705854b0caa25ec9a281a519d107f641a92ef03920bdc2e9856703f9092eb5c812881ef580c07b909b049604ac977803f1bf604ac41a8d8718864cac490894f04fe0724711424b81ee00fc30581590122260c44785d11bf503de09580f71986141470883e7073e10342188921129e580c07b8cc3049604ac41a8c5104fe072471d424b8256092c282d2ef1b31092e7088e770b7218ac206824b0a0903de70883e70c9218bc44385db1cee108c6f3408d811a03dc29143d787ae0c7a2b2c40115110c461888c8a8ab701dc0bf455185e2278a2a3c831105e3a1a188c311192915061f385f28657202c19543d7ae020f5a27ec5b309f914d6b0d904285b706cc16d44fb836213ea02fc13700bd05562eb8154897706c44a343df8c7a19b21b7c94302ad0da61b7836887af0f5c3bc431986360c641ef43bb998a0eec65d444f9bf6112c6f6443988f214ba1ffc62d07fd0e763f18e5486430e74190443581ba218a1ffc4110a090fd633288c326a50f0e9928a3886c310342088c6a866b245c94b8a50844f089c38f432b86c2245a188c80b18e10b3e30586071a950b168c5879905831ffc1ae4277a8e61b9cb15424b8c0e39a2107d2a5056500e601c820e848b277431e84d70bd1086e19582c10e461a5435a4219a07253b2108c49524dd077e0d881de840718948e78a82837b17ac4c741bb904616a20a5c67d0cf220aa09ec94d206104a641a86430a69041648c95308027138400940eb80d64fc206bc0af004502de46792a311fa2464a8640a788ea577c10884ce813f182c0534033a13600ae019802b1ae1017e3ea8310806700cc0158da48067017c015809f006603ac32481f50256191c21488350362135c4fd86232a4e12ec301814d2a49027e095864903ea027c05b85cd03620ff48c7862301d60bdc323887701ae041408581db2aba092c3a2955d0cf6052c32b81098b5e05a206bc64905ee173432384d7036220d4311860302b216e498b8175026a037461390bd2212045490b40b78c8e135c0d888350c46180c99383fd085202dc082810b043502de323842903624c5c8aa81352cd658cc3c682771336158a04fc0eb05ee191c21488350362192404f88ab03924cb499384d70c46072c2e99439027e02b430185a101ae12ecb06810880bf017c015812b027a04a42a880b718e504a609586490e7221d2078c13f2aa1017e095867f036e02dc01580f10252067402f81bb25ce) (ReplayFast.packedGroup 6 0x36b44e289cb1172014c004870f028a3524190820a828f08343f1800709e60e546cc88691d0e0f4c73b8147081e0e846d680ef06de1e2c4fc95cb073a029418b8e3a87434a8c4cb4395881e03e4b598919254636b44348e8686df08343f184f307a639dc269839f01de1e2c4fc95cb073a472ca708e3b075a1f4c04b9056864b217c19243299cd2083400384f30f760c964348e6a8633083473483251cd60c6464387bb09e50c66279820d0632001a192c869000d0c6644381e901d5083660b820d01d6001c18c8dbf1b66184427983ed06de0c9463781430b524a4c6b195bb1a490c9610680eb03d2001a106c0070c720c646df84f3064a31bc19483ed041a217c6d08d6300123494980954312320f446d8431989e60e54075840f1b7e36f46d9861106324ce469280c3112a5b2c6d84395800e07a418cc31918dd0dbe208832990d23702192cdbf1b6613cc207814328f50c666d984f304de22fc48d9531060507f631a80e4807f570c1794031855613f4494827f007e0ca40188394807f07f40f9827f10ca00fa0fec091064d00fe1f780ab02b200fc37c403187e607f4018430785e24bca108c4eb0aaa08442a990728607082c68b42ff8cfa235a120c98b233908b6095822c842f0c9c1d082ce841734243f18cda817b186c26b80bc83fb29a4055815883b335241058db282fb1e6c0be9115032644c20e7c1430b5505066a181411ca907260e481cf229e064481b41cf8326066c81441c9a2ae46b40c7903a837f48ac91a848f20b505e645a8c2682e31984631411d88025a82056c5c1230902ae29185210aee02ac42880ad084621dc0038769074e1e743c39255023a121c23a923924121ef4928870f0da226ac236411d8ba614d492540ad815610a40e481f50a460aac290864110ca0b6405685d30a6a243c2b383a70b5e48f40df854303f902b60fa81c905b2189420280ab085220d429081b108ea04740bc817102ee076405685910dfe13341b78515039e02c401140ad88ea137c0568515099507660fa886508521904192411d83ea02ac0e482d9023a4c5c23a8625106a19040d884cb02da076435b852c83b320d42fc84dd057a0f7a08ec1f501f6148c1558437123a4d1448f88ad262e03bc31288350116145408d84bb017616cc0ec40ab839207d4290887510e20b640558217075a047210bc21708ea07d431288330362076c2c884df015a1454425411d855607d443a80ab290a11d424381c910e20b6429185210aee0c1c08585272b6a132c3df82411eca47ec8fe8f6901ee41248f09579012a3e04a3c919306060c649d982ff0239149e18381f510e214544c7430783ea21d4055847510e21484a5c83072b9655fc3bf421783ea189420295df0a2a1c344c781771a6102ae29a85d303ea21c4312840510ea148c29081b10a4e2a0c10b88210e7e1ebc90083a708425ad4a5c81792aba318c15c847f0155149e29a85d303ea072443882d90a460aac290884728aa16e491692490b8655fc2938177035a025c344905c8a4f07d429182ab0c8253b40dd80cd1e724174293809707fd170e0fa86251066072429182ab297205e425d91730a2a41745398097038206fc27c90c48b7314841d641c983ea16e49df81c88b7307d429085c5074e188c29186410362174c29a8f99005615742dc886d25de21dc44682f7240116e626b887510e216e42e145c589ae07d4a5c81790ba6229443a88710ea2170e00590088b7f271c80d45b98e9a179c03545b5818e4c8a218c3e9142210c2217c757085d16be2d7922b245a12a491745af8b5e48f424f92468b5f128c24e923e8b570fac2d4c83d05a90ca604883288b4f103caf594b48b331c1caf2870a8b2f45c44a4905a8aa71554249908080c3018489085528aab13ac10884a9092241d2108c4ad09560842275c4eb257212bc24c926a8aa71254282449b8aaa33a21abc35724750ba62a9849b0b9e0ba22cac13502fd163635c915a87370e8c1cd8dc68b1348c492084f1219115ce2c996728aab0e8c1cc8cde8aa7126c2a984a1091241d22a9d06d092a496a1e4d18108c64ad41e4454f88224f8a29cd1f70a711536207959f2a950ee61f684110c620e8c3d8804d2d163b941dc93d487a716dc2a641a58b8e069215bc16114a20f4c15b454d873e051c450431b8636082c193454b8a865af22a0c4d70c724c744618532885b186c21695068a7f186c3be4413883203e42098ec8827b14fc09e819b0332407a29fd02d22e6065c88b452381f60e7c193852181220aaa140c281044a0fca285c4a10a150ee638787c50d4614fa003c0070771144e00387408a17001c2aa4505800e153a27ec0071cf913a60038e4e88a3001c2a94447800e1712222c0071b3d10f60038dd287ff001c6e543f3800e37121f7c0071bbd0efe0038dd68763001c7144395800e32a21a5c0071be50d160038dae8653001c6d14327800e36ea18dc0071aad0c660038cd88607001c67342cf800e344a15fc0070a990aae0038c4a8553001c6be4281800e35b213fc0071cf508c60038e5083fb001c71741f1800e38ca0dfc0071c3106b60038e30834b18d411841a19f06095c750416f821e07aa0b2d1cb00b20f720afc617018e06fa095c837107200a2021c3c5008504962908592820713a427e8103060612849314103895a1a4207dc0071c0d))) (q (ReplayFast.packedGroup 6 0xe5c8ca42e9817e1984282919709120ba425f91950076019c13f82ab0a86024429184a5126a4bb425386a50d52467ca5391a28a471b5436891a52342217443a451ba71212aa174c505232e122425f91950f3a0ba4874850b1e7624dc4ab82bf09de1ee48cf450b8da21b648d0806323050ba63ce848900ce045c1748451233e254c3d6937123421b4425245058cc212e42e944fd86da532a1abc92d196d0bd617a8357246e161c92643578b020d5a279c10300b204f204cc099014a13cc27e906909ea41ba27ec4f109f241f2279c099014a13cc80a84ef202513ce0528099203107de08881f6828f051c08144eb9876301439b8c5089970d7c82e44438dc600b20eac63302c64a8c4af81d50b1603bc22144bb856e37ea258c3eb0a9512be3fa8436890f100c35f409b890e026a256c4870de912ae243850488a3121c22844a9890e518222ac48708a9129e2439372888f121c2234473890e11ca252c487274111b6243846c88df121c23744a3890e1bf215fc487057d014e258805289431294029449f8de6014a24ec4a700a5126e2518052893314f402944978a92014a24ac4a100a5124e24f8052892312ac029448f8b76014a246c49900a5122e24b80528913125402944858926014a225c49100a510c624780528857123402944238916014a1ffc48900a50fee257805287ef12b402943d98952014a1ebc3d907ad080e419820287eb0e8cac94061892a01821f9d1d50a710ba601d850a84b70ba412d43df90ce1482017c60f005d0e4630a8390840706bc10143b787ce0eda128c12b04a10d7e24e8052858b0c5c2cb42b78b82014a056ce0b07e63a041ef83ed0732058420a88290bb624b448c891b123a175473992a3120e4aa49a281d32d620fd464880ad1b7a0adc1af95d51b2d02b607781611cca0b146ac87371ca6277462680ad00a50b160d780ef082a0fec62680f91b2e0b140a943f58f6239921efc3df1c150fce70583df10ce09fa1efc1fd1d050f460ef81e70b8e118214cc2990b0215fc8b543c9a2ca0a642c192148763014c052853d0b82227a04bc09700a50e862b08206872b45d4923819120bd0d9e2cf85a3251d04f609e8394831715842948366827b062c09e4125824a1212108c78904224074846439da12640b20dfc053089a0eb405281be8737050c6fd4395827a29cc0c6819120450e362cc810286df1ed40cd9132862f0c5c0cd85bc86575b84195818d032e40ba19ec6ed0dc2079a195d14322320644812410382061344029432985c6380a192c53b00a50c861fa82070cc90c6e73281431921062e0c58193031e409a18cc4f516bd0c5e83c8193205d0ba630e852085c716dc6fd429586360b3a144c39b0935084608b8115202106fe0df905920ae125491440998132014a0efc4cf0422014a0e5c589217e13bc861417585b220ec3ce80310842077c010801502ea072a0f3c4cb05d2014a0efc4d70ea21014b3186250362148441981df0c8209249b280dd0a361fe20efc521080a598c14a945510761e740188865289e1014b3184210c4a06c441981df0512079c30193650ac604c409b88832a4e0f8c1c682d721f50a262f8828901ba0704a6c42898ea2462210dc21b00a5093e225805281ff0ff407f423ba1a208748a141f189ae18e43cc918b063a14cc08694d083731d74201824f27e106b639791bc80a730d40f88e3d1bda10440d682e318f20fac0298e352bba10cc70e891912361aac45f85f5195a38ec2f78d770be61754a1a96e71a7602ec0dc40539bda0b8c63c81f11c7a06b41448cad00a621ac11d8e3a85130b8c63c81f11c7a37b420882891a764a4c3098e2285130c5c6f682e318f20fac0d6886b1c760a246bb8a4b05a90a260d6886b1c7637b40f88e3d05121eec6d5431785c631e40f88e3d1bda22cc70e42e3835a07c471e8ded05c632b402986ab1232016c0128d3a85c707a40d641f185c606b443488671c6a38ec61a83211c3a489c0f842e3862e32b41718dec862f37b40d68cad289a31e402d8d3b1c460c5c18c4321835a4bbc6bb81e918f237b420683eb0866246c2fa831990ce38ea18bc3171c7a103c0d68611267221a471a431787d2103c2f081ac85c7014c61a41ab882210aa029c053062e3872029ce1d035a103c00081ab1c6a5774061854318f238ec0d7840510ce38f4b108d7700a634ec136845719e60294171844d012a416a029c6350a86103c13c83e90e5e0acc02992a7135e246c077876b11ea1f1c19e41ab835a06ac4348e3c835738740d681ab10d638ea0d5cb5d10be06aa18bcdcd035a103c0fe8e3d10d2219c71a80c31c7509de20783ed2b41093e3be80df07910836208843082bb0dc4041815d291507c60f48c7882bb057437686eb04ed060e018883b10e10576a7790f106e2088c0ad838f02ba060c267820d03e2449c0f4815d21e2060c267820d06e2088c0ad838f1b9a093c7168c7b1bde0fac1fb8e26849f0cac0ac420d86e2020c38d865d2aae449a0f8c3b107fe0cac0f8420b884e499a0c1c371207105768788371090e060c1084147813a029403d84c6828b093c99e806923c5027e0a8811280a71e7404f400789e6103c10683e7000e0e7c0a38e6917260c641948c870fba1f841928d8710d239ac31a85db2d665a2c2a787531bb2246448d86cf02ba4a8c47a8903101e) (q (ReplayFast.packedGroup 6 0x49b4668917c8137340468b8d19199e08346744093873631d201ac035241e485c24a904e810b09b420f84570d8501ce26b962d1ece1e12038c41f04da0a92036c63725460ef46d64067838204f2032c151017a0e8418e4061856e0182020c51100810186127906a808f19bc1e2830680831ee4081403b99be202c68c40378dbe527201ac03509220d7c8254035a09a1284906401d808240d400e914d012206448cd401d808202448cd9035003a465425084c90122466c0209035003a46545308f2b010a02fc0cb819b223e464c01b909d09e2046401a4037825a014402380230162532c27e8912806b010481a8091233600748ca84a10336464c0ae9183032e447c05f8085007600d4990834d06ea12ac8d2895512a61b5c976880d08aa129c2db94da806b010481a8091233600748ca95df0941007601a919d008240d4048919b0d6600744e08072803b00740209035017e02448cd8119022e427487480fd00e5007601a919d096a465c00e8041206a019c048919b032e066c88f919302ba460c36c8037127a225c038809a806f010481a80670949007601a919d0d66010481a8091233600740cb915b223d007602090350122466c00e8491017d00762708035233a010481a84b508ba465c05f80ed2306093436c9193003a531c8d2401d808240d4048919b135a065c04a8093126a447c030889b09aa51bc87481b7213a007405480ce806b0104378803501da0c0201ac03700da26444cc8985006a0192036c0c1006e010481a809123360fec03686f114c23cacb0584a30d3a1a6c8d1919f099e0d9c283850d017e473c2928240806f1b3436491830cba469201ac041206a00dc01a8101223d01961c580c100ca460c076c041206a02448cd819b02ba464a032c041206a02448cd83fb00ca065c28e88110136447c15a834d09aa07042df406d80da030637880410122040a036c041206a02448cd806d2a0a01ce0cb911e80db010481a80912336468c34e806d0336464a036c06d232e021402090350122466c1fd86f102ba460c18080650d9a582c4c889851022065c1a6911f00b24be40ed80ed28de406c0f482aa80db010481a809123360fec37880670d96065c0cd911f2326016403681fb2c1501c601a810080db04b4180808306e23a7c972871b004609cc17340418122466c1d480f30082130c25b919d232e1b2c03680f1069a01c4060914d02ba0dd48c191a500e611cc49c896f2ac61f143f791a2818301c41d48041096e465c261919d0d9602fc048919b0a06063449d911f133254148d1869d113a12b435c87a5233d01c606083a900821384078834d00da12dc8cb84c3233a1b2c05f809123362984795914d00e2140c0c68127127a447c47594cf0486460c11982b50a2602441d480410986467425b80f3017e1e948cf8f670b5a0562078c3ab00d90306020804f11c101b6020804f0122466c8c981930332453488f8077025a4e5c9e2806d25f202d60f4852080db464c03680912336066488f8193229a04b402083a90986467425b91970d960ba449c9397038a070c03b804f01e24f14a37893b133225bc0118449017e0d3418283430d7a54142709429024e1c4c22191a52ac6199c3e1960b01820512036c0912336066488f8193229a04b402083a9096e465c9cb81c3009e01dc0118a611e5601cc036918321d2076c05a837725f101068ca80f3075202448cd8041213a07348cb82bf05d224e44b584470ad223a2174c0f308da0ea215fc0910752010484e81cd232e4bc42858d310019073603d866a8083465407980bf075202448cd804109e20afc8748075039a15a4a6b911e839b073422342bf817e13c405d80f3075203bca2282bf001a11d48cb42bf80da146c23741cd92d21152079c2e9012207348c982bf229a05748c18577001a0f341cb91970da603ca174c2bf229a0ea40e691930aee003425b919705d252221cbc577001a02fc1d4919508a242741e69197097a14a41cb919c88a315dc857800c857f0ea4048919b0b02465c25e919d096e46540e691932a22515c8c186cd0aee02fc0068529048201d4314866b213907362bb800d00ea02fc1d480912336298479583cd232e12f425b8529233a46548d082410d3e06643638629095a447c84e8995009602bc4ab80230262469c15f81cd09c25a021e6c091233616048a68577109a0032174c091233615fc2c082e923490ea6048919b0752465c22580be875302fc048919b06be0f648ca914b23390e5e120862885d30dd48a641fba7922642048c6610121049e4c5851281e714a48d040918122504c8cb40918b9a15dc22882e908d6079c8ce86cb232a02fc1cb90e900da0f34a298935127a4274475804905be460c0fd82ab013a3904048807702ae085c8a6911f2326011409383a910fe0d340798232872f0e5c2bb82e9233a1b2c857909d2746249c9b8846c88a30e5c260903508a2464c0c78195229a447c2908ef488a30e5c26090350966465c03382e9233a1b2c2e6857708e624f44758451097e0ba4031918306024b441a68521075112fe81a80bf21d2045c1554451872e130481a84b3232e019c174919d0d9615dc239893712ae02fc4c5827f0f8211447ba811921390e5e174919d072e40d41fb80be872f0ba48ce80bf092612148ca94f9232d0ba6282919705d240d426280bf07fe) (ReplayFast.packedGroup 6 0x22bc04283e2820309b4375948b083e0dfc1bc881d115e0216001810080e300ec20081af003200842af812f025a08bc038948b010a0b6c0018881020319bc4374071816a18dc37586ed0b61017ea4d813c809711d4263403b816a012c1d3829300e209b40f4803b05e2017c1aa80b503d2012c06992f880bf100409e80a1293656c201dc0b500960e9c1498071007610040f481af10de18ec0a9805f027a08ac8c5405f80be06040998f3f25f502ae115815280e302d4330804b047e02d402580710c72100430f870d00ea01ec3fe80aa80e302d431c840104da07a430f81af074a029472095fb0e1a01d403d852f1a6214c42ff815905a60f8cb5f82f4807702d401d81e9009607fc4338071016a18dc28a80a52bf602742e3807b03761b7416c814680e302d428a83a7047e219c0f4809d00f6198407e403b852600ec0ff807081fb05640c0882505e901c605a886b0c3e01c4191828680e30b6410d403b83fe0b6405a807100960e9c11f886703d209e407e86c50cf21b7c374847b02b20604330813d043e0e5481981c900761a848bc906523e6059c15140fd816a21ac0cf80fc811b023438e917881fb0a4c2688071816a012c1d3823f03fe21ac16c80710e0a0402038c2d9074e08fc36f8100809702d402582db083e09b40ff886b0802187c038827f276e047440a88e100fa0bbc10a80fc84ff02d4025807103fe21ac30f890d04fe0c8c330828785b20e3213fc071121a012c0ff80fd816a0b6407e4071816a0eb4025886b07120a1c03885150cc213ca038c04b080220cc0d78085016a012c43583ad07120a1c0ff82db08024edc40a827f014a01c403d829f150619843fb427f816a09ce20093b70cc2019a025c41f04e602d402583ad08024edc06a861f023a21bc13f87490add09fe05a8401009606bc0f4861f023a0eb4437815304fe0a4c09e898f07ad0a4e33080b484ff02d4185863b11c2139c1bd93430cc22364119c70b03bd0636119818d187509ce3c585508437133410d404b816a06bc136841f08020ae41a6827904fe036c02b804b00b209cc15893050ed20eb43ed844d295640cc18191f1236648cc831924f0d9a2372140d305016909fe1d6841f080206bc04293c507b60e0a13ec0b50cc2077a139c551018a1d3c5444247803a29bc1238253207d028e0518d4123d10936ac882ea8497040c0348300814302841a9810284872ae490e85308463025c24b8122844b040c357838c843303e41a78ec8840f046485e8191212901ce0f485c708ea2774085810f03b601cc103853f2a0e10b402a825883ef541c09484d7260a0f74396885303e24f2c0fb864a842f025ca5b42118576507a107c5590b6e15d2103c55f0ebd052666d8d1718be0524684418d864a06320fac3fb07b241320f9d0512432124490f40eb8922112c1af9066800f0ce400380ea824f049c0f98fdf07f63ab20f9c49107b23ada093c1271d65075e207820f03ad07b6224808b0de2040a0a5c41527a502ae0ee80a5098e17ac470898f108a14c40ac80ab10ba052c44e41dd814a12f40f486391c82077443587010e061eccb1c928b00ea263c85781ed0052535c9fa8a910ab61da444241dd9c8212f40f481dd02da21bc0f995fb0ab6280c40e88f083e707b4422853102b2217405541ed80ea42bca6b8a91075a05f20eece41097a07a4a4c81dd02b2078e2ad80aa83bb1e14975876128e623842ae8111040e58b20c1c00f1c2100f6287803c816b07d401881f2807f16dc621403183d2148401880b5007e00c405a928703d20a5400e4175875a42e48ff8115220902d60f480b5006103ee41a86470c0502d6a9380e10c4606bca9d888d25ea092c439403f807e0bea055c299079100c605a803103d213a2018c1e9042e02ac1d681830556025401880fb086e247c456817503ba078caaf866b05261ef405f41e383da416a0eec0a103c6416c82481dd0f7e1ef48199061070213d4a9a41e3aabe11620bac0fb03d221c40f4821701560eb40c182ab012a05d40f191ff095e1ef45af41e383d2085c05583ad030605d41558095006210840f181eda092415c3de84ef20c103ee0f480fa83c7390428a868083070aac13f887710ea150c07d80952b7210dc25780ef123a02ec98b93451106056c09d83f4815707a4167403183d20b3c0f480ab03d208640ac879d00620e94155821703c6060c0b3844503da0efa0f1d5bb29da043c81c81e30421060e1558095074a085c9ad8183050245848204183844a1e740c1422588520cc41f787f3064d08660f482ab04fe0b3c12181590432150c1a2834b087a0cd40b386f9046228ac3ff822523160aa210cc1e9042e0e9415582cf012a090c8ff905b04320be2121c1e901550116022899325da4c3c7b884a88483186ca144233892e1264729420d84fa350a0fdd22b247a128482d41cb878a400a0e2c3991bb102a626d80a88333066492e9069091a495a0ccc199094210c49344199a0e2108c83c419384fa403a0c6ce53093231320a2c35f092a198484141279fb20fdc7f54101824e040424a849320bd049e915905b093a48fa080d05707ee48ba07ec661020503ce841848924e103c67058d350e5e37d2076c49509224992067d27724fa122c93640c18866246c45f826f1a92140473440bf8b120c640e540b187d60fa463240a9a4ee)))) (q (q (ReplayFast.packedGroup 6 0x11dc009808308ba116c26b87bd0f6e4fc40aa80af1386008c05e85610316031417940b9800201040318a0d000a0a4c09380bd028a46fc81980b9055259cc00c91808173534400084d70156020c124859f07560a7c1d68421078e107c0f5940d05e64c9c05c41458002018c02084d70156020c4e1815d0b2605120aec04100c62834048c1f503e5018e020808325ea073416f821f295a01060dd8063043e3b9c02040638526067c87581bb03be1ecc29b4041833e020c97a90af03cd00164e180630dda068400280138256116c000400580c6004c55c86ed0082021c0d092c308ba00148d594ed017a0b340318ab9010e07ac21a813102b9004e031808703421bb40208ab908ce462c8d594ed00260872002c063010e0684961821b000a0b3455c84d7010612cc0488593043906860318083010e086c97a82930cd6040a048c1a1012101060318255298a0954041821f25ea0a4c35782bb00823d6215dd4e500c5095600282cd00c6021c0418253258619ac97a400580c6001415d425385d20074129825520a10b360318ab901560b32174c2e90039018e0cf80630375004e0f58013001621ba174d475209107860968e571bea04b401881e12d66246465882e7a54613dc036815885c30a4c075c4c901d50b7e149810285b7044411c41e3a146078c0ce42d382061c440ef40398d4200e2162c207217505760b4815d06a907d60fa904f07ee485a15dc21f1e960a02010d4d10042549210ed311033e0b840dd41c18a86031c15d91e4836b158c0da40518262599c9cb8051050106462db81c1032215f42c081630af632dc018945d043a535c162421d8062087409d82d320223b3c76690c1141a42fc6218e4509c613b448088bd23ca321a169cc431c8a031c64341c18b6e45c416d81c105a50b6e10e82d3a12e391427884f522da16348bb42ada9c6020418f40ed855a481407642cf8156180a11ec08309ae08f40dd42cba1261932139c03f04e50b1e65584131ae10afe2db8c868563103c2a242ab87d60fb464942a583ca246a14cc2ad26f6301213dc12d05fd00be2db802e828b020c154928f2302051400c80150ae509961548710841f143c140420d97ca083c5fc418985f60d4417c41458a0e47da079cbfd0746309a076c0bf1a8502a627a820c80f301e40768489091a0a4c93b407980f203b49368491015103b603c907720fa112c054c29301e501e603c82930892051414c84a120f901e64e180a904ca0624076813d043e015413d934d00f109ee10f84d70106164c15441899fee3eec359827a81db09940c49261052603b20c4c71104ca02a423f82a519a2472c8db9147031245fa152d1b700f301e493e4265815241bc84286b308c21acc132813c815302a4149908307b241f2054c3f7054a0ac4054871113860aaa054c3f707f611ac4e1858f01523f8c05e40a9a396118433c80a885630fdc1fd927685573f8c154c13d017a0154a6e867d0cf21722152c3f724c1086e36f84d7293e531410d42a39c2613dc655429f875a0cbc1d5404d8822013214cd265028a49da092c081024900de1498037053e46dc14c4037806e0a4c05291f702050a7e14980b5079e09f214cc0a501d5090612782b724b902d612080b4852b03ac02480eb03334f6c0cf40eb833203ac0cc829520d60ffc83942958332122424a9258844f204c3a540c580520314113422b80d2272406c822a822b145c3c78c3b242e045485e42738f1e30ea120c27307b20902139c27308960d7c92d427384e6497a143cbed18ae5774655427fa45648fc24d923c84e7108c9354241816a122c24d9256846f02c4b2e41b5810606d4969406da53e4d2c3b5806c83f707ec11b8495099508de82b8491245908d635780f4816b02d492e9259090a498a05ac0b524d210ac93a40b587fe124c937407380e602d20fbc1f7016908ae12080b4843f14fc05a41dd83ba02d20a2c145016907560ea80b480db01b405a406580ca02d20f8c1f10169086ea9180b482e305c405a40bd817a02d210ac42d016906960d280b48417150405a416582ca02d20f4c347016907962fa80b4839317bc05a41bf8c0a02d20ddc31d0169067e98e80b4832f2a4405a41738f0a02d20b3c6ab0169055e9db80b482ab542405a413daa0e02d2099c5c7016904be43580b4825b21a405a410190ce02d207ec65b016902ae32c80b4810b187c05a40838c3602d203cc491250101c62b082c680af02d430d8757109100ee05a861f035e09b4200803b00e21c3402b93b72a4e047440a8079083e0c2c1f185fb06ca113405a8eff1d46065c3308f9880f3522c33c84690679015e05a807100ae00ec20081e9035e4f441d682930106538c11f8078810702d404180710076100413681af083e0dfc3cf812d266a082c05a840104da020c20f879f00e2205409682f1035e00ec11b82b90526187c386886f0142121a041c0b503d210040d783db106a0f54a4d808480e3134c038407982b203f405582f480e302d401d8079010608d41d2827280af02d401d840103d2187c02b93b72a4e047416f8071020208d404183a500be171c23181be820302d40388173291619e437083d080e3538c043817280af134c05a81af080200ec0388815025a0bc4165863702024cd49a1808503ca0c3411b815700ae121c437412d880209b40aa408584da) (q (ReplayFast.packedGroup 6 0x570c3c5810f078614c4074812f21b2423c07f90d50222435c3de90bc82231b1c8688003056a1e74275870f0d36045c3bd9017134e02944ca84ac81ff1ee43df94c5022903de20081ea81db087ca6292ba811b000c178878b005e42843e08103006e11e40f5882d00763dd4021407f83d6010e04280fe805f000c3c5802e808342bca8180ff075a1134076402f83be14c40de80a4801f0eb422690108007000c03f812f0082334c6748d17001e4cac1528d008007010404a807f034e000c0968293025e00c42a3808d008635c459d8e111c2618641fc841b002637d421d936d02be224410888bd1182231c07787270e62139494f934513c2466405081590c62216c42c8901005e1b3c40085790b0a1f2440140a188a6572a021d5310746246c0d488bf2b9e010a046c041012a01fc097808d01420e8c0d480428143004c6fa408d818e126410881831b3101fe001803118be010404a8003025a04bc0188c7519260d84a9883a3123a4d140098c830c2a535403f815b07ea068c2b58c8680ff000c0188293008201fc22f83b1190d01fe001812d052604bc020803102b231d462f8c93192a151c64382ab00fe54c404a83a3148218c49ea85b70ab2056c2c3891f18de1ffc456801319060c442108c15065e03bc55c95b902363f1c1c8407f812a54c41d1891d268a0afc0d1404380263912020c003006204b40798c2717d2310c46487b0800703dc001953b03d5000e149800300821ecc07b87b702060fcc001804101561ecc0ef851f157203dc3db87af05da270c3c3815d025e5a1c23c819d023a236c1d6933303d6180c9c880430b2a0a7a021c1cb008633bc10982691029000e0978041022204b41498165033a047400183ab051220940c0839d012a0232001c04101ee04440ae807f052604bc0968165033a04740f580a1000605fa050c401075a049409c80a102ad04e614b957923d104962038000800702ac0b28479000614cc26f87e90cca03dc0f589c3266604bc096819d023a01041ac830501fe02ec40a8139024a0db4147829b23860a2c854803f0b6e045c65b82191b0d04961828341052e0d52001c0f703d610044e1933300825b149af89b7278656c4092800301420cdca0591a682ff0b6c2984165815611d42cd95cb27be05ec4e3411d99d2207c64c94b525462464adf83ed1a2d0446149811102ba0104a6187bf0069044614980f70082040c231805902225a3408e415d80821e0c0b2815d04fa11fc14982d2823b04740f541658f0619e4020964f2b6a0444234415d8dbe14c4088846505c103de09780410156057407b87b90f5e0a4c08186b92cda11a4088853281ef057414982f3025e01040bf80f703d600160cb8187029e05340b281590472139c1b790bb03160cdc0c8803f0b6e081c6a4800520a5064682782c50531062e0c8920081ef0eb43b4844d241203dc19c4187832e053c053816582ca00d20bfc2f300821364a4d817502d20d54a63876123aa00d20bad67f200e526c0bf816882bb04b4009812f193204c45fe8cd31a2e217c68c4131802633a2020c293008104960ab8197075a11c2020c131141a029423c866b29ae12f40a39625008207ac999811d032e0bcc2268174808302940988a0d08f219ac14094d7157212f4b128125003204bc0ce81eb04e62ff40cb87bd008104c6b1280a5024a390429887b72c72131c9a980ab0ffa006409781e304f62272092ce41014a01dc2ad809d08ea04cc2d24019826634c200ac019002a59ca06fc08308fe120412c832d01be1462059c5ff0c0217e4284900700aa02ca06bc05501ad041e629812f106609e40838125035e04c40a289dd2c9a02f426b80ef0ed6157c34b8151103e59dc48c88fb27b2366a0a2c13305b2577c02582fb03b904c6097800b1d063314159891f115a08c405d80c90502395a092c1eb020f00c464a40fd883a0692062d6d50a5502e668c83a31c2502be41b8561017901c604180710251028e5fd82a6810f18cc0b181d681030604b2c8135214501ae199806901d5019e1479576809f448c126401d809e083a002c1930039000612982470dc201ac1218081010e538c20f800501fa12e499d93f7044200041c381251a210016035824704a6090c04094e3083e027ca628087025e1ee40028067014605bc18340a384a65314123800501460e8c6fa8c751c220dcc69a40a381d203b2033c00900cd027e083946680cf02140188067089a0c1451880fe80cf07ec076847501ce1f2c0334081848e094c03582430f7209d4370853107e20b7416b89c3052603ac0b786b300520ae40e1835480d71ecc1294063807607aa020c3ad0145004e020806300d6005423c94dd0082018c035808102aa2834a62801508f2027c05784830026120400286c11d2e0aa2057c6b90035027e33e94dc80d702ac0208063298a135c04180b908ee116c22e806b015e0be417d80c50d16061c1289365061e027a062c029065a09d2057c0630082531405c84770026270c05e80af026204d42598a0d02d102be0318041298a02e422e84b3000a28348f4824b04b201bc15781ea80d7018c02094c5017212cc5068005015e01ac3aa824a80d702ac0208063298a02e40028a0d015e117426b8083138611dc22d806b26ca004c05e87d1061e008c115830080d701ac0f787c0815f018c02094c50172) (ReplayFast.packedGroup 6 0x301401180091876032c5f482d9004a2464951803f028a3124018892f17d900fe0008009009230ea014c0010046002461d802905b200c45f6803f02b203f4024c18d005500fe0008029189a00c45f681af004620cc44983d302c6306c60b838508ae303a014c1ab17d1009e3f6826e8047000462680091876314449989e1111e008ca988bf88047000462680091876008c13788c713c224cc628402397d23144011840f0051008e00080091876030c626402188ae00ea00ec24f05264972004c0090526005400e821f08b6117401095fd04e207ac05581b1004601c411e9556804702ac26b8259027e10e2010cc270526002400a801d043e11240098c05004208544ee820d189100861498009002a007410f845b106a00840ac808d0169007600082930012005408084d7003a008c602872d00ba312401081eb0002005426b805d01064bbc03c805105ee158c09a8168804700741498009002a135c41a8083004611d423c8477065a013c013803f036210a4977807904b202bc051829100a20a7201fc0230526002400a847508f211dc196804f03d6009e62482930012005404184d7106a06bc018869701c2549c20080af007e01bc140813b26520f8c8c7840917da05e4b684023803a0a4c0048015014a06ea00ec2930012005408084d7106a00740cf81bb244601d43cc8861138601ac011875b065a01c43ea80a305021174037813f01ee0f8a011c00114ca4f2c03f401d800202ac1498009002a040441a847508f211dc25b8c490502012400e8c050e5a00840718027036900866138031010e2fb200ec0d9065a013c0114015803a00541e5828112620a5200ac0010466000408080830e16040c093887d230201ac00a859f0042157423f83e5065a07da00ec001106a087c09e836b00aa007409381df00d609940f8855f0902035c08982f70121007609e8931027a087c02a8198801300740048c2718a602c41498c05004a24640368bec803b000400481eb111a21ba004c0ab01620a4c04181b10062135c03981c90bca15742af805101820e3c03b80df033e042c09f801d001101de00082f706aa05f403b801d26d503066138437123622fc018856d184d02c66298001015631246138c4d082218c4060803101a202c42f980c5021e53243b591ba818b300460680c517cd0346000886f018200c40098c49184e1d7410f8449041903065f681eb0002309c626841102ce2464b3b89d518920304068888d2bfa1c8410580ef21121dc4606868f182103460008c4d07c23002060cc270822059c48c967700262fbc00081ff10dd02fe099817b08f902d605581330106135c4ee964d08ea01cc1249659044d02ce0e28dfa815f02ac1ed8728800f001c5f640a987d60302022c6ad00890196032819e814b000446c409f8002089204ec0010469026e04182448133000407a401588ba0052038c1b300e1023e000825e811b04cc45140218b3a008201cc257007101fe26380b480f70e4c16c404b8266012a03cc1b101f501ae041812880d304cc975406780023452027c1b3015d01363e682a0808f000417d404380021c2a020c00105f100d60528034805f06fc015c293048100a60188bec800f001c655401b812a0702007c675075900364e18626801306ec26b80ab0a5e020c0ef80eb0db61acc06b802923a21462002c19f09ae020c05589dd0902025c24b80050a1e3ab4757910f0bca09242cf80dd00a20caa002c155033e1b9426b80830a32523400d812b138615740154003810a01ec386400185260034055812f000604b40009337002603bc64c8d1719d234643538dac80030004001878b0156001400481852cfe401c08180d7016614ca004c00d000600bc17890a5006e11e4335808c800b0034001878b000200bc00282f104da429401b8479011a242404e9617008e00ec0b7400580061e44000802f025e013400280a5006e01e408184eb00d2025c004848100860eb4226800f20b602a481b4009814a1c440814005809a000c3c8800d000200bc097847908ea010c1d6844d0009001e6619543196100160ac80070ed2492c19485b71a4e0d5a000c00d03d600343dc804f0f7e0004001878b035e526c0e380410cd600141d583ad083e0024182809f00ce0d2435880e700aa03ac36f870908ea05d2027c0030f1602ac07640418f1602ac08680d3299259fa002c00d0002526c33587bf06a9000600687bf00061e2c3c88001071e113414483052c8a01fa000c7b9000601342b2804d010a1ee409e80030f221efc097812d01360014b1c806b021a0104000804307590016096800d0f7204f4097804d01361efca62804f03c236c40ee8004809f000c3c880bf01320eb423c8042809b07ac006c12f00061e2c09680312b8656ec08780e90a6200343df843f2d6a0c5480d8c2717d203cc6298c5109d60132006c0ff000656ec01895c30f160f0c07482b50f3a003402783ab0512431c861808f07b1013e00680ff000656ec01895c30f160f0c074812f056a1e74b5a8159091e013c189844d075a023e86390cb21921b1c34d870f263212b2027c1590b6e04b41948c871a122e4c73583b91cd1003607f80030f1602ac087853309ba570cadd94ed006204bc01b87bd011e03443b39485087e333416886b90d7605641b8804f020600342db81d9029103fe00195bb0062))) (q (ReplayFast.packedGroup 6 0x1d43b580908083005403880a5005a361a01bc0050746005403880b91a1200b607e802e803f04044198005002a058c2d386330746075c05c8ccf014a0084669400d801a00b40c0800502b2005400f803705b203ac20785a701860e8c68b4037801a00b40c0815b19620b64078402d801a056c0028015005a01c40698cb1026611d407e801f1cae04040788dd504ba03bc3b0885d0a6100b6149802d0116025c01b85f90aba0b6402e8022806f5a1c359801f035e0214167806909ba0af4073402d800a007c00681af010a005402082cf005a531450684750a3e00dc044402d803e02140d782cf09be137485182d91392008c40e881910ba4fd4016853101de01f4057826b047d0106002800d02b6167c2d0935305b203bc040808701d6229c2079646803f20d44198022801b00340458097052601040ac801f008205640068097002a01c465880f301d205ca020c041052600340458005002a011c03880611962169c1c7819b00be4262023c041052600340458005062e45ec2d385b7196d01060068005002a063c21b891b255201040ac8163008e32c2020c00d012e022c00a804100e232c423a80e2808304cc00fc32b00b2029a006c01505260034069801f23960caa006c005002a0104055840f01da03cc0388f1d05b20032079c0051baa0e6412e85a701de00640ac400d80e2030c8b38685001a45c2076c015008202ac16c8023106a03c403880ec81e3001420780151caa0fb451084331a86246401092a31afe01ec0e940ed8036459a055c005002a32c40388f1d22ce00348b880ed0bed0106002801501562834071804101db0b64075ccb1000a00540118cc3000e20d40618c9d0042239a074c81d01cf0b6401140419962329c20580c30081038e149816302b216b416c802310ba05c2055c293002a02ac0b1816102b2038c0388dd5003203f44528e5681c700141498317015e03bc00c40ab8526001400a8cb100e20c5c21b891b2552011e499804185b2330a00dc0410042011a004c01b0011003e055820080030004007400d80020032070c1410011037e258800881bb00040c440db8462002206cc4af0011035e0d6800881ab000419040d3892e002204bc097001103462da8008819f000410540cb8156080a064c0010e31031e000883e818b0a1400440c1abba002205ad293001102c6ae78008815f56e400440ada44e0022052d6210011028eaa18008812b54cc004409181564f7a046c0ab26c9021e090800880f703e400440798192002203bc0c7001101c62a1800880df0004741406d80023a02035c1230011019e04a800880c30464004405b8002382a02ac0011ab101460008c90807b000417b40338002394a011c00110dd00560008009000a3304207944d192202140568de300463a0c41a81011d020fb400a84010042365c21989a3006603e448c85d502b24a8c44a881d03a61c84149815b2bfa16b40b98e531cca120404b803d037e018200ac0090002008c74181011d020fb42078d590866550c48c8e53254624bc0ac801180220a4c00a4023804600ae14982e680472464a988066800b00047058005195500760158cb6800b000400480ab003a37d42a18005004634d407880c900a204043cc8e110eca0a4c1d9866321a649dc3788229093501460048d7100aa03e420c828c80470014080800903d600746fa8543000a384430a872b0046025c028805b1ae203e445d8309024218cc3b588a702b218fc951814b1b8d016e2008157035e054c01d8037067d014600084011bea20d40d780bb01b6035402a84270f32054c01d826d00420d8c3858293006e0ab40674023801207ac00e8df51c221cac30a84010a86001441a81af004602ec06d805100aa109c0a9803b1aca05441eb40558012047c6b8405183d6100400e8005106a06bc0998475047201543cc8153004214c439d859a804702ac0f5801d1c2210040028157004604cc23a8051029a053c11c80550f3205441ac405580020024055801d1bea35c441f80f9061201d43b593de80a3000401d8777107d008e6fa8159004600240ac81630c66150c6fd92c70ffe462c6b8844119d1007600281eb035e00740709527020204ec708806b00b60a042ab8011089237ec19481590c2215c40ea8958803b000400481eb1a6a00140d7806b003a125c0f880971ae20bdc07c904d2c46441a00ec1eb000a00440f58159000a06bc03585571bf60ca40ea801d13aa0ebc08095531c21007631994b5269e0072008c0ab035e01ac26b8835010a02d440e82490aba00440b9401d801237ec0b182e30f02162c3ff846b231606ec3b582c6800b384c31a801d1bea00140ac816309ee571c466876b111206ec2358329283637ea002c0090c6a107407e8497042e03bc002401d801200040f58e132c4235c4270854300a203c4395801d1c210146000886f0012150c0f58e132c4235c400e8d350192014407e8159052613dc46588cf129622b444584ff024607b43d54051801234d40648543046222a44a5844f09fd007641980211b8e05ac0ac80fd00f612ec00e8dfa8093002472b96211afd00860d78020807f39146fa8d7f0c26073a014c0011cca0c6c6488e0b2bd2365a011c00103a225844b392a911a624bca5a8e0b1bea0a8c1d781012a723842004cc271886008c004810118a500260008c4d0052) (q (ReplayFast.packedGroup 6 0x32540288003000e320c006800918d21dc420880711232247c94f88ad128a222cb0088570f4e05643ff8293001e025c06d808709f203bc063846b00a60adc643400f82e6076c064400d80e2319406882370e5e246c48f894b115a222c27f806b0f56112404586f105bd002600094ed02b6043c002803100a2000c0038c830016325420880c3192620cc03881b109f60bf400483e718de115c6388399251a105c62f83ab123224740ac806701b24a7c483934502ee068c05d835b0b661e4411180a106fa010c10240098002001401880510006001c641800b192a10440618c9309f60bf4136840329da056c212810f106601c4b2e8919123e4a7c483888b001231c41cc835b076a088c0ac82ef0ed61ea462f849f02660282004c26d084a53b408781b12d6a0ddc172815901ba1dac004400b800a000401880071906000c02881011926028c0618c65081a562c6344007800a0004018801318bd001600180070026002c00281430c2616ac6694005801a0004018800b0052001c041800307d6361c16a891912364a7c0f28e69020206e47358073000900360008031001600a400183eb001a050c1378613117e16ac482891b1a42358cb2e80951b360f7c6cc400d800200c4005802900060fac6c38d49081a02d405485d5020217cc735400b8002001c0e4807302b2043c0aa876b25de004c00183eb00123462003c2930006000401880070052003401f40078016000c0008031000e003403781012b1601b40518054801b02c445f891b00ee01c406f84370336065411d4007800200c400380328017000c1f584110016009c722400b8182000a004c4112cba18c416440079cae0404ac580e0800b58040ac4003800200c4049800100b604c46fa803118ea0024674400183d6001c0018405106606bc0008005002a135c44680bd020232741588cc5004a246494f800b00ae1a5c0078ca10136019400683bb08ee04dc027841f0459003e1318020800f00040018005020222340db800b000e03f4023400b8526002c1408295019a010c08140078002000c1498833035e02f444684d70106015c34b8007043e2a0c065800f011a01342b1801100ca09d423b825a8023087c01e96c50212067a003c00109ae1a5c0018057000a05640808833035e22340098007009e003406780ef0a9a0fa4667400d89ae1a5c0d7806508f210d2003c057106602f406a842f08ee158c03296c48007008c001800100263262001c001002205640098d1704ee0012000c005002a000c003840f002e37540f581af001a097407281fd07324a34077807b0c66395c48c8d7f02b220d4483842723161e6414987ff2b96010c01a835d01a6000413f401783d60014003840f003600540618003002e379c3428d5d04ba07f494680ef00f63a1c48c8d9923161e6448382c1045d005e00a80710032040400b4019800e000c0028159059606042d3829322f616dc0594017880a005403880070006005c6ec802d1bd1005e006801500e2001c001800504ba07f40778e6b005e07a4afd8018800f001400a8003194e32c400f8c57251a246494f840b0186330c202800d00e204041dd8cb7005e012c09981e902da57ec04c4003800a005400e8305000632c400f8c57002e330c00380c3193a239c11782b0802f000c658801f18ae00741fe800d035e005403880051066040465b82b1198a00bc00d8c9d002e115c650877100564a7cb00885702b21ffc0f488e102e500ae00289192a623262010c771253e23ecb008857058605643ff80ef02661d8200fc015000a0304056803680070014207801f002a030c00e89c303d60ff40018021123254c468b4021800a103c95188fb125e05640158e87140618fc8c780211b31007e002840f003a007c72a83ed2b7e246495188fb125e05644e181eb07fa00ac72b8a030c7e463c6bf80218ed6098403d82c2803f00140808e571a0200ac082401d8042018c00e8005002a007c6d883e72b7e246c9548049020239548d88e44803f001400e840f0042005403880c10186007c6df8c93001a00ec6cc8887073e01ec0208158803f07ac0108101002a01c400e8005001a00ec00f8159007237046cd839f00f60106057808b03d2025a01cc005081e00540528d632d6600ac48c401d8042001400a8cb1194a01c41f38039198604041588287198a10cc006803b1232247c650929f111658043b881590f521bc4025801c8073001400a80c3015a239c01d8c56804300140108cb1193a028c00d80379986040415840218042350c6d88005081e0054b3b8919254624bc1cf802b02b2395c0808a031caa08246bf4021800a103c00a80c3003634946ae83e70866246401581011abd006e00a8071000a0fa4b3b872f00f2246c48f88f5129622b44458283018a13fc03580d70f5607e41e082670d3e127412b86c72c16264c02292ed261e22e4a5080390fbe0eda001c01500e2001400f8159080a0404419800d036e00dc21b8919123e4a8c456801b23fe000c0ad80412b920084023c1071abd000e02380030676220c05d818501b604cc1954003880a2a0c149808f013e000c03f4047802e011c5418293013a051a023c305080a06bc19d87f111060da405d8881017e036a01bc01f02b210140808036808300540388005056200340208e6b1b3600bc03d813303a6032405b847503d2) (ReplayFast.packedGroup 0 0x40188003000a001ca988c5e800f001400080310016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40453 : (runProg 6 (evenMask 217) (s40453,get4 s40453 0) p40453).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [12] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [12] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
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
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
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
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h24 h60 h64 h72 h76 h80 h84 h96 h103 h104 h106 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s40453 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3011,Z6680,(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z3994 u72 72),(R Z7636 u24 24),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1534 93),(R Z4799 u72 72),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2326 109),(R Z5738 u96 96),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u65 Z127 65),Z3325,Z6863,(R u65 Z127 65)⟩,⟨(R Z1117 u24 24),Z4239,Z7818,(R Z1117 u24 24)⟩,⟨(R u103 Z1809 103),Z5160,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2510 113),(R (R Z5869 u60 60) u124 124),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z325 u39 39),Z3559,(R Z7099 u104 104),(R Z325 u39 39)⟩,⟨(R u29 Z1267 29),(R (R Z4457 u60 60) u124 124),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1948,(R (R (R Z5387 u60 60) u84 84) u124 124),Z1948,Z1948⟩,⟨Z2660,Z6193,Z2660,Z2660⟩⟩,⟨⟨(R Z561 u76 76),Z3763,Z7390,(R Z561 u76 76)⟩,⟨Z1406,Z4614,Z1406,Z1406⟩,⟨Z2198,Z5557,Z2198,Z2198⟩,⟨Z2817,(R Z6470 u24 24),Z2817,Z2817⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z3046 u124 124),(R Z6752 u24 24),(R u65 Z25 65)⟩,⟨Z934,(R Z4032 u72 72),(R Z7668 u24 24),Z934⟩,⟨(R u93 Z1591 93),(R (R (R Z4852 u72 72) u96 96) u106 106),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2363 109),Z5760,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3382,Z6949,(R (R Z190 u72 72) u84 84)⟩,⟨Z1138,(R Z4280 u84 84),Z1138,Z1138⟩,⟨Z1831,(R (R Z5232 u60 60) u124 124),Z1831,Z1831⟩,⟨(R u49 Z2526 49),(R Z5984 u24 24),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3618,Z7205,(R (R Z378 u16 16) u24 24)⟩,⟨Z1328,(R Z4515 u96 96),Z1328,Z1328⟩,⟨(R u103 Z2016 103),(R (R Z5428 u60 60) u124 124),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2734,Z6272,Z2734,Z2734⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z3813,(R Z7508 u24 24),(R (R u12 Z588 12) u16 16)⟩,⟨(R u12 Z1427 12),(R Z4670 u106 106),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨Z2231,(R (R Z5595 u60 60) u124 124),Z2231,Z2231⟩,⟨Z2843,Z6524,Z2843,Z2843⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3181 u64 64),Z6807,(R u1 Z42 1)⟩,⟨(R Z985 u84 84),Z4138,(R Z7707 u104 104),(R Z985 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z4885 u72 72) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2421 109),(R Z5797 u106 106),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z255,Z3454,Z6983,Z255⟩,⟨(R Z1170 u24 24),Z4345,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1859,(R (R Z5307 u60 60) u124 124),Z1859,Z1859⟩,⟨(R u113 Z2558 113),Z6024,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u12 Z471 12),Z3653,Z7258,(R u12 Z471 12)⟩,⟨Z1354,(R (R (R Z4544 u60 60) u96 96) u124 124),Z1354,Z1354⟩,⟨Z2045,Z5476,Z2045,Z2045⟩,⟨Z2763,Z6380,Z2763,Z2763⟩⟩,⟨⟨(R u80 Z708 80),Z3848,Z7529,(R u80 Z708 80)⟩,⟨(R u29 Z1477 29),(R (R Z4700 u60 60) u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u12 Z2257 12),(R (R Z5651 u60 60) u124 124),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R Z2889 u104 104),Z6564,(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u128 Z3246 128),Z6834,(R u1 Z89 1)⟩,⟨Z1042,Z4188,(R Z7743 u104 104),Z1042⟩,⟨(R Z1759 u106 106),Z5096,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u128 (R u80 Z2480 80) 128),(R Z5842 u106 106),(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩⟩,⟨⟨Z293,Z3498,Z7039,Z293⟩,⟨Z1193,(R Z4394 u106 106),Z1193,Z1193⟩,⟨Z1924,(R Z5361 u84 84),Z1924,Z1924⟩,⟨(R u113 Z2605 113),Z6092,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u12 Z518 12),Z3718,Z7321,(R u12 Z518 12)⟩,⟨Z1384,(R (R Z4579 u60 60) u124 124),Z1384,Z1384⟩,⟨(R u109 Z2128 109),Z5508,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2782,Z6440,Z2782,Z2782⟩⟩,⟨⟨(R u80 Z758 80),Z3879,(R Z7567 u24 24),(R u80 Z758 80)⟩,⟨(R u93 Z1498 93),Z4731,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2305 45),Z5701,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z2964,(R Z6608 u104 104),Z2964,Z2964⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3017,Z6684,(R u1 Z8 1)⟩,⟨Z883,(R (R Z4007 u72 72) u96 96),(R Z7640 u24 24),Z883⟩,⟨Z1553,(R Z4812 u72 72),Z1553,Z1553⟩,⟨(R u45 Z2331 45),(R Z5746 u96 96),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z139,Z3333,Z6887,Z139⟩,⟨Z1122,(R (R Z4244 u60 60) u124 124),Z7846,Z1122⟩,⟨Z1819,Z5179,Z1819,Z1819⟩,⟨(R u113 Z2514 113),Z5874,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z343,Z3574,(R Z7111 u24 24),Z343⟩,⟨(R u93 Z1287 93),Z4463,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1957,(R (R (R (R Z5400 u60 60) u84 84) u106 106) u124 124),Z1957,Z1957⟩,⟨(R (R Z2678 u84 84) u124 124),Z6212,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u12 Z567 12),Z3769,Z7492,(R u12 Z567 12)⟩,⟨Z1410,(R Z4654 u106 106),Z1410,Z1410⟩,⟨Z2210,(R Z5570 u106 106),Z2210,Z2210⟩,⟨Z2822,(R Z6480 u24 24),Z2822,Z2822⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3050 u124 124),Z6765,(R u65 Z29 65)⟩,⟨Z954,(R (R (R Z4039 u60 60) u72 72) u124 124),Z7688,Z954⟩,⟨(R u93 Z1595 93),(R (R Z4857 u72 72) u96 96),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2382,Z5774,Z2382,Z2382⟩⟩,⟨⟨Z194,Z3393,Z6953,Z194⟩,⟨Z1142,(R (R (R Z4302 u60 60) u84 84) u124 124),Z1142,Z1142⟩,⟨Z1835,(R Z5263 u96 96),Z1835,Z1835⟩,⟨(R u49 Z2530 49),Z5993,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3633,Z7209,(R u1 Z414 1)⟩,⟨Z1337,(R Z4520 u96 96),Z1337,Z1337⟩,⟨(R u103 Z2022 103),Z5448,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2743,Z6352,Z2743,Z2743⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3823,Z7513,(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),Z4677,(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨Z2237,(R Z5607 u96 96),Z2237,Z2237⟩,⟨(R (R Z2865 u24 24) u64 64),Z6536,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u128 Z3196 128),(R Z6818 u24 24),(R u65 Z62 65)⟩,⟨Z992,Z4152,Z7713,Z992⟩,⟨Z1712,(R (R (R Z4891 u60 60) u72 72) u124 124),Z1712,Z1712⟩,⟨Z2435,Z5803,Z2435,Z2435⟩⟩,⟨⟨Z263,Z3460,Z6987,Z263⟩,⟨Z1178,(R (R Z4358 u60 60) u124 124),Z1178,Z1178⟩,⟨(R Z1866 u104 104),(R Z5318 u84 84),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u49 Z2577 49),(R Z6054 u24 24),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z478,Z3671,Z7285,Z478⟩,⟨Z1358,(R Z4548 u96 96),Z1358,Z1358⟩,⟨Z2049,(R (R (R Z5491 u60 60) u106 106) u124 124),Z2049,Z2049⟩,⟨Z2770,Z6396,Z2770,Z2770⟩⟩,⟨⟨(R u80 Z712 80),Z3855,Z7535,(R u80 Z712 80)⟩,⟨(R u93 Z1486 93),(R (R Z4710 u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z5662 u96 96),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u49 Z2908 49),Z6574,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u128 Z3298 128),(R Z6840 u104 104),(R u1 Z99 1)⟩,⟨(R u29 Z1057 29),Z4200,(R Z7769 u104 104),(R u29 Z1057 29)⟩,⟨(R Z1763 u106 106),(R (R Z5112 u60 60) u124 124),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2493 49),(R (R (R Z5850 u60 60) u106 106) u124 124),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R Z297 u72 72),Z3505,(R Z7083 u24 24),(R Z297 u72 72)⟩,⟨Z1197,(R (R Z4412 u60 60) u124 124),Z1197,Z1197⟩,⟨Z1930,(R (R (R (R Z5370 u60 60) u84 84) u96 96) u124 124),Z1930,Z1930⟩,⟨(R u113 Z2615 113),(R Z6122 u24 24),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z524,Z3726,(R Z7336 u24 24),Z524⟩,⟨Z1390,Z4588,Z1390,Z1390⟩,⟨Z2151,(R Z5533 u96 96),Z2151,Z2151⟩,⟨Z2786,(R Z6451 u24 24),Z2786,Z2786⟩⟩,⟨⟨(R u80 Z807 80),Z3883,(R Z7572 u24 24),(R u80 Z807 80)⟩,⟨(R u29 Z1502 29),(R (R (R Z4765 u60 60) u72 72) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2314 109),(R (R Z5706 u60 60) u124 124),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z2969 u60 60),(R Z6624 u104 104),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3025,Z6720,(R u1 Z16 1)⟩,⟨Z926,(R Z4016 u72 72),(R (R Z7652 u24 24) u104 104),Z926⟩,⟨(R u29 Z1557 29),(R Z4824 u72 72),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2335 45),(R (R (R Z5750 u60 60) u96 96) u124 124),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u12 Z152 12),Z3351,Z6903,(R u12 Z152 12)⟩,⟨Z1128,Z4252,Z1128,Z1128⟩,⟨Z1823,(R (R Z5187 u60 60) u124 124),Z1823,Z1823⟩,⟨(R u113 Z2518 113),Z5960,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3594,Z7165,(R Z347 u72 72)⟩,⟨Z1304,Z4490,Z1304,Z1304⟩,⟨Z1969,(R Z5408 u84 84),Z1969,Z1969⟩,⟨(R u49 Z2694 49),(R Z6246 u24 24),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u12 Z574 12),Z3793,Z7496,(R u12 Z574 12)⟩,⟨Z1414,(R Z4660 u106 106),Z1414,Z1414⟩,⟨Z2219,(R (R Z5574 u60 60) u124 124),Z2219,Z2219⟩,⟨(R u103 Z2829 103),(R Z6488 u24 24),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u45 (R u29 Z3121 29) 45),Z6772,(R u65 Z34 65)⟩,⟨Z960,(R Z4044 u72 72),Z7692,Z960⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z4862 u72 72),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2394 45),(R (R Z5780 u60 60) u124 124),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3399,Z6957,(R u65 Z226 65)⟩,⟨Z1146,Z4316,Z1146,Z1146⟩,⟨Z1840,(R (R Z5282 u60 60) u124 124),Z1840,Z1840⟩,⟨(R u113 Z2550 113),Z6001,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3641,(R Z7227 u24 24),(R u65 Z441 65)⟩,⟨Z1344,(R Z4531 u96 96),Z1344,Z1344⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z5459 u96 96),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2751,Z6362,Z2751,Z2751⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3827,Z7517,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1469 29),(R (R Z4683 u60 60) u124 124),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2241,(R (R Z5622 u60 60) u124 124),Z2241,Z2241⟩,⟨Z2870,Z6541,Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3211,(R Z6823 u24 24),(R u65 Z66 65)⟩,⟨Z999,Z4176,Z7724,Z999⟩,⟨Z1732,(R (R (R Z4901 u60 60) u72 72) u124 124),Z1732,Z1732⟩,⟨(R (R Z2458 u16 16) u64 64),Z5810,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z270,Z3465,(R Z7009 u104 104),Z270⟩,⟨Z1182,Z4364,Z1182,Z1182⟩,⟨(R Z1870 u104 104),(R Z5330 u84 84),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u49 Z2587 49),Z6060,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z506 u76 76),Z3679,Z7310,(R Z506 u76 76)⟩,⟨Z1369,Z4553,Z1369,Z1369⟩,⟨(R Z2053 u39 39),(R (R Z5496 u60 60) u124 124),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2774,Z6412,Z2774,Z2774⟩⟩,⟨⟨Z724,Z3866,(R Z7542 u104 104),Z724⟩,⟨(R u93 Z1490 93),Z4720,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2293 u76 76) u124 124),Z5674,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u113 Z2933 113),Z6588,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u128 (R (R Z3313 u96 96) u124 124) 128),(R Z6848 u104 104),(R u1 Z103 1)⟩,⟨(R u93 Z1077 93),Z4218,Z7777,(R u93 Z1077 93)⟩,⟨(R Z1788 u39 39),(R (R Z5135 u60 60) u124 124),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2499 49),Z5855,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z302,Z3519,(R Z7087 u104 104),Z302⟩,⟨Z1231,Z4420,Z1231,Z1231⟩,⟨Z1937,(R Z5378 u84 84),Z1937,Z1937⟩,⟨Z2628,Z6148,Z2628,Z2628⟩⟩,⟨⟨Z551,Z3739,(R Z7345 u104 104),Z551⟩,⟨Z1394,Z4597,Z1394,Z1394⟩,⟨Z2158,(R (R (R Z5539 u60 60) u96 96) u124 124),Z2158,Z2158⟩,⟨Z2796,(R Z6458 u24 24),Z2796,Z2796⟩⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u96 96),Z3939,Z7585,(R (R u80 (R Z827 u72 72) 80) u96 96)⟩,⟨(R u29 Z1506 29),(R (R Z4785 u72 72) u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2318 109),(R (R Z5718 u96 96) u106 106),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2990,Z6640,Z2990,Z2990⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3042,Z6726,(R u65 Z21 65)⟩,⟨(R Z930 u84 84),(R Z4026 u72 72),(R (R Z7661 u24 24) u104 104),(R Z930 u84 84)⟩,⟨(R u29 Z1567 29),(R Z4845 u72 72),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2339 45),Z5756,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u12 Z161 12),Z3372,Z6925,(R u12 Z161 12)⟩,⟨Z1134,(R Z4274 u84 84),Z1134,Z1134⟩,⟨Z1827,(R (R (R Z5205 u60 60) u84 84) u124 124),Z1827,Z1827⟩,⟨Z2522,Z5976,Z2522,Z2522⟩⟩,⟨⟨Z366,Z3614,(R Z7180 u104 104),Z366⟩,⟨Z1321,(R (R Z4503 u60 60) u124 124),Z1321,Z1321⟩,⟨(R Z1974 u104 104),(R (R (R Z5416 u60 60) u84 84) u124 124),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u113 Z2719 113),Z6256,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u12 Z581 12),Z3799,(R (R Z7504 u24 24) u104 104),(R u12 Z581 12)⟩,⟨(R u12 Z1419 12),(R (R (R Z4664 u60 60) u106 106) u124 124),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2224,(R (R Z5584 u60 60) u124 124),Z2224,Z2224⟩,⟨(R u103 Z2833 103),Z6508,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u109 (R u93 Z3151 93) 109),(R Z6798 u104 104),(R u1 Z38 1)⟩,⟨Z981,(R Z4126 u84 84),Z7702,Z981⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4872 u72 72),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5785,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z244,Z3430,(R Z6971 u24 24),Z244⟩,⟨Z1161,Z4334,Z1161,Z1161⟩,⟨Z1852,Z5299,Z1852,Z1852⟩,⟨(R u113 Z2554 113),Z6008,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z455,Z3647,(R Z7240 u104 104),Z455⟩,⟨Z1348,(R Z4539 u96 96),Z1348,Z1348⟩,⟨Z2041,(R Z5463 u96 96),Z2041,Z2041⟩,⟨Z2755,(R Z6370 u104 104),Z2755,Z2755⟩⟩,⟨⟨(R Z692 u16 16),Z3842,Z7524,(R Z692 u16 16)⟩,⟨(R u29 Z1473 29),Z4692,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u12 Z2249 12),Z5642,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u128 Z2877 128),Z6548,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3234 u64 64),Z6830,(R u65 Z70 65)⟩,⟨Z1009,Z4183,Z7734,Z1009⟩,⟨Z1736,(R Z5078 u84 84),Z1736,Z1736⟩,⟨(R u128 (R u80 Z2471 80) 128),Z5816,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩⟩,⟨⟨Z283,Z3491,Z7018,Z283⟩,⟨Z1187,(R Z4380 u96 96),Z1187,Z1187⟩,⟨(R u109 Z1905 109),(R Z5347 u84 84),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2591 49),(R Z6070 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z3707,Z7314,(R (R Z511 u76 76) u106 106)⟩,⟨Z1380,Z4575,Z1380,Z1380⟩,⟨(R u45 Z2084 45),(R (R Z5503 u60 60) u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2778,Z6426,Z2778,Z2778⟩⟩,⟨⟨(R Z748 u16 16),Z3875,Z7547,(R Z748 u16 16)⟩,⟨(R u93 Z1494 93),(R (R Z4726 u60 60) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2301 45),(R (R (R Z5690 u60 60) u106 106) u124 124),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2946,(R Z6602 u104 104),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3317,(R Z6856 u104 104),(R u65 Z117 65)⟩,⟨Z1095,(R Z4228 u106 106),(R Z7799 u104 104),Z1095⟩,⟨(R u103 Z1798 103),(R (R Z5154 u60 60) u124 124),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2506 113),(R (R Z5861 u60 60) u124 124),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z308,Z3534,Z7091,Z308⟩,⟨(R (R (R Z1252 u72 72) u84 84) u96 96),Z4446,(R (R (R Z1252 u72 72) u84 84) u96 96),(R (R (R Z1252 u72 72) u84 84) u96 96)⟩,⟨Z1943,(R (R Z5383 u84 84) u106 106),Z1943,Z1943⟩,⟨Z2651,Z6184,Z2651,Z2651⟩⟩,⟨⟨Z557,Z3759,Z7351,Z557⟩,⟨Z1401,Z4608,Z1401,Z1401⟩,⟨Z2192,(R Z5552 u106 106),Z2192,Z2192⟩,⟨Z2809,(R Z6465 u24 24),Z2809,Z2809⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z3984 u72 72),Z7625,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1510 29),(R (R (R Z4792 u72 72) u84 84) u106 106),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2322 109),(R (R Z5734 u96 96) u106 106),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z2996 u106 106) u124 124),Z6660,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3012,Z6681,(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z3996 u72 72),(R Z7637 u24 24),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1535 93),(R Z4809 u72 72),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2328 109),(R (R (R Z5740 u60 60) u96 96) u124 124),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u65 Z128 65),Z3326,Z6864,(R u65 Z128 65)⟩,⟨(R Z1118 u24 24),Z4240,Z7825,(R Z1118 u24 24)⟩,⟨(R u103 Z1810 103),(R (R Z5162 u60 60) u124 124),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2511 113),(R (R Z5870 u60 60) u124 124),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z340,Z3564,Z7100,Z340⟩,⟨Z1278,(R (R Z4458 u60 60) u124 124),Z1278,Z1278⟩,⟨Z1949,(R Z5388 u84 84),Z1949,Z1949⟩,⟨Z2666,Z6196,Z2666,Z2666⟩⟩,⟨⟨(R Z562 u76 76),Z3764,(R Z7489 u24 24),(R Z562 u76 76)⟩,⟨Z1407,Z4618,Z1407,Z1407⟩,⟨Z2199,Z5558,Z2199,Z2199⟩,⟨(R u103 Z2819 103),(R Z6472 u24 24),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3047 u124 124),Z6753,(R u65 Z26 65)⟩,⟨Z936,(R Z4035 u72 72),(R Z7669 u24 24),Z936⟩,⟨(R u93 Z1592 93),(R (R Z4853 u72 72) u96 96),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2364 109),(R (R (R Z5771 u60 60) u106 106) u124 124),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3384,Z6950,(R (R Z191 u76 76) u84 84)⟩,⟨Z1139,(R (R Z4288 u84 84) u106 106),Z1139,Z1139⟩,⟨Z1832,Z5234,Z1832,Z1832⟩,⟨(R u49 Z2527 49),Z5988,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3619,Z7206,(R (R Z379 u16 16) u24 24)⟩,⟨Z1330,(R Z4516 u96 96),Z1330,Z1330⟩,⟨(R u103 Z2019 103),(R Z5432 u96 96),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2736,Z6276,Z2736,Z2736⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z3818,(R Z7509 u24 24),(R (R u12 Z590 12) u16 16)⟩,⟨(R u12 Z1430 12),(R Z4671 u106 106),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨Z2233,(R Z5603 u96 96),Z2233,Z2233⟩,⟨Z2846,Z6528,Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3182 u64 64),(R Z6810 u104 104),(R u1 Z43 1)⟩,⟨(R Z986 u84 84),Z4139,(R Z7708 u104 104),(R Z986 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R (R Z4886 u60 60) u72 72) u106 106) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z5798 u106 106),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z259,Z3455,(R Z6984 u104 104),Z259⟩,⟨(R Z1172 u24 24),Z4346,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1860,(R (R Z5310 u60 60) u124 124),Z1860,Z1860⟩,⟨Z2574,Z6036,Z2574,Z2574⟩⟩,⟨⟨(R u12 Z472 12),Z3654,(R Z7265 u104 104),(R u12 Z472 12)⟩,⟨Z1355,(R Z4545 u96 96),Z1355,Z1355⟩,⟨Z2046,(R (R Z5478 u60 60) u124 124),Z2046,Z2046⟩,⟨Z2764,Z6384,Z2764,Z2764⟩⟩,⟨⟨(R u80 Z709 80),Z3850,(R Z7531 u104 104),(R u80 Z709 80)⟩,⟨(R u29 Z1483 29),Z4702,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u12 Z2260 12),(R Z5653 u96 96),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2893,(R Z6570 u104 104),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3263,Z6836,(R u1 Z90 1)⟩,⟨(R u29 Z1044 29),Z4194,Z7748,(R u29 Z1044 29)⟩,⟨(R Z1760 u106 106),Z5097,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2490 49),(R (R (R Z5844 u60 60) u106 106) u124 124),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3500,Z7054,(R Z294 u72 72)⟩,⟨Z1194,Z4402,Z1194,Z1194⟩,⟨Z1925,(R (R Z5363 u84 84) u96 96),Z1925,Z1925⟩,⟨(R u113 Z2612 113),Z6096,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u12 Z519 12),Z3719,(R Z7332 u24 24),(R u12 Z519 12)⟩,⟨Z1385,(R (R Z4580 u60 60) u124 124),Z1385,Z1385⟩,⟨(R Z2133 u106 106),(R (R Z5518 u60 60) u124 124),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2783,Z6444,Z2783,Z2783⟩⟩,⟨⟨(R u80 Z759 80),Z3880,(R Z7568 u24 24),(R u80 Z759 80)⟩,⟨(R u93 Z1499 93),Z4732,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2306 45),(R (R Z5702 u60 60) u124 124),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2965,(R Z6612 u104 104),Z2965,Z2965⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3018,Z6692,(R u1 Z11 1)⟩,⟨Z894,(R Z4011 u72 72),(R Z7641 u24 24),Z894⟩,⟨(R u29 Z1554 29),(R (R Z4815 u72 72) u96 96),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2332 45),(R (R (R Z5747 u60 60) u96 96) u124 124),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z141,Z3335,(R Z6889 u24 24),Z141⟩,⟨Z1124,Z4246,Z1124,Z1124⟩,⟨Z1820,(R (R Z5180 u60 60) u124 124),Z1820,Z1820⟩,⟨(R u113 Z2515 113),(R Z5922 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3575,(R Z7120 u104 104),(R u103 Z344 103)⟩,⟨(R u93 Z1292 93),Z4466,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1960,(R (R Z5401 u84 84) u106 106),Z1960,Z1960⟩,⟨(R (R Z2679 u84 84) u124 124),Z6216,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R u12 Z568 12),Z3771,(R Z7493 u104 104),(R u12 Z568 12)⟩,⟨Z1411,(R Z4655 u106 106),Z1411,Z1411⟩,⟨Z2211,(R Z5571 u106 106),Z2211,Z2211⟩,⟨(R u103 Z2823 103),(R Z6482 u24 24),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3051,(R Z6767 u24 24),(R u65 Z30 65)⟩,⟨Z957,(R (R (R Z4040 u60 60) u72 72) u124 124),(R Z7689 u104 104),Z957⟩,⟨(R Z1604 u96 96),(R (R Z4858 u72 72) u96 96),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u45 Z2383 45),(R (R Z5776 u60 60) u124 124),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3394,Z6954,(R u1 Z195 1)⟩,⟨Z1143,(R (R (R Z4304 u60 60) u84 84) u124 124),Z1143,Z1143⟩,⟨Z1836,(R (R (R Z5265 u60 60) u96 96) u124 124),Z1836,Z1836⟩,⟨(R u49 Z2531 49),Z5996,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z429,Z3635,Z7210,Z429⟩,⟨Z1341,(R (R Z4526 u96 96) u106 106),Z1341,Z1341⟩,⟨(R u103 Z2023 103),(R (R Z5451 u60 60) u124 124),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2748,(R Z6354 u24 24),Z2748,Z2748⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z3824,(R Z7514 u104 104),(R u45 (R u29 Z637 29) 45)⟩,⟨(R (R (R (R Z1464 u76 76) u84 84) u96 96) u124 124),Z4678,(R (R (R (R Z1464 u76 76) u84 84) u96 96) u124 124),(R (R (R (R Z1464 u76 76) u84 84) u96 96) u124 124)⟩,⟨Z2238,(R (R Z5614 u60 60) u124 124),Z2238,Z2238⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z6537 u104 104),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u128 Z3199 128),(R Z6819 u24 24),(R u65 Z63 65)⟩,⟨Z993,Z4156,Z7715,Z993⟩,⟨Z1723,(R (R (R Z4895 u60 60) u72 72) u124 124),Z1723,Z1723⟩,⟨Z2446,(R (R Z5804 u60 60) u124 124),Z2446,Z2446⟩⟩,⟨⟨Z267,Z3462,Z6988,Z267⟩,⟨Z1179,(R (R Z4359 u60 60) u124 124),Z1179,Z1179⟩,⟨(R Z1867 u104 104),(R (R Z5320 u84 84) u106 106),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u49 Z2578 49),(R Z6056 u24 24),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z484,Z3672,Z7307,Z484⟩,⟨Z1359,(R Z4550 u96 96),Z1359,Z1359⟩,⟨Z2050,(R Z5492 u106 106),Z2050,Z2050⟩,⟨Z2771,(R Z6402 u24 24),Z2771,Z2771⟩⟩,⟨⟨(R u80 Z713 80),Z3856,(R Z7539 u104 104),(R u80 Z713 80)⟩,⟨(R u93 Z1487 93),(R (R Z4711 u60 60) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2290 u76 76) u106 106),Z5667,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u113 Z2921 113),Z6576,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u128 Z3304 128),Z6841,(R u1 Z100 1)⟩,⟨Z1065,Z4206,(R Z7770 u104 104),Z1065⟩,⟨Z1765,Z5114,Z1765,Z1765⟩,⟨(R u49 Z2494 49),(R (R (R Z5851 u60 60) u106 106) u124 124),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z298,Z3506,Z7084,Z298⟩,⟨Z1198,Z4414,Z1198,Z1198⟩,⟨Z1931,(R Z5373 u84 84),Z1931,Z1931⟩,⟨(R u113 Z2616 113),(R Z6124 u24 24),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z531,Z3729,(R Z7341 u24 24),Z531⟩,⟨Z1391,(R Z4594 u106 106),Z1391,Z1391⟩,⟨Z2152,(R (R Z5535 u96 96) u106 106),Z2152,Z2152⟩,⟨Z2787,(R Z6452 u24 24),Z2787,Z2787⟩⟩,⟨⟨(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96),Z3884,(R Z7580 u104 104),(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96)⟩,⟨(R u29 Z1503 29),(R Z4772 u72 72),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2315 109),(R Z5708 u96 96),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z2970 u60 60),Z6630,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3037,Z6721,(R u1 Z18 1)⟩,⟨Z927,(R (R Z4022 u72 72) u106 106),(R Z7653 u24 24),Z927⟩,⟨(R u29 Z1564 29),(R Z4825 u72 72),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2336 45),(R (R (R Z5751 u60 60) u96 96) u124 124),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u12 Z155 12),Z3352,Z6918,(R u12 Z155 12)⟩,⟨Z1131,(R Z4253 u84 84),Z1131,Z1131⟩,⟨Z1824,(R (R Z5190 u60 60) u124 124),Z1824,Z1824⟩,⟨(R u113 Z2519 113),Z5964,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z354,Z3595,Z7174,Z354⟩,⟨Z1307,Z4494,Z1307,Z1307⟩,⟨(R Z1971 u104 104),(R (R (R Z5409 u60 60) u84 84) u124 124),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u113 Z2708 113),(R Z6248 u24 24),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u12 Z575 12),Z3794,(R Z7501 u24 24),(R u12 Z575 12)⟩,⟨Z1415,(R (R (R Z4661 u60 60) u106 106) u124 124),Z1415,Z1415⟩,⟨Z2220,Z5576,Z2220,Z2220⟩,⟨(R u103 Z2830 103),Z6496,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩⟩,⟨⟨⟨Z35,(R u109 (R u93 Z3141 93) 109),Z6793,Z35⟩,⟨Z962,(R Z4046 u72 72),Z7694,Z962⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z4864 u72 72),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2395 45),Z5782,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3401,Z6961,(R u65 Z227 65)⟩,⟨Z1147,Z4322,Z1147,Z1147⟩,⟨Z1846,Z5284,Z1846,Z1846⟩,⟨(R u113 Z2551 113),Z6002,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3642,(R (R Z7230 u24 24) u104 104),(R u65 Z446 65)⟩,⟨Z1345,(R Z4534 u96 96),Z1345,Z1345⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z5460 u96 96),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2752,Z6364,Z2752,Z2752⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3828,Z7519,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1470 29),(R (R Z4684 u60 60) u124 124),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2242,(R (R (R Z5635 u60 60) u106 106) u124 124),Z2242,Z2242⟩,⟨(R u128 Z2871 128),Z6542,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3228,(R Z6824 u24 24),(R u65 Z67 65)⟩,⟨Z1003,(R (R Z4178 u60 60) u124 124),Z7725,Z1003⟩,⟨Z1733,(R (R (R Z4902 u60 60) u72 72) u124 124),Z1733,Z1733⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z5811 u60 60) u124 124),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z272,Z3467,(R Z7011 u104 104),Z272⟩,⟨Z1183,Z4366,Z1183,Z1183⟩,⟨Z1871,(R (R (R Z5337 u60 60) u84 84) u124 124),Z1871,Z1871⟩,⟨(R u49 Z2588 49),Z6062,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z3689,Z7311,(R (R Z507 u76 76) u106 106)⟩,⟨Z1370,Z4556,Z1370,Z1370⟩,⟨(R Z2055 u39 39),Z5498,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2775,Z6416,Z2775,Z2775⟩⟩,⟨⟨(R Z745 u16 16),Z3868,(R Z7543 u104 104),(R Z745 u16 16)⟩,⟨(R u93 Z1491 93),(R (R Z4722 u60 60) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),Z5675,(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨(R u113 Z2934 113),Z6592,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u128 (R Z3314 u96 96) 128),Z6849,(R u1 Z104 1)⟩,⟨(R u93 Z1082 93),Z4220,Z7789,(R u93 Z1082 93)⟩,⟨Z1789,(R Z5144 u96 96),Z1789,Z1789⟩,⟨(R u49 Z2502 49),(R (R Z5857 u60 60) u124 124),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z303,Z3527,Z7088,Z303⟩,⟨(R (R (R Z1248 u72 72) u84 84) u96 96),Z4422,(R (R (R Z1248 u72 72) u84 84) u96 96),(R (R (R Z1248 u72 72) u84 84) u96 96)⟩,⟨Z1938,(R (R (R Z5379 u60 60) u84 84) u124 124),Z1938,Z1938⟩,⟨Z2647,Z6152,Z2647,Z2647⟩⟩,⟨⟨Z554,Z3741,Z7346,Z554⟩,⟨Z1395,Z4602,Z1395,Z1395⟩,⟨Z2159,(R Z5540 u96 96),Z2159,Z2159⟩,⟨Z2802,(R Z6460 u24 24),Z2802,Z2802⟩⟩,⟨⟨(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),(R (R Z3963 u60 60) u124 124),Z7586,(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96)⟩,⟨(R u29 Z1507 29),(R (R (R Z4788 u72 72) u84 84) u96 96),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2319 109),(R Z5720 u96 96),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z2993 u106 106) u124 124),Z6644,(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3043,(R Z6736 u24 24),(R u65 Z22 65)⟩,⟨(R Z931 u84 84),(R Z4028 u72 72),(R (R Z7662 u24 24) u104 104),(R Z931 u84 84)⟩,⟨(R u29 Z1568 29),(R (R (R Z4846 u60 60) u72 72) u124 124),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2357 109),Z5757,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z164,Z3373,Z6946,Z164⟩,⟨Z1135,(R Z4276 u84 84),Z1135,Z1135⟩,⟨Z1828,Z5216,Z1828,Z1828⟩,⟨(R u49 Z2523 49),Z5978,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3615,Z7181,(R (R Z374 u16 16) u24 24)⟩,⟨Z1322,(R (R Z4504 u60 60) u124 124),Z1322,Z1322⟩,⟨Z1975,(R Z5417 u84 84),Z1975,Z1975⟩,⟨(R u113 Z2720 113),Z6260,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u12 Z585 12),Z3800,(R Z7505 u24 24),(R u12 Z585 12)⟩,⟨(R u12 Z1421 12),(R Z4666 u106 106),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨Z2225,(R (R Z5585 u60 60) u124 124),Z2225,Z2225⟩,⟨Z2835,Z6512,Z2835,Z2835⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3158,Z6799,(R u1 Z39 1)⟩,⟨Z982,Z4131,Z7703,Z982⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z4873 u60 60) u72 72) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2411 109),(R (R Z5786 u60 60) u124 124),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z247,Z3434,(R (R Z6974 u24 24) u104 104),Z247⟩,⟨Z1165,Z4336,Z1165,Z1165⟩,⟨Z1853,(R (R Z5300 u60 60) u124 124),Z1853,Z1853⟩,⟨(R u113 Z2555 113),Z6012,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z459,Z3649,Z7241,Z459⟩,⟨Z1349,(R (R (R Z4541 u60 60) u96 96) u124 124),Z1349,Z1349⟩,⟨Z2042,(R (R Z5470 u60 60) u124 124),Z2042,Z2042⟩,⟨Z2756,(R Z6372 u104 104),Z2756,Z2756⟩⟩,⟨⟨(R Z693 u16 16),Z3843,Z7525,(R Z693 u16 16)⟩,⟨(R u29 Z1474 29),(R (R Z4697 u60 60) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u12 Z2251 12),(R (R Z5644 u60 60) u124 124),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2879,Z6552,Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3235 u64 64),(R Z6831 u104 104),(R u65 Z71 65)⟩,⟨(R Z1010 u24 24),Z4184,Z7735,(R Z1010 u24 24)⟩,⟨Z1750,(R Z5079 u84 84),Z1750,Z1750⟩,⟨(R u128 Z2473 128),(R Z5838 u106 106),(R u128 Z2473 128),(R u128 Z2473 128)⟩⟩,⟨⟨Z290,Z3493,Z7022,Z290⟩,⟨Z1190,Z4384,Z1190,Z1190⟩,⟨(R u109 Z1906 109),(R (R (R Z5349 u60 60) u84 84) u124 124),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2602 113),(R Z6072 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z512,Z3708,Z7315,Z512⟩,⟨Z1381,Z4576,Z1381,Z1381⟩,⟨(R u45 Z2096 45),Z5505,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2779,Z6428,Z2779,Z2779⟩⟩,⟨⟨(R u80 Z755 80),Z3876,Z7548,(R u80 Z755 80)⟩,⟨(R u93 Z1495 93),(R (R Z4727 u60 60) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2302 45),(R Z5691 u106 106),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2952,(R Z6603 u104 104),Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3318,(R Z6857 u104 104),(R u65 Z118 65)⟩,⟨Z1102,Z4230,(R Z7800 u104 104),Z1102⟩,⟨Z1799,Z5156,Z1799,Z1799⟩,⟨(R u113 Z2507 113),(R (R Z5863 u60 60) u124 124),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z322 u39 39),Z3536,Z7092,(R Z322 u39 39)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u96 96),Z4450,(R (R (R Z1253 u72 72) u84 84) u96 96),(R (R (R Z1253 u72 72) u84 84) u96 96)⟩,⟨Z1945,(R Z5384 u84 84),Z1945,Z1945⟩,⟨(R Z2652 u60 60),(R Z6186 u24 24),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z558,Z3760,(R Z7370 u104 104),Z558⟩,⟨Z1402,(R (R Z4610 u60 60) u124 124),Z1402,Z1402⟩,⟨Z2193,Z5553,Z2193,Z2193⟩,⟨(R Z2810 u39 39),(R Z6466 u24 24),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z3986 u72 72) u84 84),(R Z7633 u24 24),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1531 93),(R (R Z4793 u72 72) u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2323 109),(R (R (R (R Z5735 u60 60) u96 96) u106 106) u124 124),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z2997 u106 106),Z6664,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3015,Z6682,(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4002 u72 72),(R Z7638 u24 24),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1536 93),(R (R (R Z4810 u60 60) u72 72) u124 124),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2329,(R Z5743 u96 96),Z2329,Z2329⟩⟩,⟨⟨(R u65 Z129 65),Z3328,Z6869,(R u65 Z129 65)⟩,⟨(R Z1119 u24 24),(R (R Z4242 u60 60) u124 124),Z7835,(R Z1119 u24 24)⟩,⟨Z1815,(R Z5172 u106 106),Z1815,Z1815⟩,⟨(R u113 Z2512 113),Z5871,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3566,(R Z7107 u24 24),(R u103 Z341 103)⟩,⟨(R u93 Z1281 93),(R (R Z4459 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1950,(R Z5389 u84 84),Z1950,Z1950⟩,⟨(R Z2675 u124 124),Z6200,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z563 u76 76),Z3765,Z7490,(R Z563 u76 76)⟩,⟨Z1408,Z4620,Z1408,Z1408⟩,⟨Z2205,(R Z5566 u106 106),Z2205,Z2205⟩,⟨Z2820,(R Z6474 u24 24),Z2820,Z2820⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3048 u124 124),(R Z6756 u104 104),(R u65 Z27 65)⟩,⟨Z941,(R Z4036 u72 72),(R Z7671 u24 24),Z941⟩,⟨(R u93 Z1593 93),(R (R Z4855 u72 72) u96 96),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2365 109),(R Z5772 u106 106),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3385,(R Z6951 u104 104),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1140,(R Z4290 u84 84),Z1140,Z1140⟩,⟨Z1833,(R (R Z5244 u60 60) u124 124),Z1833,Z1833⟩,⟨(R u49 Z2528 49),Z5989,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z406,Z3620,(R Z7207 u104 104),Z406⟩,⟨Z1335,(R Z4518 u96 96),Z1335,Z1335⟩,⟨(R u103 Z2020 103),(R (R Z5440 u60 60) u124 124),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2737,Z6280,Z2737,Z2737⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z3820,(R Z7510 u24 24),(R (R u12 Z591 12) u16 16)⟩,⟨(R (R (R Z1460 u76 76) u84 84) u96 96),(R Z4672 u106 106),(R (R (R Z1460 u76 76) u84 84) u96 96),(R (R (R Z1460 u76 76) u84 84) u96 96)⟩,⟨Z2235,(R (R (R Z5605 u60 60) u96 96) u124 124),Z2235,Z2235⟩,⟨Z2852,Z6533,Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3183,Z6811,(R u1 Z44 1)⟩,⟨Z988,(R Z4146 u96 96),(R Z7709 u104 104),Z988⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z4887 u72 72) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R (R Z5799 u60 60) u106 106) u124 124),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z261,Z3456,Z6985,Z261⟩,⟨Z1175,Z4350,Z1175,Z1175⟩,⟨Z1864,(R (R Z5311 u60 60) u124 124),Z1864,Z1864⟩,⟨Z2575,Z6048,Z2575,Z2575⟩⟩,⟨⟨(R u12 Z473 12),Z3656,(R Z7267 u104 104),(R u12 Z473 12)⟩,⟨Z1356,(R Z4546 u96 96),Z1356,Z1356⟩,⟨Z2047,Z5479,Z2047,Z2047⟩,⟨Z2768,Z6388,Z2768,Z2768⟩⟩,⟨⟨(R u80 Z710 80),Z3852,Z7532,(R u80 Z710 80)⟩,⟨(R u93 Z1484 93),Z4703,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2263 u60 60),(R Z5658 u96 96),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u49 Z2895 49),(R Z6572 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u128 Z3292 128),Z6837,(R u1 Z91 1)⟩,⟨(R u29 Z1050 29),Z4196,Z7749,(R u29 Z1050 29)⟩,⟨Z1761,(R (R Z5099 u60 60) u124 124),Z1761,Z1761⟩,⟨(R u49 Z2491 49),(R (R (R Z5847 u60 60) u106 106) u124 124),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3501,(R Z7060 u104 104),(R Z295 u72 72)⟩,⟨Z1195,(R (R Z4410 u60 60) u124 124),Z1195,Z1195⟩,⟨Z1927,(R (R Z5364 u84 84) u96 96),Z1927,Z1927⟩,⟨(R u113 Z2613 113),Z6114,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u12 Z521 12),Z3722,(R Z7334 u24 24),(R u12 Z521 12)⟩,⟨Z1388,Z4583,Z1388,Z1388⟩,⟨Z2138,Z5527,Z2138,Z2138⟩,⟨Z2784,(R Z6449 u24 24),Z2784,Z2784⟩⟩,⟨⟨(R u80 Z760 80),Z3881,(R (R Z7570 u24 24) u104 104),(R u80 Z760 80)⟩,⟨Z1500,(R (R Z4752 u72 72) u84 84),Z1500,Z1500⟩,⟨(R u45 Z2312 45),Z5704,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2966,(R Z6616 u104 104),Z2966,Z2966⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3021 u60 60),Z6696,(R u1 Z12 1)⟩,⟨Z906,(R Z4012 u72 72),(R (R Z7644 u24 24) u104 104),Z906⟩,⟨(R u29 Z1555 29),(R (R Z4819 u72 72) u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2333 45),(R Z5748 u96 96),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u12 Z146 12),Z3337,Z6890,(R u12 Z146 12)⟩,⟨Z1125,Z4248,Z1125,Z1125⟩,⟨Z1821,Z5182,Z1821,Z1821⟩,⟨(R u113 Z2516 113),Z5938,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3589,Z7121,(R u103 Z345 103)⟩,⟨(R u93 Z1293 93),(R Z4470 u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1967,(R (R (R Z5405 u60 60) u84 84) u124 124),Z1967,Z1967⟩,⟨(R (R Z2680 u84 84) u124 124),Z6220,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R u12 Z569 12),Z3773,Z7494,(R u12 Z569 12)⟩,⟨Z1412,(R Z4656 u106 106),Z1412,Z1412⟩,⟨Z2212,Z5572,Z2212,Z2212⟩,⟨(R u103 Z2827 103),(R Z6484 u24 24),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3105,Z6768,(R u65 Z31 65)⟩,⟨Z958,(R Z4042 u72 72),Z7690,Z958⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z4859 u72 72),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u45 Z2385 45),Z5778,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u1 Z207 1),Z3395,Z6955,(R u1 Z207 1)⟩,⟨Z1144,(R Z4306 u84 84),Z1144,Z1144⟩,⟨Z1837,(R (R Z5274 u60 60) u124 124),Z1837,Z1837⟩,⟨(R u49 Z2532 49),(R Z5998 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3637,Z7212,(R u65 Z434 65)⟩,⟨Z1342,(R (R Z4527 u96 96) u106 106),Z1342,Z1342⟩,⟨(R (R u103 Z2024 103) u104 104),Z5453,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2749,(R Z6356 u24 24),Z2749,Z2749⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z3825,Z7515,(R u45 (R u29 Z638 29) 45)⟩,⟨(R (R (R (R Z1465 u76 76) u84 84) u96 96) u124 124),Z4680,(R (R (R (R Z1465 u76 76) u84 84) u96 96) u124 124),(R (R (R (R Z1465 u76 76) u84 84) u96 96) u124 124)⟩,⟨Z2239,(R Z5618 u106 106),Z2239,Z2239⟩,⟨Z2867,(R Z6538 u104 104),Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3202,(R (R Z6821 u24 24) u104 104),(R u65 Z64 65)⟩,⟨Z997,(R Z4162 u106 106),Z7716,Z997⟩,⟨Z1729,(R (R (R Z4898 u60 60) u72 72) u124 124),Z1729,Z1729⟩,⟨(R Z2456 u64 64),Z5806,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z268,Z3463,Z6994,Z268⟩,⟨Z1180,(R (R Z4360 u60 60) u124 124),Z1180,Z1180⟩,⟨Z1868,(R Z5322 u84 84),Z1868,Z1868⟩,⟨(R u49 Z2579 49),Z6057,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z491,Z3675,(R Z7308 u24 24),Z491⟩,⟨Z1360,(R Z4551 u96 96),Z1360,Z1360⟩,⟨(R Z2051 u39 39),(R Z5493 u106 106),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2772,(R Z6404 u24 24),Z2772,Z2772⟩⟩,⟨⟨Z715,Z3857,(R Z7540 u104 104),Z715⟩,⟨(R u93 Z1488 93),(R (R Z4712 u60 60) u124 124),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R Z5669 u60 60) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R u113 Z2927 113),Z6580,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u128 (R Z3311 u124 124) 128),Z6842,(R u1 Z101 1)⟩,⟨(R u93 Z1070 93),(R Z4210 u96 96),(R Z7771 u104 104),(R u93 Z1070 93)⟩,⟨(R Z1786 u39 39),Z5121,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2496 49),(R Z5852 u106 106),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z299 u72 72),Z3510,Z7085,(R Z299 u72 72)⟩,⟨Z1199,Z4416,Z1199,Z1199⟩,⟨Z1935,(R (R Z5375 u84 84) u106 106),Z1935,Z1935⟩,⟨(R u113 Z2617 113),Z6132,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z538,Z3733,Z7343,Z538⟩,⟨Z1392,(R Z4595 u106 106),Z1392,Z1392⟩,⟨Z2156,(R Z5537 u96 96),Z2156,Z2156⟩,⟨Z2791,(R Z6454 u24 24),Z2791,Z2791⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z3885,Z7581,(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u29 Z1504 29),(R (R (R Z4781 u60 60) u72 72) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2316 109),(R (R (R Z5714 u60 60) u96 96) u124 124),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z2972 u60 60),Z6632,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3038,(R Z6723 u104 104),(R u65 Z19 65)⟩,⟨Z928,(R (R Z4023 u72 72) u106 106),(R Z7658 u24 24),Z928⟩,⟨(R u29 Z1565 29),(R Z4832 u72 72),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2337 45),(R Z5752 u96 96),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u12 Z158 12),Z3357,(R Z6920 u24 24),(R u12 Z158 12)⟩,⟨Z1132,(R Z4254 u84 84),Z1132,Z1132⟩,⟨Z1825,(R (R Z5191 u60 60) u124 124),Z1825,Z1825⟩,⟨(R u113 Z2520 113),Z5968,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z357,Z3596,(R Z7176 u24 24),Z357⟩,⟨Z1315,Z4498,Z1315,Z1315⟩,⟨(R Z1972 u104 104),(R (R (R Z5412 u60 60) u84 84) u124 124),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2713 113),Z6252,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u12 Z579 12),Z3795,(R Z7502 u24 24),(R u12 Z579 12)⟩,⟨(R u12 Z1416 12),(R (R (R Z4662 u60 60) u106 106) u124 124),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2222,(R (R Z5578 u60 60) u124 124),Z2222,Z2222⟩,⟨Z2831,Z6500,Z2831,Z2831⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u109 (R u93 Z3147 93) 109),(R Z6794 u24 24),(R u1 Z36 1)⟩,⟨Z979,(R Z4048 u72 72),(R Z7697 u104 104),Z979⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z4865 u60 60) u72 72) u124 124),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2398 45),(R (R Z5783 u60 60) u124 124),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3412,Z6964,(R u65 Z232 65)⟩,⟨Z1148,(R Z4326 u96 96),Z1148,Z1148⟩,⟨Z1847,(R Z5292 u106 106),Z1847,Z1847⟩,⟨(R u113 Z2552 113),Z6004,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3644,(R Z7231 u24 24),(R u65 Z447 65)⟩,⟨Z1346,(R Z4537 u96 96),Z1346,Z1346⟩,⟨(R (R u103 Z2028 103) u104 104),(R (R (R Z5461 u60 60) u96 96) u124 124),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2753,Z6366,Z2753,Z2753⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3829,Z7522,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1471 29),Z4687,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2243,Z5638,Z2243,Z2243⟩,⟨Z2873,Z6543,Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3229,(R Z6826 u24 24),(R u65 Z68 65)⟩,⟨Z1004,(R (R Z4179 u60 60) u124 124),Z7727,Z1004⟩,⟨Z1734,(R Z4903 u72 72),Z1734,Z1734⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z5814 u60 60) u124 124),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z281,Z3488,Z7016,Z281⟩,⟨Z1184,Z4368,Z1184,Z1184⟩,⟨(R u45 Z1880 45),(R Z5342 u84 84),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2589 49),Z6064,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z3690,(R Z7312 u104 104),(R (R Z508 u76 76) u106 106)⟩,⟨Z1376,(R Z4563 u106 106),Z1376,Z1376⟩,⟨Z2056,Z5499,Z2056,Z2056⟩,⟨Z2776,(R Z6420 u104 104),Z2776,Z2776⟩⟩,⟨⟨(R Z746 u16 16),Z3873,(R Z7544 u104 104),(R Z746 u16 16)⟩,⟨(R u93 Z1492 93),(R (R Z4723 u60 60) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2297 45),(R (R Z5677 u60 60) u124 124),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u113 Z2939 113),Z6596,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u128 (R (R Z3315 u96 96) u124 124) 128),Z6850,(R u65 Z115 65)⟩,⟨(R u93 Z1083 93),(R Z4226 u106 106),(R Z7797 u104 104),(R u93 Z1083 93)⟩,⟨(R u103 Z1796 103),(R (R (R Z5145 u60 60) u96 96) u124 124),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2503 49),Z5859,(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨Z305,Z3528,Z7089,Z305⟩,⟨(R (R Z1249 u84 84) u96 96),(R Z4426 u96 96),(R (R Z1249 u84 84) u96 96),(R (R Z1249 u84 84) u96 96)⟩,⟨Z1940,(R Z5380 u84 84),Z1940,Z1940⟩,⟨(R Z2649 u60 60),Z6178,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z555,Z3756,Z7347,Z555⟩,⟨Z1396,Z4603,Z1396,Z1396⟩,⟨Z2161,(R Z5541 u96 96),Z2161,Z2161⟩,⟨Z2805,(R (R Z6462 u24 24) u104 104),Z2805,Z2805⟩⟩,⟨⟨(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),(R Z3979 u72 72),(R Z7605 u104 104),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96)⟩,⟨(R u29 Z1508 29),(R (R Z4789 u72 72) u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2320 109),(R (R (R Z5722 u60 60) u96 96) u124 124),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z2994 u124 124),Z6648,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3044,Z6737,(R u65 Z23 65)⟩,⟨(R Z932 u84 84),(R Z4030 u72 72),(R (R Z7664 u24 24) u104 104),(R Z932 u84 84)⟩,⟨(R u29 Z1569 29),(R Z4848 u72 72),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2358 109),(R (R Z5758 u60 60) u124 124),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3375,(R Z6947 u24 24),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1136,(R Z4277 u84 84),Z1136,Z1136⟩,⟨Z1829,(R (R Z5219 u60 60) u124 124),Z1829,Z1829⟩,⟨(R u49 Z2524 49),Z5980,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3616,Z7202,(R Z375 u16 16)⟩,⟨Z1323,Z4506,Z1323,Z1323⟩,⟨(R Z1976 u104 104),(R Z5420 u96 96),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u113 Z2726 113),(R Z6264 u104 104),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z3810,(R Z7506 u24 24),(R (R u12 Z586 12) u16 16)⟩,⟨Z1424,(R Z4667 u106 106),Z1424,Z1424⟩,⟨Z2229,Z5586,Z2229,Z2229⟩,⟨Z2840,Z6516,Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3176,Z6800,(R u1 Z40 1)⟩,⟨(R Z983 u84 84),Z4132,(R Z7705 u104 104),(R Z983 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z4875 u72 72),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z5787 u60 60) u124 124),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z250,Z3451,(R Z6975 u24 24),Z250⟩,⟨Z1167,(R Z4342 u106 106),Z1167,Z1167⟩,⟨Z1854,Z5302,Z1854,Z1854⟩,⟨(R u113 Z2556 113),Z6016,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u12 Z460 12),Z3651,(R Z7249 u104 104),(R u12 Z460 12)⟩,⟨Z1350,(R (R (R Z4542 u60 60) u96 96) u124 124),Z1350,Z1350⟩,⟨Z2043,(R Z5474 u106 106),Z2043,Z2043⟩,⟨Z2757,Z6376,Z2757,Z2757⟩⟩,⟨⟨(R Z694 u16 16),Z3845,Z7526,(R Z694 u16 16)⟩,⟨(R u29 Z1475 29),(R (R Z4698 u60 60) u124 124),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2253,(R (R Z5647 u60 60) u124 124),Z2253,Z2253⟩,⟨(R u128 Z2881 128),Z6556,(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩⟩,⟨⟨⟨Z87,(R u128 Z3242 128),Z6832,Z87⟩,⟨(R Z1014 u24 24),Z4186,(R Z7741 u104 104),(R Z1014 u24 24)⟩,⟨Z1751,(R Z5082 u84 84),Z1751,Z1751⟩,⟨(R u80 Z2474 80),(R (R (R Z5840 u60 60) u106 106) u124 124),(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨Z291,Z3495,Z7029,Z291⟩,⟨Z1191,Z4386,Z1191,Z1191⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5353 u84 84),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2603 113),Z6080,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u12 Z513 12),Z3710,Z7316,(R u12 Z513 12)⟩,⟨Z1382,(R (R Z4577 u60 60) u124 124),Z1382,Z1382⟩,⟨(R u109 Z2121 109),(R (R Z5506 u60 60) u124 124),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2780,Z6432,Z2780,Z2780⟩⟩,⟨⟨(R u80 Z756 80),Z3877,Z7550,(R u80 Z756 80)⟩,⟨(R u93 Z1496 93),(R (R Z4728 u60 60) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2303 45),(R (R Z5695 u60 60) u124 124),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2953,(R Z6604 u104 104),Z2953,Z2953⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3319,(R Z6858 u104 104),(R u65 Z125 65)⟩,⟨Z1114,Z4234,(R Z7803 u104 104),Z1114⟩,⟨Z1800,(R Z5158 u106 106),Z1800,Z1800⟩,⟨(R u113 Z2508 113),(R (R Z5866 u60 60) u124 124),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3540,Z7093,(R Z323 u39 39)⟩,⟨Z1254,Z4451,Z1254,Z1254⟩,⟨Z1946,(R Z5385 u84 84),Z1946,Z1946⟩,⟨(R Z2653 u60 60),(R Z6188 u24 24),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R Z559 u76 76),Z3761,(R Z7372 u104 104),(R Z559 u76 76)⟩,⟨Z1403,(R (R Z4611 u60 60) u124 124),Z1403,Z1403⟩,⟨Z2196,Z5554,Z2196,Z2196⟩,⟨(R Z2813 u39 39),(R Z6467 u24 24),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z3990 u72 72),(R Z7634 u24 24),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1532 93),(R (R (R (R Z4796 u60 60) u72 72) u84 84) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2324 109),(R (R Z5736 u96 96) u106 106),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z2998 u106 106) u124 124),Z6668,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3016,Z6683,(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4006 u72 72) u96 96),(R Z7639 u24 24),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1552 u96 96),(R Z4811 u72 72),(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u45 Z2330 45),(R (R (R Z5744 u60 60) u96 96) u124 124),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u65 Z130 65),Z3331,Z6876,(R u65 Z130 65)⟩,⟨(R Z1121 u24 24),(R (R Z4243 u60 60) u124 124),Z7844,(R Z1121 u24 24)⟩,⟨Z1818,(R (R (R Z5175 u60 60) u106 106) u124 124),Z1818,Z1818⟩,⟨(R u113 Z2513 113),(R (R Z5872 u60 60) u124 124),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3572,(R (R Z7110 u24 24) u104 104),(R u103 Z342 103)⟩,⟨(R u93 Z1286 93),(R (R Z4460 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1956,(R (R Z5399 u84 84) u106 106),Z1956,Z1956⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z6204 u104 104),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z564,Z3767,Z7491,Z564⟩,⟨Z1409,(R Z4651 u106 106),Z1409,Z1409⟩,⟨Z2209,(R (R (R Z5569 u60 60) u106 106) u124 124),Z2209,Z2209⟩,⟨(R u103 Z2821 103),(R Z6476 u24 24),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3049 u124 124),Z6757,(R u65 Z28 65)⟩,⟨Z953,(R (R (R Z4038 u60 60) u72 72) u124 124),(R Z7680 u24 24),Z953⟩,⟨(R u93 Z1594 93),(R (R (R (R Z4856 u60 60) u72 72) u96 96) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2381 u106 106),(R Z5773 u106 106),(R Z2381 u106 106),(R Z2381 u106 106)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3392,Z6952,(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1141,(R Z4296 u84 84),Z1141,Z1141⟩,⟨Z1834,(R (R Z5255 u60 60) u124 124),Z1834,Z1834⟩,⟨(R u49 Z2529 49),Z5992,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3632,Z7208,(R u1 Z408 1)⟩,⟨Z1336,(R Z4519 u96 96),Z1336,Z1336⟩,⟨(R u103 Z2021 103),Z5441,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2742,Z6350,Z2742,Z2742⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3821,Z7512,(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R (R Z1462 u76 76) u96 96) u124 124),Z4674,(R (R (R Z1462 u76 76) u96 96) u124 124),(R (R (R Z1462 u76 76) u96 96) u124 124)⟩,⟨Z2236,(R Z5606 u96 96),Z2236,Z2236⟩,⟨(R (R Z2864 u24 24) u64 64),Z6534,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u128 Z3195 128),Z6812,(R u1 Z45 1)⟩,⟨Z991,Z4151,Z7712,Z991⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z4888 u72 72) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2424 109),(R Z5800 u106 106),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z262,Z3458,Z6986,Z262⟩,⟨Z1177,Z4352,Z1177,Z1177⟩,⟨(R Z1865 u104 104),(R Z5317 u84 84),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u49 Z2576 49),Z6052,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u12 Z475 12),Z3660,Z7278,(R u12 Z475 12)⟩,⟨Z1357,(R Z4547 u96 96),Z1357,Z1357⟩,⟨Z2048,(R Z5488 u106 106),Z2048,Z2048⟩,⟨Z2769,Z6392,Z2769,Z2769⟩⟩,⟨⟨(R u80 Z711 80),Z3854,Z7533,(R u80 Z711 80)⟩,⟨(R u93 Z1485 93),Z4706,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2273,(R (R (R Z5660 u60 60) u96 96) u124 124),Z2273,Z2273⟩,⟨(R u49 Z2902 49),Z6573,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u128 Z3293 128),Z6839,(R u1 Z92 1)⟩,⟨(R u29 Z1051 29),Z4198,Z7761,(R u29 Z1051 29)⟩,⟨(R Z1762 u106 106),Z5109,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2492 49),(R Z5849 u106 106),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3503,Z7082,(R Z296 u72 72)⟩,⟨Z1196,(R (R Z4411 u60 60) u124 124),Z1196,Z1196⟩,⟨Z1928,(R (R Z5368 u84 84) u96 96),Z1928,Z1928⟩,⟨(R u113 Z2614 113),Z6116,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u12 Z522 12),Z3724,(R (R Z7335 u24 24) u104 104),(R u12 Z522 12)⟩,⟨Z1389,Z4584,Z1389,Z1389⟩,⟨Z2150,(R (R Z5529 u60 60) u124 124),Z2150,Z2150⟩,⟨Z2785,(R Z6450 u24 24),Z2785,Z2785⟩⟩,⟨⟨Z776,Z3882,(R Z7571 u24 24),Z776⟩,⟨(R u29 Z1501 29),(R Z4754 u72 72),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2313 109),(R (R Z5705 u60 60) u124 124),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z2968 u60 60),(R Z6620 u104 104),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3023 u60 60),(R Z6719 u24 24),(R u1 Z14 1)⟩,⟨Z907,(R Z4014 u72 72),(R Z7645 u24 24),Z907⟩,⟨(R u29 Z1556 29),(R (R (R Z4823 u60 60) u72 72) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2334 45),(R Z5749 u96 96),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u12 Z149 12),Z3339,Z6894,(R u12 Z149 12)⟩,⟨Z1127,Z4250,Z1127,Z1127⟩,⟨Z1822,(R (R Z5184 u60 60) u124 124),Z1822,Z1822⟩,⟨(R u113 Z2517 113),Z5956,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3591,(R Z7145 u104 104),(R u103 Z346 103)⟩,⟨(R u93 Z1299 93),Z4478,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1968,(R Z5407 u84 84),Z1968,Z1968⟩,⟨(R u49 Z2682 49),Z6224,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u12 Z573 12),Z3774,Z7495,(R u12 Z573 12)⟩,⟨Z1413,(R Z4659 u106 106),Z1413,Z1413⟩,⟨Z2217,Z5573,Z2217,Z2217⟩,⟨Z2828,(R Z6486 u24 24),Z2828,Z2828⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u45 (R u29 Z3115 29) 45),(R Z6771 u104 104),(R u65 Z32 65)⟩,⟨Z959,(R Z4043 u72 72),Z7691,Z959⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z4861 u72 72) u106 106),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u45 Z2386 45),Z5779,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3397,Z6956,(R u65 Z221 65)⟩,⟨Z1145,Z4314,Z1145,Z1145⟩,⟨Z1838,Z5279,Z1838,Z1838⟩,⟨(R u113 Z2549 113),(R Z6000 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3639,Z7213,(R u65 Z440 65)⟩,⟨Z1343,(R Z4530 u96 96),Z1343,Z1343⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R Z5457 u96 96) u106 106),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2750,Z6360,Z2750,Z2750⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3826,Z7516,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1468 29),(R (R Z4682 u60 60) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2240,Z5620,Z2240,Z2240⟩,⟨(R u128 Z2868 128),(R Z6540 u104 104),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3209,(R Z6822 u24 24),(R u65 Z65 65)⟩,⟨Z998,(R Z4163 u106 106),Z7720,Z998⟩,⟨Z1730,(R Z4900 u72 72),Z1730,Z1730⟩,⟨(R Z2457 u16 16),(R (R Z5808 u60 60) u124 124),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z269,Z3464,Z7002,Z269⟩,⟨Z1181,Z4362,Z1181,Z1181⟩,⟨(R Z1869 u104 104),(R (R (R Z5324 u60 60) u84 84) u124 124),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u49 Z2586 49),Z6059,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z502,Z3677,Z7309,Z502⟩,⟨Z1368,(R Z4552 u96 96),Z1368,Z1368⟩,⟨(R Z2052 u39 39),Z5495,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2773,Z6408,Z2773,Z2773⟩⟩,⟨⟨Z722,Z3861,(R Z7541 u104 104),Z722⟩,⟨(R u93 Z1489 93),Z4716,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),Z5671,(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨(R u113 Z2928 113),Z6584,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u128 (R (R Z3312 u96 96) u124 124) 128),Z6843,(R u1 Z102 1)⟩,⟨(R u93 Z1076 93),Z4216,Z7776,(R u93 Z1076 93)⟩,⟨(R Z1787 u39 39),(R (R Z5124 u60 60) u124 124),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2497 49),(R (R Z5854 u60 60) u124 124),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z300,Z3512,Z7086,Z300⟩,⟨Z1200,Z4418,Z1200,Z1200⟩,⟨Z1936,(R Z5377 u84 84),Z1936,Z1936⟩,⟨Z2626,(R Z6140 u104 104),Z2626,Z2626⟩⟩,⟨⟨Z550,Z3735,Z7344,Z550⟩,⟨Z1393,(R Z4596 u106 106),Z1393,Z1393⟩,⟨Z2157,(R Z5538 u96 96),Z2157,Z2157⟩,⟨Z2794,(R Z6456 u24 24),Z2794,Z2794⟩⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u96 96),Z3886,Z7582,(R (R u80 (R Z826 u76 76) 80) u96 96)⟩,⟨(R u29 Z1505 29),(R (R Z4784 u72 72) u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2317 109),(R Z5716 u96 96),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2979,Z6636,Z2979,Z2979⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3041,Z6724,(R u65 Z20 65)⟩,⟨Z929,(R (R Z4024 u72 72) u106 106),(R (R Z7660 u24 24) u104 104),Z929⟩,⟨(R u29 Z1566 29),(R (R (R Z4835 u60 60) u72 72) u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2338 45),(R Z5754 u106 106),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u12 Z159 12),Z3359,Z6921,(R u12 Z159 12)⟩,⟨Z1133,(R (R Z4270 u84 84) u96 96),Z1133,Z1133⟩,⟨Z1826,(R Z5198 u84 84),Z1826,Z1826⟩,⟨(R u113 Z2521 113),Z5974,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z360,Z3613,Z7177,Z360⟩,⟨Z1316,(R (R Z4502 u60 60) u124 124),Z1316,Z1316⟩,⟨(R Z1973 u104 104),(R (R (R Z5415 u60 60) u84 84) u124 124),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u113 Z2714 113),Z6253,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u12 Z580 12),Z3797,(R Z7503 u24 24),(R u12 Z580 12)⟩,⟨Z1418,(R (R (R Z4663 u60 60) u106 106) u124 124),Z1418,Z1418⟩,⟨Z2223,(R (R Z5581 u60 60) u124 124),Z2223,Z2223⟩,⟨(R u103 Z2832 103),(R Z6504 u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u109 (R u93 Z3150 93) 109),Z6795,(R u1 Z37 1)⟩,⟨Z980,Z4124,Z7698,Z980⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z4869 u72 72) u106 106),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2409 109),Z5784,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3427,Z6966,(R u65 Z233 65)⟩,⟨Z1160,(R Z4328 u96 96),Z1160,Z1160⟩,⟨Z1848,(R (R (R Z5295 u60 60) u106 106) u124 124),Z1848,Z1848⟩,⟨(R u113 Z2553 113),Z6006,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3645,(R Z7235 u24 24),(R u65 Z452 65)⟩,⟨Z1347,(R Z4538 u96 96),Z1347,Z1347⟩,⟨(R u103 Z2029 103),(R Z5462 u96 96),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2754,Z6368,Z2754,Z2754⟩⟩,⟨⟨Z671,Z3830,(R Z7523 u104 104),Z671⟩,⟨(R u29 Z1472 29),Z4690,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u12 Z2246 12),(R (R Z5640 u60 60) u124 124),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u128 Z2875 128),Z6544,(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3233 u64 64),Z6829,(R u65 Z69 65)⟩,⟨Z1005,(R (R Z4180 u60 60) u124 124),(R Z7733 u104 104),Z1005⟩,⟨Z1735,(R (R Z5070 u60 60) u124 124),Z1735,Z1735⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z5815 u60 60) u124 124),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z282,Z3489,Z7017,Z282⟩,⟨Z1186,(R Z4378 u96 96),Z1186,Z1186⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5345 u84 84) u106 106),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2590 49),Z6068,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3691,Z7313,(R (R Z509 u76 76) u106 106)⟩,⟨Z1378,(R Z4564 u106 106),Z1378,Z1378⟩,⟨Z2083,(R (R Z5500 u60 60) u124 124),Z2083,Z2083⟩,⟨Z2777,Z6424,Z2777,Z2777⟩⟩,⟨⟨(R Z747 u16 16),Z3874,Z7546,(R Z747 u16 16)⟩,⟨(R u93 Z1493 93),(R (R Z4724 u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2299 45),(R Z5688 u106 106),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2942,(R Z6601 u104 104),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u128 (R (R Z3316 u96 96) u124 124) 128),Z6851,(R u65 Z116 65)⟩,⟨Z1091,(R Z4227 u106 106),(R Z7798 u104 104),Z1091⟩,⟨(R u103 Z1797 103),Z5148,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2505 49),(R (R Z5860 u60 60) u124 124),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z306,Z3531,Z7090,Z306⟩,⟨(R (R Z1251 u72 72) u96 96),(R Z4442 u106 106),(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨Z1941,(R Z5381 u84 84),Z1941,Z1941⟩,⟨(R Z2650 u60 60),Z6180,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z556,Z3758,Z7348,Z556⟩,⟨Z1400,Z4604,Z1400,Z1400⟩,⟨Z2189,(R (R Z5548 u60 60) u124 124),Z2189,Z2189⟩,⟨(R Z2808 u39 39),(R (R Z6464 u24 24) u104 104),(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z830,(R Z3982 u72 72),Z7612,Z830⟩,⟨(R u29 Z1509 29),(R (R Z4790 u72 72) u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2321 109),(R Z5724 u96 96),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R Z2995 u106 106) u124 124),Z6656,(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3045,Z6748,(R u65 Z24 65)⟩,⟨(R Z933 u84 84),(R Z4031 u72 72),(R Z7667 u24 24),(R Z933 u84 84)⟩,⟨(R u93 Z1590 93),(R (R Z4850 u72 72) u96 96),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2359 109),Z5759,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3380,Z6948,(R (R Z189 u72 72) u76 76)⟩,⟨Z1137,(R Z4278 u84 84),Z1137,Z1137⟩,⟨Z1830,Z5229,Z1830,Z1830⟩,⟨(R u49 Z2525 49),(R Z5982 u24 24),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3617,(R Z7203 u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1327,Z4510,Z1327,Z1327⟩,⟨(R u103 Z2015 103),Z5425,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2731,Z6268,Z2731,Z2731⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z3811,(R Z7507 u24 24),(R (R u12 Z587 12) u16 16)⟩,⟨(R u12 Z1425 12),(R Z4668 u106 106),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2230,Z5593,Z2230,Z2230⟩,⟨Z2841,Z6520,Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3180 u64 64),(R Z6806 u24 24),(R u1 Z41 1)⟩,⟨(R Z984 u84 84),Z4136,(R Z7706 u104 104),(R Z984 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z4883 u72 72) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2420 109),(R Z5796 u106 106),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z251,Z3452,Z6982,Z251⟩,⟨(R Z1169 u24 24),(R Z4343 u106 106),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1858,(R (R Z5304 u60 60) u124 124),Z1858,Z1858⟩,⟨(R u113 Z2557 113),Z6020,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u12 Z463 12),Z3652,Z7250,(R u12 Z463 12)⟩,⟨Z1353,(R (R (R Z4543 u60 60) u96 96) u124 124),Z1353,Z1353⟩,⟨Z2044,Z5475,Z2044,Z2044⟩,⟨Z2762,Z6378,Z2762,Z2762⟩⟩,⟨⟨(R Z695 u16 16),Z3847,Z7527,(R Z695 u16 16)⟩,⟨(R u29 Z1476 29),(R (R Z4699 u60 60) u124 124),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u12 Z2255 12),(R (R Z5650 u60 60) u124 124),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u128 Z2884 128),Z6560,(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩⟩,⟨⟨⟨Z88,(R u128 Z3245 128),Z6833,Z88⟩,⟨(R Z1015 u24 24),Z4187,(R Z7742 u104 104),(R Z1015 u24 24)⟩,⟨Z1754,(R (R (R Z5085 u60 60) u84 84) u124 124),Z1754,Z1754⟩,⟨(R u128 (R u80 Z2477 80) 128),(R Z5841 u106 106),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩⟩,⟨⟨Z292,Z3496,Z7032,Z292⟩,⟨Z1192,Z4388,Z1192,Z1192⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R (R Z5360 u60 60) u84 84) u124 124),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2604 113),Z6084,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u12 Z516 12),Z3716,Z7318,(R u12 Z516 12)⟩,⟨Z1383,(R (R Z4578 u60 60) u124 124),Z1383,Z1383⟩,⟨(R u109 Z2122 109),(R (R Z5507 u60 60) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2781,Z6436,Z2781,Z2781⟩⟩,⟨⟨(R u80 Z757 80),Z3878,Z7559,(R u80 Z757 80)⟩,⟨(R u93 Z1497 93),Z4730,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2304 45),(R (R Z5699 u60 60) u124 124),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2956,(R Z6606 u104 104),Z2956,Z2956⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3320,(R Z6859 u104 104),(R u65 Z126 65)⟩,⟨(R Z1116 u24 24),Z4238,(R Z7810 u104 104),(R Z1116 u24 24)⟩,⟨(R u103 Z1808 103),Z5159,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2509 113),(R (R Z5867 u60 60) u124 124),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z324 u39 39),Z3542,(R Z7095 u24 24),(R Z324 u39 39)⟩,⟨(R u29 Z1255 29),Z4452,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1947,(R Z5386 u84 84),Z1947,Z1947⟩,⟨(R Z2654 u60 60),Z6192,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R Z560 u76 76),Z3762,Z7383,(R Z560 u76 76)⟩,⟨Z1404,(R (R Z4612 u60 60) u124 124),Z1404,Z1404⟩,⟨Z2197,(R (R Z5556 u60 60) u124 124),Z2197,Z2197⟩,⟨(R u103 Z2816 103),(R Z6468 u24 24),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z3992 u72 72),(R (R Z7635 u24 24) u104 104),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1533 93),(R (R Z4798 u72 72) u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2325 109),(R (R Z5737 u96 96) u106 106),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2999,Z6676,Z2999,Z2999⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40453 ok40453)
