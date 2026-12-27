import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s35581 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14020088513050675216444) (lf 57349) (lf 57349)) (node (lf 10847144912193109418018) (lf 810737553727979550) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 175926223011896) (lf 9150503881753393463326) (lf 175926223011896) (lf 175926223011896)) (node (lf 1843409) (lf 828759097989333006) (lf 1843409) (lf 1843409))) (node (node (lf 1122313) (lf 3277079) (lf 1122313) (lf 1122313)) (node (lf 103915728511117) (lf 6641602564839673528336) (lf 103915728511117) (lf 103915728511117)) (node (lf 128106595147913) (lf 864790089736650804) (lf 128106595147913) (lf 128106595147913)) (node (lf 13282196222757368004680) (lf 8707754997987748134934) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 6420178585566483398790) (lf 3490127) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8929043885775664726162) (lf 116558836432926) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62128917192783) (lf 1080976068271784012) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856897071) (lf 15839133804) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 12282159239) (lf 9664225296) (lf 12282159239) (lf 12282159239)) (node (lf 16711622839) (lf 117661166649416) (lf 16711622839) (lf 16711622839)) (node (lf 135804653068487) (lf 11812274184) (lf 135804653068487) (lf 135804653068487)) (node (lf 139104933028053) (lf 135256305746036) (lf 139104933028053) (lf 139104933028053)))) (node (node (node (lf 1204363) (lf 2072801) (lf 1204363) (lf 1204363)) (node (lf 15637733541) (lf 864790095440904244) (lf 15637733541) (lf 15637733541)) (node (lf 1613893) (lf 6715398563727063498796) (lf 1613893) (lf 1613893)) (node (lf 1925283) (lf 8707754993589701623822) (lf 1925283) (lf 1925283))) (node (node (lf 13490069641) (lf 3227943) (lf 13490069641) (lf 13490069641)) (node (lf 11142112669538808283150) (lf 7379508356586416799760) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 42336231399437) (lf 8265096207105371308084) (lf 42336231399437) (lf 42336231399437)) (node (lf 9150666052579048063176) (lf 134151425392676) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 9731956873) (lf 3473761) (lf 9731956873) (lf 9731956873)) (node (lf 6936804533563976614036) (lf 131952938975276) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 132506252353741) (lf 9298167936022699835476) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129722695761) (lf 9002947957855609290808) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1515669) (lf 1135014318145765392) (lf 1515669) (lf 1515669)) (node (lf 417835) (lf 16643981390) (lf 417835) (lf 417835)) (node (lf 778267) (lf 114358336749576) (lf 778267) (lf 778267)) (lf 66528440377399))) (node (node (node (lf 9463472261) (lf 1135043461647171776) (lf 9463472261) (lf 9463472261)) (node (lf 1044931881714614408) (lf 963886881576763476) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 7822338331541218279556) (lf 8265006130714777223212) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241445) (lf 11812372500) (lf 15638241445) (lf 15638241445))) (node (node (lf 42332338626565) (lf 3424567) (lf 42332338626565) (lf 42332338626565)) (node (lf 7010555477762724118670) (lf 7527136352371890192400) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 121510062301381) (lf 1008906378532208694) (lf 121510062301381) (lf 121510062301381)) (node (lf 68727060930605) (lf 9002947947960004640806) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14161191059) (lf 3211631) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 105565196386356) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16309215443) (lf 96767426281486) (lf 16309215443) (lf 16309215443)) (node (lf 16175177905) (lf 9002947964452679057476) (lf 16175177905) (lf 16175177905))) (node (node (lf 8191210140077751713934) (lf 12885426211) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8389140541) (lf 138555109113976) (lf 8389140541) (lf 8389140541)) (node (lf 6510321741) (lf 936845488912203788) (lf 6510321741) (lf 6510321741)) (lf 136905775440087))) (node (node (node (lf 1543626759) (lf 3383707) (lf 1543626759) (lf 1543626759)) (node (lf 1417261) (lf 116557896908816) (lf 1417261) (lf 1417261)) (node (lf 1646665) (lf 8265042160611307880494) (lf 1646665) (lf 1646665)) (node (lf 7986798631) (lf 882802294054748182) (lf 7986798631) (lf 7986798631))) (node (node (lf 918828891447050372) (lf 3547567) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16174686381) (lf 1116971880478785552) (lf 16174686381) (lf 16174686381)) (node (lf 44535523106831) (lf 1008911876090347584) (lf 44535523106831) (lf 44535523106831)) (node (lf 139104396091565) (lf 13154779204) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 117110136283269) (lf 3424633) (lf 117110136283269) (lf 117110136283269)) (node (lf 1515577) (lf 123157516910646) (lf 1515577) (lf 1515577)) (node (lf 990909030104334484) (lf 8781280757807751200776) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2007157) (lf 130855172161606) (lf 2007157) (lf 2007157))) (node (node (lf 10773348927598900822020) (lf 14362001475) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4228243487) (lf 9150395795362336374814) (lf 4228243487) (lf 4228243487)) (node (lf 6376054815) (lf 6789077437138304417806) (lf 6376054815) (lf 6376054815)) (lf 1693419988264583272)))) (node (node (node (node (lf 548871) (lf 16980549821) (lf 548871) (lf 548871)) (node (lf 11745419399) (lf 810742501865848876) (lf 11745419399) (lf 11745419399)) (node (lf 1581245) (lf 1008893184392675358) (lf 1581245) (lf 1581245)) (node (lf 106994141370981130044981282) (lf 11812323342) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1188989884648439812) (lf 3440927) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 130304812884133) (lf 8855211853688846254096) (lf 130304812884133) (lf 130304812884133)) (node (lf 1044945627757707400) (lf 9298023803242437673012) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 136904835915977) (lf 9076734915458884042774) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 783713206245908614) (lf 3359063) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 31339638464533) (lf 136350046027806) (lf 31339638464533) (lf 31339638464533)) (node (lf 62127843418185) (lf 9150666036628746534988) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194347) (lf 1062977067220303976) (lf 16175194347) (lf 16175194347))) (node (node (lf 118208171532435) (lf 878296495001272336) (lf 118208171532435) (lf 118208171532435)) (node (lf 16711622837) (lf 138551887888456) (lf 16711622837) (lf 16711622837)) (node (lf 999917328870719638) (lf 1107982274484158472) (lf 999917328870719638) (lf 999917328870719638)) (lf 136905641074869))) (node (node (node (lf 1597587) (lf 2040001) (lf 1597587) (lf 1597587)) (node (lf 15637880999) (lf 1008906383028650038) (lf 15637880999) (lf 15637880999)) (node (lf 97926681079912863791333380) (lf 9150368781461153497132) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 8781587005880947834894) (lf 1876069) (lf 1876069))) (node (node (lf 9597722763) (lf 3375405) (lf 9597722763) (lf 9597722763)) (node (lf 11142328850567594819598) (lf 8855247882485865283600) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51132458639373) (lf 9298167918430513791028) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040960235) (lf 936845490657034278) (lf 16040960235) (lf 16040960235))) (node (node (lf 9731940489) (lf 3162467) (lf 9731940489) (lf 9731940489)) (node (lf 9002857884217955877012) (lf 100067235512366) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1080987069898653896) (lf 9298240000213807661152) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1657386792662138960) (lf 134152767569976) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1302683) (lf 11544059948) (lf 1302683) (lf 1302683)) (node (lf 1548459) (lf 131955623329876) (lf 1548459) (lf 1548459)) (node (lf 1810643) (lf 9076734907762302648328) (lf 1810643) (lf 1810643)) (lf 65428660084791))) (node (node (node (lf 10000375941) (lf 3219847) (lf 10000375941) (lf 10000375941)) (node (lf 1400875) (lf 1080987068958376032) (lf 1400875) (lf 1400875)) (node (lf 1630279) (lf 8855446056262632734764) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 114359142055956) (lf 16443547845) (lf 16443547845))) (node (node (lf 9887797105876965343236) (lf 3211577) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8781505959783715618958) (lf 8855301925681393827856) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121510062301325) (lf 9298167919530025418806) (lf 121510062301325) (lf 121510062301325)) (node (lf 110016382146554406048989228) (lf 134151559610406) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7748434236364146507923) (lf 3457393) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 116560312827956) (lf 100617327796375) (lf 100617327796375)) (node (lf 1744981) (lf 101166881374235) (lf 1744981) (lf 1744981)) (node (lf 132506789224625) (lf 130855037943876) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1581201) (lf 13423108168) (lf 1581201) (lf 1581201)) (node (lf 12953559221) (lf 9150359766565317345310) (lf 12953559221) (lf 12953559221)) (node (lf 15101305045) (lf 8707691942095406694412) (lf 15101305045) (lf 15101305045)) (lf 16577880247))) (node (node (node (lf 4765048839) (lf 3293449) (lf 4765048839) (lf 4765048839)) (node (lf 59926403915789) (lf 136349106503696) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729796874311) (lf 1080959575597367342) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257863) (lf 1071953478404653078) (lf 15638257863) (lf 15638257863))) (node (node (lf 25840603766799) (lf 3260741) (lf 25840603766799) (lf 25840603766799)) (node (lf 16174686353) (lf 9298113855443775946768) (lf 16174686353) (lf 16174686353)) (node (lf 100948774286038799349235726) (lf 8855401031261475225664) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 130307497500845) (lf 13288996934) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 30238650327047) (lf 3187075) (lf 30238650327047) (lf 30238650327047)) (node (lf 66524816023605) (lf 109964048269376) (lf 66524816023605) (lf 66524816023605)) (node (lf 1098999269653250196) (lf 9002650693891923230728) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 68727329415221) (lf 129756331606096) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 15369347237) (lf 15033172035) (lf 15369347237) (lf 15369347237)) (node (lf 12819292335) (lf 8855256897381701435422) (lf 12819292335) (lf 12819292335)) (node (lf 1827031) (lf 82472901722126) (lf 1827031) (lf 1827031)) (lf 16712130805)))) (node (node (node (node (lf 1138821) (lf 2023663) (lf 1138821) (lf 1138821)) (node (lf 15503515783) (lf 819750800632234030) (lf 15503515783) (lf 15503515783)) (node (lf 565315) (lf 8855392005370522796062) (lf 565315) (lf 565315)) (node (lf 1876163) (lf 7305739393590442262542) (lf 1876163) (lf 1876163))) (node (node (lf 9731907719) (lf 3178789) (lf 9731907719) (lf 9731907719)) (node (lf 8707655931444491223180) (lf 6715398548333900709904) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5302231115) (lf 9150485879449511854132) (lf 5302231115) (lf 5302231115)) (node (lf 16175145189) (lf 135249997512726) (lf 16175145189) (lf 16175145189))) (node (node (lf 44531361898509) (lf 3539287) (lf 44531361898509) (lf 44531361898509)) (node (lf 93089501971846011145191444) (lf 100067101294636) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 62127843418129) (lf 1117009263874179150) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175194287) (lf 7674728341350577111096) (lf 16175194287) (lf 16175194287))) (node (node (lf 118209782210711) (lf 864780748316999696) (lf 118209782210711) (lf 118209782210711)) (node (lf 499763) (lf 123158993305676) (lf 499763) (lf 499763)) (node (lf 9076798001593970114710) (lf 9002839845076273135624) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 134705544077493))) (node (node (node (lf 1409359877) (lf 16980582641) (lf 1409359877) (lf 1409359877)) (node (lf 15637815461) (lf 963882483530252364) (lf 15637815461) (lf 15637815461)) (node (lf 112713432342661) (lf 810742496161595436) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693637) (lf 129751902421006) (lf 7315693637) (lf 7315693637))) (node (node (lf 13624270987) (lf 3359023) (lf 13624270987) (lf 13624270987)) (node (lf 105015240155279) (lf 7379517363785671557136) (lf 105015240155279) (lf 105015240155279)) (node (lf 100344827885064449117683724) (lf 864791189248278582) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040943787) (lf 7674674288259443916838) (lf 16040943787) (lf 16040943787))) (node (node (lf 14026940553) (lf 3211625) (lf 14026940553) (lf 14026940553)) (node (lf 65425170178103) (lf 11677581358) (lf 65425170178103) (lf 65425170178103)) (node (lf 1080987069898621072) (lf 698136016694919176) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 132507192107185) (lf 8781713129760258621496) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10551816850382935736334) (lf 11677491246) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564827) (lf 131955757547606) (lf 1564827) (lf 1564827)) (node (lf 1827019) (lf 134149546344456) (lf 1827019) (lf 1827019)) (lf 113038991888536552793096246))) (node (node (node (lf 13221666949) (lf 3293443) (lf 13221666949) (lf 13221666949)) (node (lf 7181033515) (lf 94567664025616) (lf 7181033515) (lf 7181033515)) (node (lf 127008023060679) (lf 7379517380278345973806) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892455) (lf 7305649325995941199894) (lf 1892455) (lf 1892455))) (node (node (lf 112711552835723) (lf 3506491) (lf 112711552835723) (lf 112711552835723)) (node (lf 97318524526737) (lf 8855337954478412857360) (lf 97318524526737) (lf 97318524526737)) (node (lf 130305886822541) (lf 9150485886046581620800) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057873069) (lf 12349472824) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1243039678052057092) (lf 3359091) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 135802505322663) (lf 136351522422836) (lf 135802505322663) (lf 135802505322663)) (node (lf 12544308438262509879316) (lf 13154607172) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 111830139851395719213236274) (lf 9003074065242245660740) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 303139) (lf 13691805772) (lf 303139) (lf 303139)) (node (lf 16980091053) (lf 8855220868584682405918) (lf 16980091053) (lf 16980091053)) (node (lf 16980353237) (lf 9076734909961325903884) (lf 16980353237) (lf 16980353237)) (lf 16577650871))) (node (node (node (lf 13355786375) (lf 3244303) (lf 13355786375) (lf 13355786375)) (node (lf 11068532865973856059404) (lf 6715326490739862650896) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 44535120437257) (lf 8855392014166615818286) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911015) (lf 101165136543766) (lf 16040911015) (lf 16040911015))) (node (node (lf 43432789794823) (lf 3293511) (lf 43432789794823) (lf 43432789794823)) (node (lf 3691405331) (lf 94568603549726) (lf 3691405331) (lf 3691405331)) (node (lf 1712209) (lf 9298167925027583557696) (lf 1712209) (lf 1712209)) (node (lf 8855504637150434525356) (lf 1098987172541661254) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10256777031044682629126) (lf 3416479) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 106115288719541) (lf 117660629778496) (lf 106115288719541) (lf 106115288719541)) (node (lf 65426780905495) (lf 9002686722688942260232) (lf 65426780905495) (lf 65426780905495)) (node (lf 66528305913909) (lf 9003074071839315427408) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 99517413499013) (lf 16107724912) (lf 99517413499013) (lf 99517413499013)) (node (lf 1564847) (lf 7527136360068471586846) (lf 1564847) (lf 1564847)) (node (lf 1585320401457348688) (lf 9076473702282449567758) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 16712114409)))) (node (node (node (node (lf 1138823) (lf 1958079) (lf 1138823) (lf 1138823)) (node (lf 8486322024707295297670) (lf 107214061289518) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1614019) (lf 8855446048566051340318) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 107761669537806) (lf 1892547) (lf 1892547))) (node (node (lf 9731907717) (lf 3309861) (lf 9731907717) (lf 9731907717)) (node (lf 1433647) (lf 9150368766067990708240) (lf 1433647) (lf 1433647)) (node (lf 15772246155) (lf 9298077846437966217268) (lf 15772246155) (lf 15772246155)) (node (lf 136905372803273) (lf 1098975077108449316) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1225023080250851336) (lf 3318163) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 134702322573477) (lf 11543363628) (lf 134702322573477) (lf 134702322573477)) (node (lf 62128917192721) (lf 1117024657037197390) (lf 62128917192721) (lf 62128917192721)) (node (lf 1974385) (lf 114361557975096) (lf 1974385) (lf 1974385))) (node (node (lf 10134659209) (lf 1008895936393117712) (lf 10134659209) (lf 10134659209)) (node (lf 516147) (lf 14227767374) (lf 516147) (lf 516147)) (node (lf 1007709) (lf 9002893888271801679880) (lf 1007709) (lf 1007709)) (lf 9150688575524852891828))) (node (node (node (lf 4630618117) (lf 16980517057) (lf 4630618117) (lf 4630618117)) (node (lf 15637815433) (lf 116561319460942) (lf 15637815433) (lf 15637815433)) (node (lf 117111747289221) (lf 7379517379178834346028) (lf 117111747289221) (lf 117111747289221)) (node (lf 6778560549) (lf 6124994653782087483412) (lf 6778560549) (lf 6778560549))) (node (node (lf 24740152582155) (lf 3391797) (lf 24740152582155) (lf 24740152582155)) (node (lf 131403384971407) (lf 8264961079325340647440) (lf 131403384971407) (lf 131403384971407)) (node (lf 130306155323595) (lf 9298023804341949300790) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129722712109) (lf 7674737338654227218470) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 1204243) (lf 3457387) (lf 1204243) (lf 1204243)) (node (lf 30239992635415) (lf 131953073193006) (lf 30239992635415) (lf 30239992635415)) (node (lf 5704933395) (lf 9127813128) (lf 5704933395) (lf 5704933395)) (node (lf 132507191877809) (lf 9002902928456405270596) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 86441664369572064459407374) (lf 13087703092) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 855787295240175770) (lf 136354475212896) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1663131) (lf 792711609138135052) (lf 1663131) (lf 1663131)) (lf 136905775538359))) (node (node (node (lf 1006706695) (lf 3449251) (lf 1006706695) (lf 1006706695)) (node (lf 11745452171) (lf 105562780467216) (lf 11745452171) (lf 11745452171)) (node (lf 963880284776317062) (lf 864786791201767470) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7047274535) (lf 7305658333195195957270) (lf 7047274535) (lf 7047274535))) (node (node (lf 112711552835717) (lf 3440961) (lf 112711552835717) (lf 112711552835717)) (node (lf 16174686383) (lf 9150503874056812068880) (lf 16174686383) (lf 16174686383)) (node (lf 8707854109071898132620) (lf 8855355995265201438784) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104396091621) (lf 1098979475960266808) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 117110136283283) (lf 3252619) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653869361651925142) (lf 112162400469046) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134705007206597) (lf 15838961772) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577880275) (lf 9002947965552190685254) (lf 16577880275) (lf 16577880275))) (node (node (lf 1400995) (lf 14228414548) (lf 1400995) (lf 1400995)) (node (lf 4362592303) (lf 7084360459103108497438) (lf 4362592303) (lf 4362592303)) (node (lf 6510338135) (lf 7305577264003856629774) (lf 6510338135) (lf 6510338135)) (lf 66528440393833))) (node (node (node (lf 11208417415) (lf 3522833) (lf 11208417415) (lf 11208417415)) (node (lf 130304007577771) (lf 8855148803294062952464) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912455614661) (lf 7527091336166825705524) (lf 114912455614661) (lf 114912455614661)) (node (lf 1908841) (lf 8707745990788493377558) (lf 1908841) (lf 1908841))) (node (node (lf 96216999387271) (lf 3490125) (lf 96216999387271) (lf 96216999387271)) (node (lf 16308936883) (lf 105563719991326) (lf 16308936883) (lf 16308936883)) (node (lf 44535523155985) (lf 1117002666804363336) (lf 44535523155985) (lf 44535523155985)) (node (lf 1957999) (lf 1071971072335528016) (lf 1957999) (lf 1957999))) (node (node (lf 14429642899) (lf 3539325) (lf 14429642899) (lf 14429642899)) (node (lf 12953526455) (lf 138551351017536) (lf 12953526455) (lf 12953526455)) (node (lf 103367511432038389123694614) (lf 8707610875103090622472) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 136905641320629) (lf 134155988795496) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1368103) (lf 16912769148) (lf 1368103) (lf 1368103)) (node (lf 1441187619047702584) (lf 8855301933377975222302) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 193520556818512) (lf 7231871352502177021966) (lf 193520556818512) (lf 193520556818512)) (lf 1007723))))) (node (node (node (node (node (lf 90119) (lf 14020088513050138345532) (lf 90119) (lf 90119)) (node (lf 10847144907794593103878) (lf 819744752982736926) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12953575609) (lf 9298077834343338311710) (lf 12953575609) (lf 12953575609)) (node (lf 843877) (lf 882802293517877262) (lf 843877) (lf 843877))) (node (node (lf 40133315338247) (lf 3293463) (lf 40133315338247) (lf 40133315338247)) (node (lf 130304812916909) (lf 7084324422609508073488) (lf 130304812916909) (lf 130304812916909)) (node (lf 128107132035269) (lf 7822284277342989189172) (lf 128107132035269) (lf 128107132035269)) (node (lf 13282196226605860028488) (lf 8781541974282720559126) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 711647915559436422) (lf 3539279) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1482805) (lf 117658348077086) (lf 1482805) (lf 1482805)) (node (lf 53331750412305) (lf 1117004865827618892) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129856700463) (lf 15973351534) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 14429642887) (lf 13087408144) (lf 14429642887) (lf 14429642887)) (node (lf 12953526453) (lf 123158724870216) (lf 12953526453) (lf 12953526453)) (node (lf 122609976533143) (lf 1044931879700856840) (lf 122609976533143) (lf 122609976533143)) (lf 139104933028021))) (node (node (node (lf 1335435) (lf 2072769) (lf 1335435) (lf 1335435)) (node (lf 12416589991) (lf 98966985883700) (lf 12416589991) (lf 12416589991)) (node (lf 46734412161093) (lf 7084333445201925619756) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990851) (lf 9076689875064563744782) (lf 1990851) (lf 1990851))) (node (node (lf 1646729) (lf 3260711) (lf 1646729) (lf 1646729)) (node (lf 11142328850567594852390) (lf 7527082309176361648144) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 59928820162629) (lf 8265105214304626065460) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449976939) (lf 828759099599945766) (lf 7449976939) (lf 7449976939))) (node (node (lf 114908697059465) (lf 3490145) (lf 114908697059465) (lf 114908697059465)) (node (lf 9002857885867424759972) (lf 136350985551916) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 132505178579089) (lf 9150666041026793046100) (lf 132505178579089) (lf 132505178579089)) (node (lf 13577312605488510992464) (lf 9076734934150581715000) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1515657) (lf 10940039198) (lf 1515657) (lf 1515657)) (node (lf 94905178124558540946620442) (lf 16912449614) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 680011) (lf 8560226073697495678984) (lf 680011) (lf 680011)) (lf 66528440279127))) (node (node (node (lf 10000343173) (lf 3162371) (lf 10000343173) (lf 10000343173)) (node (lf 1044936279761125512) (lf 1008923977362178134) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 8412634141899923931268) (lf 9150449846254446313516) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443613413) (lf 1107982275289464852) (lf 16443613413) (lf 16443613413))) (node (node (lf 42334217707533) (lf 3506487) (lf 42334217707533) (lf 42334217707533)) (node (lf 8781505959783715651750) (lf 864770298527350800) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130306155323589) (lf 1080963973643878454) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129722466349) (lf 9076734924254977064998) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 12013723795) (lf 3285391) (lf 12013723795) (lf 12013723795)) (node (lf 93696104703966975552176150) (lf 109963242962996) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14430134419) (lf 936833944174329870) (lf 14430134419) (lf 14430134419)) (node (lf 132507057660081) (lf 9076734940747651481668) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1302673) (lf 12886237248) (lf 1302673) (lf 1302673)) (node (lf 4094074925) (lf 6715389548831227346974) (lf 4094074925) (lf 4094074925)) (node (lf 8389402717) (lf 11812306956) (lf 8389402717) (lf 8389402717)) (lf 136905775440055))) (node (node (node (lf 2617368583) (lf 3178761) (lf 2617368583) (lf 2617368583)) (node (lf 24741897609229) (lf 117657408552976) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535120453701) (lf 7822338317239982850094) (lf 44535120453701) (lf 44535120453701)) (node (lf 6912794663) (lf 891809493309505558) (lf 6912794663) (lf 6912794663))) (node (node (lf 918828891648401540) (lf 3178821) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 132503030833297) (lf 1134986279256702992) (lf 132503030833297) (lf 132503030833297)) (node (lf 61028331806735) (lf 1080969471202017344) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507057627309) (lf 1098986073030033476) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 954862087049461892) (lf 3449251) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 35737953558581) (lf 131953610063926) (lf 35737953558581) (lf 35737953558581)) (node (lf 1098999269653364884) (lf 792711608869699592) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 66528306159701) (lf 134153707094086) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 88255274414894044026257412) (lf 14362894422) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575607) (lf 9297969747952281223198) (lf 12953575607) (lf 12953575607)) (node (lf 6375989279) (lf 7231799294908138962958) (lf 6375989279) (lf 6375989279)) (lf 1693419988264583224)))) (node (node (node (node (lf 548883) (lf 16980484317) (lf 548883) (lf 548883)) (node (lf 15503581351) (lf 107213927071788) (lf 15503581351) (lf 15503581351)) (node (lf 1581241) (lf 1080950779504345118) (lf 1581241) (lf 1581241)) (node (lf 1892581) (lf 1071953477867782158) (lf 1892581) (lf 1892581))) (node (node (lf 1188989885118226438) (lf 3473695) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 130303739076749) (lf 9150359758868735950864) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044949476249747592) (lf 900818886755680308) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16712016103) (lf 127553416003606) (lf 16712016103) (lf 16712016103))) (node (node (lf 783713206178758790) (lf 3408215) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 64325255864357) (lf 138549069316126) (lf 64325255864357) (lf 64325255864357)) (node (lf 44535388905489) (lf 9298276018015710412876) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507192090799) (lf 1071984266475061352) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 118209782145171) (lf 878297594512916496) (lf 118209782145171) (lf 118209782145171)) (node (lf 1581241) (lf 13690847308) (lf 1581241) (lf 1581241)) (node (lf 1108007568553951382) (lf 7305739390291907379208) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 139104664461525))) (node (node (node (lf 7158066364012550996100) (lf 1974497) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637733513) (lf 1008913531129298998) (lf 15637733513) (lf 15637733513)) (node (lf 97926681115943859833552900) (lf 6715425585324827770924) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315726437) (lf 9002947934765865107470) (lf 7315726437) (lf 7315726437))) (node (node (lf 11476770955) (lf 3391789) (lf 11476770955) (lf 11476770955)) (node (lf 97318524510351) (lf 9150395787665754980368) (lf 97318524510351) (lf 97318524510351)) (node (lf 59928551661581) (lf 9298239976024551850036) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726091) (lf 11812519974) (lf 15906726091) (lf 15906726091))) (node (node (lf 114908697043081) (lf 3195235) (lf 114908697043081) (lf 114908697043081)) (node (lf 9002857885867424645268) (lf 105564793733166) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1008921229187940496) (lf 9298276029010826690656) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1657386792527921232) (lf 135252279214136) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1269907) (lf 11543273516) (lf 1269907) (lf 1269907)) (node (lf 1548443) (lf 136353669906516) (lf 1548443) (lf 1548443)) (node (lf 1810635) (lf 127552476479496) (lf 1810635) (lf 1810635)) (lf 65427854778423))) (node (node (node (lf 11074117765) (lf 3227907) (lf 11074117765) (lf 11074117765)) (node (lf 3154485291) (lf 1135030262339436640) (lf 3154485291) (lf 3154485291)) (node (lf 47834058006599) (lf 9298167914032467279916) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443547813) (lf 129752305074196) (lf 16443547813) (lf 16443547813))) (node (node (lf 9887797121270128132100) (lf 3277113) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 8781505959233624260750) (lf 9150449830861283524624) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306155323533) (lf 9150666024534118629430) (lf 130306155323533) (lf 130306155323533)) (node (lf 110016824868412175078228012) (lf 882806693846089784) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1220629) (lf 3482023) (lf 1220629) (lf 1220629)) (node (lf 135801968418983) (lf 117659824472116) (lf 135801968418983) (lf 135801968418983)) (node (lf 64327135158341) (lf 101166882185272) (lf 64327135158341) (lf 64327135158341)) (node (lf 16174948529) (lf 134153572876356) (lf 16174948529) (lf 16174948529))) (node (node (lf 1843345) (lf 13423370312) (lf 1843345) (lf 1843345)) (node (lf 12953559213) (lf 9297933719155262193694) (lf 12953559213) (lf 12953559213)) (node (lf 15101305037) (lf 107761535320076) (lf 15101305037) (lf 15101305037)) (lf 135805995245751))) (node (node (node (lf 9597689991) (lf 3178765) (lf 9597689991) (lf 9597689991)) (node (lf 11068316684945203691532) (lf 138548129792016) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 44535120453641) (lf 1116988373153202222) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257831) (lf 1107982275423682582) (lf 15638257831) (lf 15638257831))) (node (node (lf 43432789811215) (lf 3293509) (lf 43432789811215) (lf 43432789811215)) (node (lf 8855301943827497320592) (lf 9150593946049359642640) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 100949364581849158054887438) (lf 9298122889031309770816) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 139104127393965) (lf 1044943977013116998) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 47832447049751) (lf 3219847) (lf 47832447049751) (lf 47832447049751)) (node (lf 1405189058262908980) (lf 112163071557696) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 1761367) (lf 81372987424776) (lf 1761367) (lf 1761367)) (node (lf 64329148440629) (lf 130855843250256) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 12148056197) (lf 15033983072) (lf 12148056197) (lf 12148056197)) (node (lf 12819292319) (lf 9150404802561591132190) (lf 12819292319) (lf 12819292319)) (node (lf 14967038111) (lf 8559964868217642598414) (lf 14967038111) (lf 14967038111)) (lf 136905775554793)))) (node (node (node (node (lf 1204357) (lf 2023647) (lf 1204357) (lf 1204357)) (node (lf 100617059360903) (lf 864786790262095907) (lf 100617059360903) (lf 100617059360903)) (node (lf 581699) (lf 9150539910550412492830) (lf 581699) (lf 581699)) (node (lf 1876131) (lf 7674674275065304383502) (lf 1876131) (lf 1876131))) (node (node (lf 1122439) (lf 3195173) (lf 1122439) (lf 1122439)) (node (lf 8707709976289488486540) (lf 7084333429808762830864) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7181295691) (lf 8265060178308352278580) (lf 7181295691) (lf 7181295691)) (node (lf 136904835899593) (lf 792724804888477732) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 44531361898505) (lf 3359067) (lf 44531361898505) (lf 44531361898505)) (node (lf 93091568025198314593337380) (lf 105564659515436) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 62128917192777) (lf 1008923970718318670) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040943791) (lf 107764488110136) (lf 16040943791) (lf 16040943791))) (node (node (lf 118209782145159) (lf 918823943845543952) (lf 118209782145159) (lf 118209782145159)) (node (lf 499755) (lf 131955086458956) (lf 499755) (lf 499755)) (node (lf 778333) (lf 7674728314962298044424) (lf 778333) (lf 778333)) (lf 9298276040563618513108))) (node (node (node (lf 2483101701) (lf 16980582625) (lf 2483101701) (lf 2483101701)) (node (lf 15637880997) (lf 1008918479804039244) (lf 15637880997) (lf 15637880997)) (node (lf 125908377215173) (lf 8855247897879028072492) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315693605) (lf 130851414065166) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624500363) (lf 3506479) (lf 13624500363) (lf 13624500363)) (node (lf 131403519221903) (lf 7527091316375616405520) (lf 131403519221903) (lf 131403519221903)) (node (lf 100344827939109294114947084) (lf 8265006136212335362102) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15772246187) (lf 7674728331454972461094) (lf 15772246187) (lf 15772246187))) (node (node (lf 114910844559497) (lf 3260777) (lf 114910844559497) (lf 114910844559497)) (node (lf 31339772698647) (lf 116559910174766) (lf 31339772698647) (lf 31339772698647)) (node (lf 8855446076609772716176) (lf 936833943771676680) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16175194345) (lf 9076897063737167347768) (lf 16175194345) (lf 16175194345))) (node (node (lf 10551960965571011592206) (lf 13087653934) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1466539) (lf 136353804124246) (lf 1466539) (lf 1466539)) (node (lf 1826971) (lf 135249057988616) (lf 1826971) (lf 1826971)) (lf 13798700558169410289718))) (node (node (node (lf 13221798021) (lf 3326211) (lf 13221798021) (lf 13221798021)) (node (lf 11745468587) (lf 95667175669776) (lf 11745468587) (lf 11745468587)) (node (lf 118210990497927) (lf 819750794927980590) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449944167) (lf 8707601875600417259542) (lf 7449944167) (lf 7449944167))) (node (node (lf 95117487743109) (lf 3350935) (lf 95117487743109) (lf 95117487743109)) (node (lf 132503030849709) (lf 9150485859658302554128) (lf 132503030849709) (lf 132503030849709)) (node (lf 8707854109071898132676) (lf 918839882334961728) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127639757) (lf 1044936280431722552) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10182981059645083369476) (lf 3391859) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 135801968320663) (lf 138550545711156) (lf 135801968320663) (lf 135801968320663)) (node (lf 102762974726246480931749908) (lf 13288824902) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577896691) (lf 114362497499206) (lf 16577896691) (lf 16577896691))) (node (node (lf 319523) (lf 1335374) (lf 319523) (lf 319523)) (node (lf 1135012671898681516) (lf 9150368773764572102686) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 16980353229) (lf 129751768203276) (lf 16980353229) (lf 16980353229)) (lf 135805189939383))) (node (node (node (lf 10134610055) (lf 3408145) (lf 10134610055) (lf 10134610055)) (node (lf 11068532865973856010252) (lf 7084261372214724771856) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 57729259970569) (lf 9150539919346505515054) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781959) (lf 9076626829067826954262) (lf 16577781959) (lf 16577781959))) (node (node (lf 43433863667727) (lf 3457353) (lf 43433863667727) (lf 43433863667727)) (node (lf 7717969971) (lf 95668115193886) (lf 7717969971) (lf 7717969971)) (node (lf 44535523156041) (lf 9298276011418640646208) (lf 44535523156041) (lf 44535523156041)) (node (lf 9298240007368015970476) (lf 13960085584) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10256777044238822162438) (lf 3441021) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12416639157) (lf 123158187999296) (lf 12416639157) (lf 12416639157)) (node (lf 12618104422856248672326) (lf 7305649318299359805448) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 68727329300533) (lf 9003083079038570184784) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 125906229502117) (lf 16644333688) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564831) (lf 864777995108745246) (lf 1564831) (lf 1564831)) (node (lf 1585320401457348688) (lf 7305649321597894688782) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 16712016057)))) (node (node (node (node (lf 1204359) (lf 135255903944894) (lf 1204359) (lf 1204359)) (node (lf 11879637157) (lf 1008913530592428078) (lf 11879637157) (lf 11879637157)) (node (lf 1630403) (lf 9150666011339979096094) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 7674737325460087685134) (lf 1892515) (lf 1892515))) (node (node (lf 1122437) (lf 3326245) (lf 1122437) (lf 1122437)) (node (lf 25841409253391) (lf 9297942718657935556624) (lf 25841409253391) (lf 25841409253391)) (node (lf 1053954476615417994) (lf 1008905279020580916) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16712081641) (lf 1107982276363206692) (lf 16712081641) (lf 16712081641))) (node (node (lf 1225023080250834952) (lf 3375457) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 134702322573461) (lf 116559775957036) (lf 134702322573461) (lf 134702322573461)) (node (lf 123709085556937) (lf 1135039055815114830) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856946281) (lf 8560226100085774745656) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1237129) (lf 1080953530431176720) (lf 1237129) (lf 1237129)) (node (lf 516139) (lf 14362001486) (lf 516139) (lf 516139)) (node (lf 761883) (lf 7674737322161552801800) (lf 761883) (lf 761883)) (lf 9298262528114529304756))) (node (node (node (lf 2483200005) (lf 16712081633) (lf 2483200005) (lf 2483200005)) (node (lf 15637880969) (lf 117660831105102) (lf 15637880969) (lf 15637880969)) (node (lf 125907840311429) (lf 819749695416352812) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906709733) (lf 792716007721582612) (lf 15906709733) (lf 15906709733))) (node (node (lf 42332338626571) (lf 3424565) (lf 42332338626571) (lf 42332338626571)) (node (lf 105015105872015) (lf 9150404794865009737744) (lf 105015105872015) (lf 105015105872015)) (node (lf 130305886871749) (lf 9150485880549023481910) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129722662989) (lf 108862791794726) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 1543675923) (lf 3195245) (lf 1543675923) (lf 1543675923)) (node (lf 65424633159703) (lf 136351119769646) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430150867) (lf 698136016963354636) (lf 14430150867) (lf 14430150867)) (node (lf 16175177961) (lf 114362363281476) (lf 16175177961) (lf 16175177961))) (node (node (lf 10671546511) (lf 12215148598) (lf 10671546511) (lf 10671546511)) (node (lf 1548349) (lf 138553498501216) (lf 1548349) (lf 1548349)) (node (lf 999920077649821850) (lf 6789041407241773760524) (lf 999920077649821850) (lf 999920077649821850)) (lf 16712130791))) (node (node (node (lf 1543577607) (lf 3482023) (lf 1543577607) (lf 1543577607)) (node (lf 15772016811) (lf 109960827043856) (lf 15772016811) (lf 15772016811)) (node (lf 1035937878814244998) (lf 7822284274044454305838) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7986864231) (lf 7674593214670058078230) (lf 7986864231) (lf 7986864231))) (node (node (lf 774698310208405636) (lf 3473729) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 132503030849681) (lf 9298077826646756917264) (lf 132503030849681) (lf 132503030849681)) (node (lf 8707854107422429315212) (lf 9150503900445091135552) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057823949) (lf 1107986675215024184) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 12147925125) (lf 3277175) (lf 12147925125) (lf 12147925125)) (node (lf 9076626847213796245654) (lf 12214452278) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 121510330671253) (lf 792710509358055432) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880243) (lf 9076734941847163109446) (lf 16577880243) (lf 16577880243))) (node (node (lf 1466531) (lf 14227767363) (lf 1466531) (lf 1466531)) (node (lf 4362592287) (lf 810734799580200990) (lf 4362592287) (lf 4362592287)) (node (lf 6510338127) (lf 81373390077966) (lf 6510338127) (lf 6510338127)) (lf 66528440393785))) (node (node (node (lf 13355901063) (lf 3178773) (lf 13355901063) (lf 13355901063)) (node (lf 95119232770189) (lf 9150296708473952649232) (lf 95119232770189) (lf 95119232770189)) (node (lf 128106595147973) (lf 7822239241346715402292) (lf 128106595147973) (lf 128106595147973)) (node (lf 66528037642343) (lf 7674737329858134196246) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 96217938927759) (lf 3359055) (lf 96217938927759) (lf 96217938927759)) (node (lf 12282388627) (lf 109961766567966) (lf 12282388627) (lf 12282388627)) (node (lf 53331750412361) (lf 1135017065582280776) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856929871) (lf 1098992670099800144) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10671546503) (lf 3383707) (lf 10671546503) (lf 10671546503)) (node (lf 12953526455) (lf 112163608428616) (lf 12953526455) (lf 12953526455)) (node (lf 135804116164807) (lf 9002758780282980319240) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664576213) (lf 135255500439656) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 30239724199943) (lf 16912449603) (lf 30239724199943) (lf 30239724199943)) (node (lf 1441187619047702584) (lf 9150449838557864919070) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 193520556802128) (lf 7305658328797149446158) (lf 193520556802128) (lf 193520556802128)) (lf 2072701))))) (node (node (node (node (node (lf 155655) (lf 16980549869) (lf 155655) (lf 155655)) (node (lf 10847144912192639614982) (lf 107212987547678) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12953575601) (lf 954849988058923038) (lf 12953575601) (lf 12953575601)) (node (lf 843843) (lf 891809492772634638) (lf 843843) (lf 843843))) (node (node (lf 1188959098322862084) (lf 3359007) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 130304007577741) (lf 7527046280379342618640) (lf 130304007577741) (lf 130304007577741)) (node (lf 1044949476249747652) (lf 8265006135112823734324) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 132506789404873) (lf 9076689879462610255894) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 783705509597364358) (lf 3391829) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 31339638579237) (lf 123155906297886) (lf 31339638579237) (lf 31339638579237)) (node (lf 62127843434513) (lf 8855446073854818779212) (lf 62127843434513) (lf 62127843434513)) (node (lf 13503521126143666995246) (lf 16376004724) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 14429905047) (lf 734173610343907344) (lf 14429905047) (lf 14429905047)) (node (lf 1515701) (lf 131954818023496) (lf 1515701) (lf 1515701)) (node (lf 135804116066455) (lf 1071953477465128968) (lf 135804116066455) (lf 135804116066455)) (lf 136905641205973))) (node (node (node (lf 1597579) (lf 2040049) (lf 1597579) (lf 1597579)) (node (lf 11879637129) (lf 1135006073083625524) (lf 11879637129) (lf 11879637129)) (node (lf 46734412128261) (lf 8264925065921484406828) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990819) (lf 114358739402766) (lf 1990819) (lf 1990819))) (node (node (lf 1138699) (lf 3309863) (lf 1138699) (lf 1138699)) (node (lf 11142328842320922066958) (lf 810727102998806544) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 44535388872717) (lf 8855446060660679245876) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742795) (lf 882802295128490022) (lf 7315742795) (lf 7315742795))) (node (node (lf 11879456911) (lf 3514795) (lf 11879456911) (lf 11879456911)) (node (lf 9002857885867424759956) (lf 138550008840236) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 132506252353737) (lf 9298239993616737894484) (lf 132506252353737) (lf 132506252353737)) (node (lf 1657386792662171752) (lf 127555697705016) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 101165137297544) (lf 10603749406) (lf 101165137297544) (lf 101165137297544)) (node (lf 1564861) (lf 117661971955796) (lf 1564861) (lf 1564861)) (node (lf 104576584825608356753915930) (lf 8707800026287440527368) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 66528440279095))) (node (node (node (lf 11074084997) (lf 3187075) (lf 11074084997) (lf 11074084997)) (node (lf 1044936280432230536) (lf 1080981571400237142) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 8412670170696942895236) (lf 8265060173910305767468) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676933) (lf 101165002326036) (lf 15906676933) (lf 15906676933))) (node (node (lf 42334217674757) (lf 3522871) (lf 42334217674757) (lf 42334217674757)) (node (lf 8781442908838841073806) (lf 7822284257551779889168) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912724033677) (lf 1116992771199713334) (lf 114912724033677) (lf 114912724033677)) (node (lf 68726792233005) (lf 127554489745446) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14161207443) (lf 3375473) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730988573316399126) (lf 112162266251316) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16309182611) (lf 96766955577364) (lf 16309182611) (lf 16309182611)) (node (lf 16175145169) (lf 127556503011396) (lf 16175145169) (lf 16175145169))) (node (node (lf 1581215) (lf 12885450816) (lf 1581215) (lf 1581215)) (node (lf 8389107765) (lf 7527046288075924013086) (lf 8389107765) (lf 8389107765)) (node (lf 8389369941) (lf 1071953477733564428) (lf 8389369941) (lf 8389369941)) (lf 136905775308983))) (node (node (node (lf 2617434119) (lf 3211529) (lf 2617434119) (lf 2617434119)) (node (lf 59926403964965) (lf 123154966773776) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729259987013) (lf 954858784151945262) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040927463) (lf 936845489583292438) (lf 16040927463) (lf 16040927463))) (node (node (lf 1171471) (lf 3195205) (lf 1171471) (lf 1171471)) (node (lf 12953460881) (lf 8855391997673941401616) (lf 12953460881) (lf 12953460881)) (node (lf 61028197523471) (lf 9150539929242110165056) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104127590605) (lf 1107993272284790852) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1237015) (lf 3506553) (lf 1237015) (lf 1237015)) (node (lf 66524279136309) (lf 136351656640566) (lf 66524279136309) (lf 66524279136309)) (node (lf 1098995421161226388) (lf 6789041405042750504968) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 66528306159669) (lf 135253218738246) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 12148121765) (lf 15033172003) (lf 12148121765) (lf 12148121765)) (node (lf 12953575599) (lf 819741998834958366) (lf 12953575599) (lf 12953575599)) (node (lf 15101321431) (lf 7305586271203111387150) (lf 15101321431) (lf 15101321431)) (lf 1693419988264484920)))) (node (node (node (node (lf 77978150488493595035746308) (lf 16980484285) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12282290311) (lf 1008900885470511148) (lf 12282290311) (lf 12282290311)) (node (lf 1581233) (lf 1116979577060179998) (lf 1581233) (lf 1581233)) (node (lf 1925349) (lf 1098975075632054286) (lf 1925349) (lf 1925349))) (node (node (lf 1188989885118226436) (lf 3490079) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 6936768500368374268044) (lf 9297933711458680799248) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1044949476249731208) (lf 7822320306140008218676) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15638257865) (lf 129752439291926) (lf 15638257865) (lf 15638257865))) (node (node (lf 1187857) (lf 3424599) (lf 1187857) (lf 1187857)) (node (lf 64325255864341) (lf 95669054717996) (lf 64325255864341) (lf 64325255864341)) (node (lf 62128917192781) (lf 1008922871206674510) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194343) (lf 1071986465498316908) (lf 16175194343) (lf 16175194343))) (node (node (lf 100615985488007) (lf 810737552788455440) (lf 100615985488007) (lf 100615985488007)) (node (lf 2039993) (lf 116561923440716) (lf 2039993) (lf 2039993)) (node (lf 1108003719927611542) (lf 7674674271766769500168) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 139104664461493))) (node (node (node (lf 1089541) (lf 1974465) (lf 1089541) (lf 1089541)) (node (lf 12416589989) (lf 1135007172595253302) (lf 12416589989) (lf 12416589989)) (node (lf 117111747322053) (lf 7084360466799689891884) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258181) (lf 9076734911060837531662) (lf 7047258181) (lf 7047258181))) (node (node (lf 13624254603) (lf 3457325) (lf 13624254603) (lf 13624254603)) (node (lf 97318524477583) (lf 9297969740255699828752) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344827939109294114947140) (lf 9298276004821570879540) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726059) (lf 1098975077242667046) (lf 15906726059) (lf 15906726059))) (node (node (lf 14026940557) (lf 3309923) (lf 14026940557) (lf 14026940557)) (node (lf 1499191) (lf 109962840309806) (lf 1499191) (lf 1499191)) (node (lf 1080978823225868432) (lf 9298276037806919712880) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 132507192107241) (lf 8707908139066776682552) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1269899) (lf 13087637548) (lf 1269899) (lf 1269899)) (node (lf 1564851) (lf 138552693194836) (lf 1564851) (lf 1564851)) (node (lf 1810587) (lf 129751499767816) (lf 1810587) (lf 1810587)) (lf 13798705064518622167126))) (node (node (node (lf 13221601413) (lf 3252619) (lf 13221601413) (lf 13221601413)) (node (lf 7181017131) (lf 1135030264486920288) (lf 7181017131) (lf 7181017131)) (node (lf 56630151028807) (lf 9150395804158429397038) (lf 56630151028807) (lf 56630151028807)) (node (lf 15369543845) (lf 134150351650836) (lf 15369543845) (lf 15369543845))) (node (node (lf 95117487743115) (lf 3359035) (lf 95117487743115) (lf 95117487743115)) (node (lf 11879702701) (lf 7527172381168909221904) (lf 11879702701) (lf 11879702701)) (node (lf 130306960629957) (lf 9298276005921082507318) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104396091627) (lf 891813893100847160) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 46732801122323) (lf 3506545) (lf 46732801122323) (lf 46732801122323)) (node (lf 135801968418967) (lf 123157382692916) (lf 135801968418967) (lf 135801968418967)) (node (lf 64327135043605) (lf 101166881923128) (lf 64327135043605) (lf 64327135043605)) (node (lf 8892402629997261095088) (lf 135253084520516) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1843393) (lf 13691543628) (lf 1843393) (lf 1843393)) (node (lf 12685058221) (lf 7084333437505344225310) (lf 12685058221) (lf 12685058221)) (node (lf 16980386013) (lf 114358605185036) (lf 16980386013) (lf 16980386013)) (lf 16577781975))) (node (node (node (lf 10134560903) (lf 3195149) (lf 10134560903) (lf 10134560903)) (node (lf 11068532865973856059428) (lf 6420178585559972954128) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 57729259986953) (lf 1135002771931119662) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577847527) (lf 7305739397988488773654) (lf 16577847527) (lf 16577847527))) (node (node (lf 43433863553039) (lf 3342661) (lf 43433863553039) (lf 43433863553039)) (node (lf 1466419) (lf 9298239956233342550032) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929465358) (lf 8855446067257749012544) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9298240007368016167116) (lf 1062958375522631750) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 47832446984199) (lf 3375485) (lf 47832446984199) (lf 47832446984199)) (node (lf 1405189058732695606) (lf 12885540928) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 47834326425623) (lf 792716006916276232) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727597867093) (lf 134154378182736) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 15369412773) (lf 16107462768) (lf 15369412773) (lf 15369412773)) (node (lf 1564855) (lf 9297978755151535980574) (lf 1564855) (lf 1564855)) (node (lf 1826975) (lf 8707538820807587446798) (lf 1826975) (lf 1826975)) (lf 16712130793)))) (node (node (node (node (lf 1335429) (lf 2023615) (lf 1335429) (lf 1335429)) (node (lf 127005875364007) (lf 864786796906020910) (lf 127005875364007) (lf 127005875364007)) (node (lf 614467) (lf 9298113863140357341214) (lf 614467) (lf 614467)) (node (lf 1925351) (lf 101164599672846) (lf 1925351) (lf 1925351))) (node (node (lf 13490004103) (lf 3227941) (lf 13490004103) (lf 13490004103)) (node (lf 8707709974640019669132) (lf 783705505234534416) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15772262603) (lf 8855355988668131672116) (lf 15772262603) (lf 15772262603)) (node (lf 16712016101) (lf 828759099465728036) (lf 16712016101) (lf 16712016101))) (node (node (lf 44531361882121) (lf 3391835) (lf 44531361882121) (lf 44531361882121)) (node (lf 93091568025198314593337364) (lf 109962706092076) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53331750363153) (lf 1080981565829988430) (lf 53331750363153) (lf 53331750363153)) (node (lf 16040911023) (lf 7674737348549831868472) (lf 16040911023) (lf 16040911023))) (node (node (lf 7896026205551422750854) (lf 918841536031588368) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 499739) (lf 136353133035596) (lf 499739) (lf 499739)) (node (lf 761939) (lf 107761266884616) (lf 761939) (lf 761939)) (lf 9298276040563618513076))) (node (node (node (lf 4630585349) (lf 16980582593) (lf 4630585349) (lf 4630585349)) (node (lf 15637717129) (lf 1080976071694614604) (lf 15637717129) (lf 15637717129)) (node (lf 117111478853765) (lf 9297969755648862617644) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564549) (lf 134149948997646) (lf 7852564549) (lf 7852564549))) (node (node (lf 7453250302387237781643) (lf 3522863) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 96218744414351) (lf 819734302253563920) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827939109294114897932) (lf 8855301946572114755638) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1071986469458493610) (lf 107763280150566) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 14027202705) (lf 3342697) (lf 14027202705) (lf 14027202705)) (node (lf 65424767508519) (lf 117659421818926) (lf 65424767508519) (lf 65424767508519)) (node (lf 1728595) (lf 9127026696) (lf 1728595) (lf 1728595)) (node (lf 16175194321) (lf 7674737355146901635140) (lf 16175194321) (lf 16175194321))) (node (node (lf 10551960982613777399830) (lf 12080930868) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1466523) (lf 138552827412566) (lf 1466523) (lf 1466523)) (node (lf 1728715) (lf 8707908112678497615880) (lf 1728715) (lf 1728715)) (lf 16712130803))) (node (node (node (lf 7231862348606289805445) (lf 3350935) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11611234443) (lf 98965710602256) (lf 11611234443) (lf 11611234443)) (node (lf 127008023044231) (lf 8264961095818015064110) (lf 127008023044231) (lf 127008023044231)) (node (lf 7986815079) (lf 792724803948953622) (lf 7986815079) (lf 7986815079))) (node (node (lf 112709673787525) (lf 3375425) (lf 112709673787525) (lf 112709673787525)) (node (lf 12953460911) (lf 918813494055895056) (lf 12953460911) (lf 12953460911)) (node (lf 8117504253868195217548) (lf 7822338327135587500096) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127639725) (lf 1062950678941237304) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 12147925139) (lf 3162487) (lf 12147925139) (lf 12147925139)) (node (lf 7010591510958326464662) (lf 105565330604086) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704470319301) (lf 13959913552) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443662547) (lf 8560226107782356140102) (lf 16443662547) (lf 16443662547))) (node (node (lf 1351843) (lf 639043) (lf 1351843) (lf 1351843)) (node (lf 1564735) (lf 9297942726354516951070) (lf 1564735) (lf 1564735)) (node (lf 1135030266232471756) (lf 6124985643284297842702) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 9150697582724241866934))) (node (node (node (lf 11208351879) (lf 3457297) (lf 11208351879) (lf 11208351879)) (node (lf 97318390292645) (lf 711647911196475408) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729796874249) (lf 8855446057362144362542) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781927) (lf 7305793441184017317910) (lf 16577781927) (lf 16577781927))) (node (node (lf 81605370723237347941498886) (lf 3391821) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12282405043) (lf 98966650126366) (lf 12282405043) (lf 12282405043)) (node (lf 53331750412365) (lf 8855355999663247949896) (lf 53331750412365) (lf 53331750412365)) (node (lf 9298226494919463764140) (lf 1044949474571255888) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10671546515) (lf 3473789) (lf 10671546515) (lf 10671546515)) (node (lf 12416639157) (lf 131954281152576) (lf 12416639157) (lf 12416639157)) (node (lf 12617996332616565440534) (lf 792724803009429512) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 68727329169461) (lf 129757942218856) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 125905692565637) (lf 16643981379) (lf 125905692565637) (lf 125905692565637)) (node (lf 1581121) (lf 7896071241543333707806) (lf 1581121) (lf 1581121)) (node (lf 193520556818524) (lf 90169483231246) (lf 193520556818524) (lf 193520556818524)) (lf 1121531563521933496)))) (node (node (node (node (lf 1335431) (lf 2072825) (lf 1335431) (lf 1335431)) (node (lf 12416508069) (lf 1080959579020197934) (lf 12416508069) (lf 12416508069)) (node (lf 1663171) (lf 9298239963929923944478) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 108861181181966) (lf 1990891) (lf 1990891))) (node (node (lf 13490004101) (lf 3162407) (lf 13490004101) (lf 13490004101)) (node (lf 61026049810471) (lf 6715425569931664982032) (lf 61026049810471) (lf 61026049810471)) (node (lf 1679437) (lf 1080962874132250676) (lf 1679437) (lf 1679437)) (node (lf 16175145161) (lf 108862657576996) (lf 16175145161) (lf 16175145161))) (node (node (lf 79724190736521) (lf 3408225) (lf 79724190736521) (lf 79724190736521)) (node (lf 103915996881045) (lf 117659287601196) (lf 103915996881045) (lf 103915996881045)) (node (lf 132505178579145) (lf 1135043453861691470) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856946257) (lf 8707800052675719594040) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1515671) (lf 1080971122617221136) (lf 1515671) (lf 1515671)) (node (lf 516123) (lf 15033172046) (lf 516123) (lf 516123)) (node (lf 778315) (lf 108860778528776) (lf 778315) (lf 778315)) (lf 9298276040562678857908))) (node (node (node (lf 4630683653) (lf 16712081601) (lf 4630683653) (lf 4630683653)) (node (lf 828759099600830600) (lf 123158389325902) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 125908377182341) (lf 864785691690139692) (lf 125908377182341) (lf 125908377182341)) (node (lf 16443580645) (lf 792724803814735892) (lf 16443580645) (lf 16443580645))) (node (node (lf 42334217674763) (lf 3359031) (lf 42334217674763) (lf 42334217674763)) (node (lf 131404458746023) (lf 9297978747454954586128) (lf 131404458746023) (lf 131404458746023)) (node (lf 112713566560397) (lf 8265060179407863906358) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129722662957) (lf 114360350015526) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 5570224147) (lf 3244397) (lf 5570224147) (lf 5570224147)) (node (lf 93694038668630720082395158) (lf 138550143057966) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16309199059) (lf 936833944040112140) (lf 16309199059) (lf 16309199059)) (node (lf 132507057856721) (lf 8560226106682844512324) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12819095695) (lf 12214362166) (lf 12819095695) (lf 12819095695)) (node (lf 4362575925) (lf 136355548954736) (lf 4362575925) (lf 4362575925)) (node (lf 1810525) (lf 9002650696090946486284) (lf 1810525) (lf 1810525)) (lf 16712130775))) (node (node (node (lf 2617319431) (lf 3514795) (lf 2617319431) (lf 2617319431)) (node (lf 15771984011) (lf 112159850332176) (lf 15771984011) (lf 15771984011)) (node (lf 8486466154191170060422) (lf 8855301942174068244526) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927719) (lf 91269531746326) (lf 7449927719) (lf 7449927719))) (node (node (lf 918813498284261508) (lf 3506497) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12953460909) (lf 954842291477528592) (lf 12953460909) (lf 12953460909)) (node (lf 8707854109071898083468) (lf 9298077853035035983936) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507057823917) (lf 891820490170613828) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14295408773) (lf 3309943) (lf 14295408773) (lf 14295408773)) (node (lf 9076653869361651826838) (lf 116560447045686) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134704470204565) (lf 6789032397843495747592) (lf 134704470204565) (lf 134704470204565)) (node (lf 16309182643) (lf 127556637229126) (lf 16309182643) (lf 16309182643))) (node (node (lf 1351717) (lf 14228676692) (lf 1351717) (lf 1351717)) (node (lf 4228309039) (lf 7822230222052832739358) (lf 4228309039) (lf 4228309039)) (node (lf 6510338079) (lf 6051207674188580175886) (lf 6510338079) (lf 6510338079)) (lf 66528440295481))) (node (node (node (lf 13356032135) (lf 3277077) (lf 13356032135) (lf 13356032135)) (node (lf 130303739125925) (lf 9297870661063897497616) (lf 130303739125925) (lf 130303739125925)) (node (lf 110514274869385) (lf 8264961099116549947444) (lf 110514274869385) (lf 110514274869385)) (node (lf 66528037642341) (lf 108861718052886) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 96217938911371) (lf 3408207) (lf 96217938911371) (lf 96217938911371)) (node (lf 16308953267) (lf 112160789856286) (lf 16308953267) (lf 16308953267)) (node (lf 62127843434569) (lf 9150539933640156676168) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856929839) (lf 1107999869354557520) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 12282224791) (lf 117660831105059) (lf 12282224791) (lf 12282224791)) (node (lf 1515703) (lf 13422411848) (lf 1515703) (lf 1515703)) (node (lf 118211661586583) (lf 828759097586679816) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664576181) (lf 134156257230956) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 56628540203047) (lf 16913031292) (lf 56628540203047) (lf 56628540203047)) (node (lf 175926223028284) (lf 9298023791147809767454) (lf 175926223028284) (lf 175926223028284)) (node (lf 15101321425) (lf 7674593210272011567118) (lf 15101321425) (lf 15101321425)) (lf 14020088513050675347548))))) (node (node (node (node (node (lf 286727) (lf 16980549853) (lf 286727) (lf 286727)) (node (lf 12282355879) (lf 1008913529518686238) (lf 12282355879) (lf 12282355879)) (node (lf 1581247) (lf 963857187447881758) (lf 1581247) (lf 1581247)) (node (lf 942147) (lf 936845489046421518) (lf 942147) (lf 942147))) (node (node (lf 9740205138888510980100) (lf 3408159) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 103915460010125) (lf 774698305979777040) (lf 103915460010125) (lf 103915460010125)) (node (lf 936859236700815496) (lf 9150449850652492824628) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16175145191) (lf 114359276273686) (lf 16175145191) (lf 16175145191))) (node (node (lf 783713206245908618) (lf 3424597) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 64324987412517) (lf 131951999451166) (lf 64324987412517) (lf 64324987412517)) (node (lf 53331750395977) (lf 9298167931624653324364) (lf 53331750395977) (lf 53331750395977)) (node (lf 13503516619794991923246) (lf 16510222454) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 100615985488019) (lf 878288798419763216) (lf 100615985488019) (lf 100615985488019)) (node (lf 16711622837) (lf 136352864600136) (lf 16711622837) (lf 16711622837)) (node (lf 1108007568553951430) (lf 1098975075229401096) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 136905641205941))) (node (node (node (lf 1335443) (lf 2040033) (lf 1335443) (lf 1335443)) (node (lf 15637815463) (lf 864791194952532022) (lf 15637815463) (lf 15637815463)) (node (lf 97926090784102505085681668) (lf 8855220876281263800364) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8929278100447367282850) (lf 8707800029585975410702) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1006739467) (lf 3326247) (lf 1006739467) (lf 1006739467)) (node (lf 11142328850567594852366) (lf 7822230214356251344912) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 59928820162573) (lf 9150593965840568942644) (lf 59928820162573) (lf 59928820162573)) (node (lf 109412288176133265261412394) (lf 891809494383247398) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 14026940559) (lf 3539297) (lf 14026940559) (lf 14026940559)) (node (lf 9002839869819446395028) (lf 98967723868206) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 132505178546321) (lf 9150666047623862812768) (lf 132505178546321) (lf 132505178546321)) (node (lf 1657386792662171728) (lf 129754720993336) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 253979) (lf 13087522846) (lf 253979) (lf 253979)) (node (lf 1548467) (lf 123159530176596) (lf 1548467) (lf 1548467)) (node (lf 1827037) (lf 9002947931467330224136) (lf 1827037) (lf 1827037)) (lf 66528440148023))) (node (node (node (lf 13221568645) (lf 3195139) (lf 13221568645) (lf 13221568645)) (node (lf 1044936280432214152) (lf 1135024766928781398) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 8412670172895966150788) (lf 8265096202707324796972) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676901) (lf 108861583835156) (lf 15906676901) (lf 15906676901))) (node (node (lf 9887652990688889487364) (lf 3178809) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8781505959783715651726) (lf 8265006115321614434320) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130306960662733) (lf 9150593966940080570422) (lf 130306960662733) (lf 130306960662733)) (node (lf 110016824881924623630630988) (lf 129753513033766) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 14161436819) (lf 3408241) (lf 14161436819) (lf 14161436819)) (node (lf 135802102669491) (lf 12080234548) (lf 135802102669491) (lf 135802102669491)) (node (lf 8929188018558074372242) (lf 96766956363796) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16175145137) (lf 129755526299716) (lf 16175145137) (lf 16175145137))) (node (node (lf 1843359) (lf 13087801408) (lf 1843359) (lf 1843359)) (node (lf 8389107757) (lf 774706002561171486) (lf 8389107757) (lf 8389107757)) (node (lf 8389369933) (lf 7674674273965792755724) (lf 8389369933) (lf 8389369933)) (lf 16577880279))) (node (node (node (lf 4764917767) (lf 3260681) (lf 4764917767) (lf 4764917767)) (node (lf 59926403964941) (lf 131951059927056) (lf 59926403964941) (lf 59926403964941)) (node (lf 40136939708425) (lf 1008901980485697582) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577798375) (lf 11812388886) (lf 16577798375) (lf 16577798375))) (node (node (lf 17043571204107) (lf 3227973) (lf 17043571204107) (lf 17043571204107)) (node (lf 16174817457) (lf 9150539902853831098384) (lf 16174817457) (lf 16174817457)) (node (lf 100949364644900102929465414) (lf 9298113881832055013440) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104127590573) (lf 936857585956028486) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 30238650327059) (lf 3539321) (lf 30238650327059) (lf 30238650327059)) (node (lf 66524816023607) (lf 138550679928886) (lf 66524816023607) (lf 66524816023607)) (node (lf 9003002017000365523092) (lf 8707502788712033533960) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727329415253) (lf 127557308317776) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 11611185285) (lf 15033720928) (lf 11611185285) (lf 11611185285)) (node (lf 1581247) (lf 8264961087021922041886) (lf 1581247) (lf 1581247)) (node (lf 1843423) (lf 7674521152677973508110) (lf 1843423) (lf 1843423)) (lf 1693419988130267192)))) (node (node (node (node (lf 1106053) (lf 1139544861982818492) (lf 1106053) (lf 1106053)) (node (lf 15503646887) (lf 1008913530458210348) (lf 15503646887) (lf 15503646887)) (node (lf 1597507) (lf 1134993975838097438) (lf 1597507) (lf 1597507)) (node (lf 1990885) (lf 1107982274886811662) (lf 1990885) (lf 1990885))) (node (node (lf 9731907719) (lf 3522847) (lf 9731907719) (lf 9731907719)) (node (lf 8707709976289488486564) (lf 6641611572038928285712) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1663051) (lf 8265042163909842763828) (lf 1663051) (lf 1663051)) (node (lf 132506789388489) (lf 134150485868566) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9346855575561) (lf 3490135) (lf 9346855575561) (lf 9346855575561)) (node (lf 64324987297813) (lf 98967589650476) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750395921) (lf 1080980466318344270) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507192058031) (lf 1108016362028974190) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 118208171532423) (lf 819744752043212816) (lf 118208171532423) (lf 118208171532423)) (node (lf 516157) (lf 117661435084876) (lf 516157) (lf 516157)) (node (lf 1108007568553853078) (lf 101164197019656) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 139104664330421))) (node (node (node (lf 872488965) (lf 1843393) (lf 872488965) (lf 872488965)) (node (lf 11879620745) (lf 963877535526600768) (lf 11879620745) (lf 11879620745)) (node (lf 125907840344261) (lf 7527082324569524437036) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258149) (lf 127552879132686) (lf 7047258149) (lf 7047258149))) (node (node (lf 11476787339) (lf 3506477) (lf 11476787339) (lf 11476787339)) (node (lf 131403519221927) (lf 7084369458605781860368) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344237589254090412032012) (lf 7379562420672666271798) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943819) (lf 1107982276497424422) (lf 16040943819) (lf 16040943819))) (node (node (lf 114910844559501) (lf 3342691) (lf 114910844559501) (lf 114910844559501)) (node (lf 31339772796967) (lf 112161863598126) (lf 31339772796967) (lf 31339772796967)) (node (lf 1080987069898653840) (lf 698134917183275016) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 16175194349) (lf 8781695115361749106744) (lf 16175194349) (lf 16175194349))) (node (node (lf 1302559) (lf 11678277678) (lf 1302559) (lf 1302559)) (node (lf 1564843) (lf 123159664394326) (lf 1564843) (lf 1564843)) (node (lf 1827027) (lf 130851011411976) (lf 1827027) (lf 1827027)) (lf 13798705064518622167094))) (node (node (node (lf 11074183301) (lf 3285391) (lf 11074183301) (lf 11074183301)) (node (lf 3154468875) (lf 86871082516496) (lf 3154468875) (lf 3154468875)) (node (lf 98531217821732469624815622) (lf 7084369475098456277038) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003074085041038983332) (lf 792723704437309462) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 112709673787531) (lf 3391803) (lf 112709673787531) (lf 112709673787531)) (node (lf 106114751783085) (lf 900799095546380304) (lf 106114751783085) (lf 106114751783085)) (node (lf 121509793800333) (lf 900825483825446976) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057873101) (lf 936849889374634040) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 46732801122309) (lf 3539313) (lf 46732801122309) (lf 46732801122309)) (node (lf 105015642742935) (lf 131953475846196) (lf 105015642742935) (lf 105015642742935)) (node (lf 12544308438262509879364) (lf 1441947) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7986913395) (lf 8707908145663846449220) (lf 7986913395) (lf 7986913395))) (node (node (lf 123158188507280) (lf 13690830915) (lf 123158188507280) (lf 123158188507280)) (node (lf 16980091061) (lf 8264925058224903012382) (lf 16980091061) (lf 16980091061)) (node (lf 14832804045) (lf 9002947933666353479692) (lf 14832804045) (lf 14832804045)) (lf 16577781943))) (node (node (node (lf 11208302727) (lf 3244301) (lf 11208302727) (lf 11208302727)) (node (lf 11068532857727317475340) (lf 6641539514444890226704) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 57729796874309) (lf 8265096203806836424750) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911047) (lf 7674674279463350894614) (lf 16040911047) (lf 16040911047))) (node (node (lf 43432789794827) (lf 3211591) (lf 43432789794827) (lf 43432789794827)) (node (lf 3691421747) (lf 9298275985030361579536) (lf 3691421747) (lf 3691421747)) (node (lf 100949364644900102929432590) (lf 9150593972437638709312) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9298240007368016167084) (lf 1071965574777389126) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10256632915856606773254) (lf 3391869) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1405189058732695604) (lf 116561118134336) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 65426781003799) (lf 82472499068936) (lf 65426781003799) (lf 65426781003799)) (node (lf 68727597867061) (lf 135253889826896) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 15369281669) (lf 16107044931) (lf 15369281669) (lf 15369281669)) (node (lf 12819226783) (lf 7379562407478526738462) (lf 12819226783) (lf 12819226783)) (node (lf 1843297) (lf 8781325797102559870990) (lf 1843297) (lf 1843297)) (lf 16712130745)))) (node (node (node (node (lf 1597573) (lf 1958111) (lf 1597573) (lf 1597573)) (node (lf 127005875298439) (lf 918829992434565166) (lf 127005875298439) (lf 127005875298439)) (node (lf 680003) (lf 9298122870339612098590) (lf 680003) (lf 680003)) (node (lf 1990887) (lf 7305793436785970806798) (lf 1990887) (lf 1990887))) (node (node (lf 9731907717) (lf 3260709) (lf 9731907717) (lf 9731907717)) (node (lf 8707709976289488437388) (lf 7895990169053459496976) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13758980235) (lf 9150503893848021368884) (lf 13758980235) (lf 13758980235)) (node (lf 15638241481) (lf 11812503588) (lf 15638241481) (lf 15638241481))) (node (node (lf 1225023080250851340) (lf 3490139) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 99517816152213) (lf 112161729380396) (lf 99517816152213) (lf 99517816152213)) (node (lf 62127843385361) (lf 1080987063388209230) (lf 62127843385361) (lf 62127843385361)) (node (lf 1080995317913796782) (lf 108863999754296) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1237141) (lf 107212048023568) (lf 1237141) (lf 1237141)) (node (lf 1007677) (lf 138552156323916) (lf 1007677) (lf 1007677)) (node (lf 761931) (lf 8707745983091911983112) (lf 761931) (lf 761931)) (lf 9298276040563618382004))) (node (node (node (lf 2483134469) (lf 16980517089) (lf 2483134469) (lf 2483134469)) (node (lf 15637881009) (lf 1080976073842098252) (lf 15637881009) (lf 15637881009)) (node (lf 125908377247941) (lf 7084369473998944649260) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852564517) (lf 135249460641806) (lf 7852564517) (lf 7852564517))) (node (node (lf 1155085) (lf 3375413) (lf 1155085) (lf 1155085)) (node (lf 131403384971431) (lf 7822239221555506102288) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912724082885) (lf 9150449851752004452406) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941613) (lf 8707745999584586399782) (lf 1941613) (lf 1941613))) (node (node (lf 7674638247921714299016) (lf 3391851) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 65424767508503) (lf 123156980039726) (lf 65424767508503) (lf 65424767508503)) (node (lf 5839167571) (lf 10402988040) (lf 5839167571) (lf 5839167571)) (node (lf 16175194289) (lf 108864805060676) (lf 16175194289) (lf 16175194289))) (node (node (lf 10551960982613777399822) (lf 12080144436) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1400987) (lf 131956428636256) (lf 1400987) (lf 1400987)) (node (lf 1728667) (lf 8781713103371979554824) (lf 1728667) (lf 1728667)) (lf 136905775538391))) (node (node (node (lf 1105927) (lf 3416479) (lf 1105927) (lf 1105927)) (node (lf 15772000427) (lf 100065222246416) (lf 15772000427) (lf 15772000427)) (node (lf 1035945575462789314) (lf 7527136368864564609070) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7047274567) (lf 7231871356900223533078) (lf 7047274567) (lf 7047274567))) (node (node (lf 112711552868493) (lf 3408193) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702673) (lf 8855355968876922372112) (lf 11879702673) (lf 11879702673)) (node (lf 8707800064226900869260) (lf 8265060184905422045248) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 130307900154029) (lf 1071957878195994680) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 14295408787) (lf 3211639) (lf 14295408787) (lf 14295408787)) (node (lf 9076653869361651925158) (lf 109963377180726) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 117112149942421) (lf 15570526312) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443662515) (lf 8707800060372300988486) (lf 16443662515) (lf 16443662515))) (node (node (lf 1368227) (lf 1597518) (lf 1368227) (lf 1368227)) (node (lf 4362592311) (lf 6715425577628246376478) (lf 4362592311) (lf 4362592311)) (node (lf 1826911) (lf 792714907807285262) (lf 1826911) (lf 1826911)) (lf 2039929))) (node (node (node (lf 13355835527) (lf 3490065) (lf 13355835527) (lf 13355835527)) (node (lf 97318390292621) (lf 7822131135164449013776) (lf 97318390292621) (lf 97318390292621)) (node (lf 12101532530700077023300) (lf 7379517383576880857140) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 15503777959) (lf 107762206408726) (lf 15503777959) (lf 15503777959))) (node (node (lf 96216999387275) (lf 3457357) (lf 96216999387275) (lf 96216999387275)) (node (lf 12148170899) (lf 100066161770526) (lf 12148170899) (lf 12148170899)) (node (lf 62127843434573) (lf 1080973869248528456) (lf 62127843434573) (lf 62127843434573)) (node (lf 9298240007367613317292) (lf 1062963873080770640) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 12282159251) (lf 3506557) (lf 12282159251) (lf 12282159251)) (node (lf 136901614297269) (lf 136352327729216) (lf 136901614297269) (lf 136901614297269)) (node (lf 12618104422856248672278) (lf 7674593206973476683784) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 136905641320661) (lf 130857453863016) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 8412526040113556504708) (lf 16644595832) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1441187619047702584) (lf 8265006123018195828766) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401457348688) (lf 792724803412082702) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 1024123)))) (node (node (node (node (lf 1597575) (lf 2072817) (lf 1597575) (lf 1597575)) (node (lf 11208532105) (lf 1116988376039227438) (lf 11208532105) (lf 11208532105)) (node (lf 1728707) (lf 9298275992726942973982) (lf 1728707) (lf 1728707)) (node (lf 1925315) (lf 8560181040999756775438) (lf 1925315) (lf 1925315))) (node (node (lf 1187977) (lf 3211559) (lf 1187977) (lf 1187977)) (node (lf 61026049777679) (lf 7084360451406527102992) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551710789) (lf 1116991671688085556) (lf 59928551710789) (lf 59928551710789)) (node (lf 16712016073) (lf 114360215797796) (lf 16712016073) (lf 16712016073))) (node (node (lf 9731956877) (lf 3440993) (lf 9731956877) (lf 9731956877)) (node (lf 134702322458773) (lf 123156845821996) (lf 134702322458773) (lf 134702322458773)) (node (lf 114912724066449) (lf 9150593983432754987092) (lf 114912724066449) (lf 114912724066449)) (node (lf 62129856913489) (lf 8781587028970692018232) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1220745) (lf 1116982327450206224) (lf 1220745) (lf 1220745)) (node (lf 1007679) (lf 16107044942) (lf 1007679) (lf 1007679)) (node (lf 1007711) (lf 9002902895471056437256) (lf 1007711) (lf 1007711)) (lf 2023543))) (node (node (node (lf 4630814725) (lf 16175079617) (lf 4630814725) (lf 4630814725)) (node (lf 1044936280432230564) (lf 131954482479182) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 8412670172896167502018) (lf 7896071249239915102252) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241477) (lf 936845489449074708) (lf 15638241477) (lf 15638241477))) (node (node (lf 24740152582149) (lf 3408183) (lf 24740152582149) (lf 24740152582149)) (node (lf 131403384938639) (lf 7379562399781945344016) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886871693) (lf 9150503894947532996662) (lf 130305886871693) (lf 130305886871693)) (node (lf 68727060930637) (lf 8707800042780114944038) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 12013707411) (lf 3162479) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855654) (lf 100067638165556) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14295916691) (lf 747682759824424974) (lf 14295916691) (lf 14295916691)) (node (lf 16175177937) (lf 8707800059272789360708) (lf 16175177937) (lf 16175177937))) (node (node (lf 14966579343) (lf 13087719478) (lf 14966579343) (lf 14966579343)) (node (lf 4362575917) (lf 138554572243056) (lf 4362575917) (lf 4362575917)) (node (lf 6510321749) (lf 828759097855115276) (lf 6510321749) (lf 6510321749)) (lf 16712130743))) (node (node (node (lf 4764803079) (lf 3547567) (lf 4764803079) (lf 4764803079)) (node (lf 8633859947400709554314) (lf 9664315408) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1035945575395639430) (lf 9150449847353957941294) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986798663) (lf 828759098526203926) (lf 7986798663) (lf 7986798663))) (node (node (lf 918828891648401546) (lf 3522881) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11879686289) (lf 1080943082922950672) (lf 11879686289) (lf 11879686289)) (node (lf 61028331806791) (lf 963875879145553984) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104396091597) (lf 936856486444400708) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 14295670933) (lf 3342711) (lf 14295670933) (lf 14295670933)) (node (lf 9076653868811560468630) (lf 117659958689846) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098999269653364932) (lf 8707493781512778776584) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1108019665060905138) (lf 129755660517446) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 10773348923200854310916) (lf 14362632278) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4228309023) (lf 8264952079822667284510) (lf 4228309023) (lf 4228309023)) (node (lf 6376054863) (lf 792716007318929422) (lf 6376054863) (lf 6376054863)) (lf 66528306077753))) (node (node (node (lf 7305658333200028598407) (lf 3211543) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 103915728511141) (lf 6420241635954756255760) (lf 103915728511141) (lf 103915728511141)) (node (lf 128107132035271) (lf 7379562419573154644020) (lf 128107132035271) (lf 128107132035271)) (node (lf 66528037642313) (lf 8560181045397803286550) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 96217938911367) (lf 3457359) (lf 96217938911367) (lf 96217938911367)) (node (lf 16308920467) (lf 10603839518) (lf 16308920467) (lf 16308920467)) (node (lf 44535523123217) (lf 1008918473160114252) (lf 44535523123217) (lf 44535523123217)) (node (lf 62129856897103) (lf 15570698344) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 14429708439) (lf 10939924496) (lf 14429708439) (lf 14429708439)) (node (lf 16711622839) (lf 116561655005256) (lf 16711622839) (lf 16711622839)) (node (lf 135804116164759) (lf 936845488643768328) (lf 135804116164759) (lf 135804116164759)) (node (lf 134706483601589) (lf 135255768875116) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10846928735012479320070) (lf 783715955963707422) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 175926223028280) (lf 8265060166213724373022) (lf 175926223028280) (lf 175926223028280)) (node (lf 15101305041) (lf 91268994875406) (lf 15101305041) (lf 15101305041)) (lf 14020088513050675347516))))))
set_option maxRecDepth 524288 in
private def p35581 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2dc210848f203e0d0a301c493094216742cb839f071e0454041805f00b218c431c880312da25bc4ba886110ae216c47d8947115a13bc7fa8602868702dc1ef865b0106108424784a10d8e0dbc2ce859707aa0e7c1c7811500be0164382902d0d6e200c1a1896d0f3e218440d88fb20210d0e04181150b2e12841b780b707ae0f7c210848f0cb61b1c38285a3073e0e6c1cc838f00b60174401896d12e625d4430885910b622f448388ad0686406413688490c723ffc184830b12620d942a8868320361eac67688291a4d1c161ea839f07360e641c7805b00ba01647c786c10df2200c40d896d12de25d43cf886110ae216c45e8947115a0d0c80b826d06ca3ffa1b7c65b0942168c2ce848f08420f5c08a8083016e1c141b7882f203e2edc40f882d19e11c1621083df07ae0f541cd8399071e016c02e805f00b225144a3886110ae22f447d8909115613bc2ba86f92042403c3cf83430e0a310480f884517711c164138829103a33c21b7c65b0942123c21083d7022a02dc1b790270e4d0dbe32d84930942168c2ce848f08420f7c1eb83d5073e0e6c1cc838f022a020c05b805b00be002400180010df21bfc7fa84291f16239c426886f019640841b788bd117e230c430885710ba22a44a9890f0aea403c3cf87050ea21d943d2436f87ae0f7c1ea84210df2408437f8ff51f160e7c1cd8399071e016c02e836f201e238c3cf870511520d0c1b288611ffe254481287df0ea10dbe1eb842120421bfc7fa8f8b073e0e6c1cc838f00b6017402f85750f52242c1a1885712a61d441b783650fbe3ffc812436f801200047fa842911ca21244648421202e0dbc35b876b1fed238e1eb83df07aa1084810839b07320e3c02d805d201e1e7c1a18705108b0d943d2d0231ffe1adc13647058842405c35b90028d8f17b4582465b8d8e167402c811500be165c2f9891b10c223ec277805b1242216c4a4891d10ae25bc45e84930942123c21083dd07ae0e7c1cc838f010602dc02e800900021e9440188010d6e18c421488e311ca2114424893f11921c1432d834319b61db480d8b6b105a2e4a66dc36f0eea406c6848cd9104a336a684c82d1052342280dc4d709b6173c5bf851d1751401629d85668f4b12842cb839f071e0024001800110063fd480d46c78b3a016408a805f0b2e17cc48d886111f613bc02d85a3121215d4490885b1292247442b88ab12a222f424984a1016e1e943634d0b8ca63fc2363c08309421b1c1ee83d70732016c02e860320323ffc42489410e0a196c1a1836520091e9637c849301061bfc2d1848f08420f7c1eb839f0732016c02e8d0b1fea1e947c583430ea21f7c3b1872b0d6e3fdc5b58823038a300a7fbc4db1ffa173c5d64ff58c5a3fda685c48f08420f5c1ea8ff10e561adc7fa8b6b104620a46854ff5a0063fd2417d02f105e20ac66c502f9a0a20b466b502d89ae2e0c28e8bb68c070e6c1c780090006000480c826d1092032c4a0886f0e0a213430188e7085140ae4bd88faa02b250c43e46c7801200043188429202a1b1a49ec959127940a63a98792a04b4094813c6b720464082812c72b128e215c455826d20423106620902389ae3ff43008bbaa0432e44410882f19b93106620901f8c0240762e584d498832eec41186eb1881403e807881a8f4b1e843d28f8aa0330e6c1c780090006000480c501b8d8210a4473884d10de032a80cc86d11ca032c214863904d91eae39f87410e763bd23d4c7ab0f523e2a80bc7270e561bfc7f85015927a2564473501392f62422808c6f909dd403e2f485ed1605403642d88fea01725c4455500990c2246c2fb50079f2e2472802d00516ea207c4128cf2a00b20b441188291a59243642c890ca0073ff45e087bd1769400637286269fff002400380010c7210a40f088eb123222627fec5d309b53fee16a83cb1fb13fe634f848c9f1700240038001085218247c588e29fef18c43954ff589b6169c40d4ff384a63f227f8c009000218b4214868111ca25ac4984fef835206b40814fed8ede0f144004feb81d63e3a7f4c6a90ddd3f9e45d896312e53f9612982c29fc7199c3504fe184a61ba40f4828e9fbf0a341dc81dd05da0c4a7eec85b12913f6e0ec81db07713f6612982929faf125c2dd4fd587a21bac4074fd387ae3eb27e8c85b10ea045a7e7cfb107f13f3646e811710ef217443b4fcb879a094c16681e51f92132c1474fc983ca0f341464fc791ae22e64b888b89f8b107420f85ba9f8714dc2a84fc18a6e15da7dfc0d903e20a527cccf990e553ef652d8b7d1f6e2bea7ddc2f51f693ee61e08b889f6f03ac2f18f949f6b094c1e683b89f671fdc1b4876f07f21ffc7d8cf9711ad3e3e3fb83c70d821c9c4a2894710c2215c47d896f1006164c7c74c5187b20f5c6284faf90223b6a7d6c2ef06813eae32484449f5322447d3c96911393e9605b8116820f041c00c81089f4723541fc48df87f2217e42f88de916b217c45a4929908a24a43044fa1854e2514458c97b11613e7e29d85629f3b07ac1214f9b8e4e200c7ccc9471f2f25c44b74f95834e0f6c1fe81b71f2723547c8c97b11092236492888c9f1f165c2764f8d879a0a3a7c5c96912513e262ed85dd18193e1e28084018bb617da1ffc401071e0ffa7c2c1a70bba0f6c0da4f838e061ca22fdc49509a517e62fd85930bf1) (ReplayFast.packedGroup 6 0x3aea4a9c7430a5d254629d85ba89831164001832d0106043402f805900ae001c00081d70982086430586150ca219d433588ab1c2e38147118e1f0436088c6f98e110c5e1f7434089311092224c0ef826104d2388447dc4c30e861bc2260c45912160ab41a2845980060cb408a810d00ba016402b88fb0c0611644558dfc88b30cb4301810d115637e469f8479083623a422c860b0c2a160c2be84c10b7612dc24d8011088513062ff84c10a5523ee47d8003022a017475e810d00ba01646ff841b065a015c0dd810310ba3fbc0088021032a160c2be8eb508f223a43058443098216ea47dc11500b223ec71282ad1de523ee33b800311f60ab44a4c05900ae23a423c8e18927f11e4474490f8c9a014c22148fb80ae19dc47484791dc123ae48c88ea8007000c196808300b6017402f805711f624fc7318e5903ae086433a86710cd6086c1118e851d0639fc728890f1cd924fe196800311f6016c02e80570c06397247dc10d11f622ac485493592d6224a487c7dd06dd242e02f80591c3923ee02b8603021a017402c8dff115706ec083489b88fe215633488e88c5b04fc1dc436f8ca618b400380011a161a04061893503be215444d40b5835a02d2001c10d000623ec45581c70a5e0b641b748fb822a017402f80591de623ec4858e1b055a3ae2485c05711d219dc75e48fb8842045402e8081091a089c75e4885843638546ed88851be9239e30081ce91571804455487d80ae043443e857d0b76382442ec0b10205000e210811500b6017402f80590102015c001885d11ce23fc0dd817f11f6386c484c41b08b123fe6f382ad1cb523ee0dd817f11f637f2473c8e71cc921760e3810d00b6017402f805900ae23fc29882d911ce217247fc42100b60174040805706de23fc72e83ef03520ab40e085eb11f523fe210805d00b2020402b81bb02fe37fc47dc20b044e1d44244436f80b601641b748e7837605fc70286831bed000e0018421022a020c08680b700b2015c47388a90b9623ec26a84970206389247dc51b16d20efc7de48e98836116a473c421022a020c08680b700ba016404080571156239c47483430a36123424b8103044e37f2474c2cd1629239e3008ef290bb398c20d885c91c715f42dd48c38cde19dc16148ab800622a608681ce90af106c42b488586123ffa43ecfef1a8121be0f3802a90c300840ca4005800a221242dc4e90ffb40344454483a01222121a2c05f1dd10cc63fb87fc8007071400181150106043402d805f00b207341988afb1706069c0d885dd110a222c430885b123623fc4378b7c8663020402f805d00ae016402d832d05aa0e2c241820b0662069c0d8888910b2230470483e5065a3fbc0818021004a096415f83450bd2117c0ca8e628907120c7544345903610243cf83b905da0d12437c4e9109b165c2fb433180b238241f2805b00ba017c02b8103004221347328ea9057e0cc2426c38b07ca016c02e805f0102015c24182bf1cce0cc619881948907091423f8ea6866315ac80785851dd1000e08a808300b6017402f80590102015c001833107be0f741eb83d509062be23d5c2ad1bc5196e815896c8907196c2418b2a8ed7086433886751035120e3b584830f561064426885d9cc6395442bc67708b521360dd817f08b238123b5c2cd1625196e5b487ab1656196c061876b08322dcc5b48b6b085e10b416c8b6f0b7e270c5b985ed03522db42ed85f71236218447d890909d213bc24785a30df2206c3cf857916e205fc3e687c70f7a0704313884105561b4c35a476b8bda21340dd8e171bf2106c33b82af0ed521360d481c1055a395a250c1d704310cc61ef83dd09420cc40e283df016e0b545788afb04a60e2c7e48af510522c241b28ecf1d9a11e476547ab890621340dd87aa909b399423c8e628907380c0dd8e608663043406183df07ba071425083df07aa0cb44d38afb15fa0b541c5833109061eae70384791c09120e081802109063b9c7328ea9032a0afc3d2c5850c6317a440d44838a3a130c2418479160e09147758eed057e1c6c77743319dba3a947308ecb0cee0cc422f85851dc9000e1ef83d70c62000c32dc1c715f112a612984a880070f5c318800316d912a616682c6884f23ec002c97b1235000e318800307be0f741eb81150106017c02c800509520f5c5b985db0f49001657c8b2b0cb6016c02f805900ae0024002800116e6271c4e187ab16de109c474884f10fa05444268ddf032e375a426c1bb01fa1c1471d465b8bda06a41ea805b00ba017c02c8057001200140008b73138e270c3d58b6f084e23a4427887d02a221340e0817f032e376432d8dd4909b06ec07e82ad1c721c160ab815d005518c60e687050c61211630e8794905f094c163470580b2017c08a80030e091eae2ed85bf0f491ea62e785608f4b13a480488fa8ed7117c2c2881a8ecb19cc3a8c41b08bd1c161ef8705038a176c27488fb10c2246c1ef875110462c2a3a8c5c30bed1c160e28b048d8f401c2fb46838836196e33b845e8007000c1eb8b6d000618c61ef81c515fd180e0eb8677043112860e28af286df399c0dd8e088687172c28d84d480070dbc32d84a10b2e0f741eb81150106002400180010c0610a4473884d10de032c1a1882f0e0a179c5c8434380060004250800901060f741b786030852239c426886f0196)) (q (ReplayFast.packedGroup 6 0x1ed4313434b86960d441dc4fff91a6257a495c96b125618224aac96912a93fde0e9805d1bf319846fc408d87e20ee2045c08b000202327f8c47b0d413ef635487169f571cb433287168b1f163c3764f9b8ea620143c94ddd84b60ee2472cddd11c93e3e0e98661067608127c5c1d30cc60812795c1050386042a140c051034909de140827707713c9648c88a49e3f1bbc2c7c61d0f2516362c685af0b1d215e03e88569deb14ec2c54eef8ea619243134eed88323eaa434c91910d10d76339807108b90d6e1ad83ad06b918be0e8862e9dd71e4c17c86f692b3209438b48a1914221c64ac887088af106c22b4ee592862202616c07708b50cae0f58161064f0cac1d3832692af05fc2f5858a8f5b18243d6892b12d6255a3cec79d19120f1c616479d87820ef41df8c348f2f0f6c2ee8cda8def1e7430787968de71bdc30686f29dbb146c2e584dc9d971fdc2e380c311fe1b141388ea792ea22b64a588ac9d4b1dbc3b88ce68caf195c3404e9184960a9a742c64d03ed3a0e2ab85ba9d0314147c74e7f8152036a73dc7530f2939de3a986490f2939d61f483549ce318940154e6d9ca23d9a731c64509a21bda730cf1b1e3e1c6c78e4e5d8a0a14642888cfe9cb33dac7b3871b1ed1395e0618b909ca719147f441df83a200dc13481de9ca33db43ef8f189c7302a40804e239dee3be438d8ef49c43075c10cc675043112d61f284b49c3f041412a80a90529386e20c85c90b96111a460c9631181385e147829704aa0372708c0a901b938160d680dc9c0714f43af4dff8152040a02fc05f1dfd37ee0ec8255005537e619a82049beb00743134df39f021f7c7954def882601a42274ded85ea0ee26f5c7db1e4937960eb86710c4d378e7d388629bc33784556876d154d37863b7877115d1224e4498ddd92d6219222cc01b08b1376e12982c09bb3153c6ebc973120f258c4834dd58fee3e6a6a0c6270eb216ea69fc3d907f125864b987e310b321644b04d2787821ffa685c5c3066110a620884289a1316b42dc84d499e307440ef47ff8fee1ffa463c7f7078a1ffa3aac7550b7518be184862f0076078244ec36b113a25a44634ced84a602bc08044af8922170425740e382fe17ac0e040df81be00440714cdb909e17d24a9c5cf085a1352499c1a707c203cc0db487d87b221f2486c78b0ef6189a47fc3c70d8a200a473c3c10b861764465c5f7109f0ff4424c923124a237225ac253059e0b1a258c4b10b2e12d2423c5bf0be11eae2e88781101d117e2e386bf1f350dbe2bb836d921a22221a2c05108810ac6010801b0bd6040a156c86504470034424884682131abc24d408380f6106c2c2867308bd017e76887dd1e0d001e1f8881a80070ac402d800300be39f2001c2b1022a043402d805d00b2020402b841b000639946f38e5b11fe19dc30182230212041422f80110042379c0df81bd000d000e15887ab0562016c02c8de9068a0ac4001805700b2016c041810d020a00840088109037e06f433b841b08be088c3018081000f001c0d24083855a0abc6f740078fa224fa001c6770562016c02b834511ce180c11382230006106c22f8e8b1ce21f743e88e9080070d1447382230436089c15880030106043402d8059000e00041b78deb1bba3784329862f0d0224c44998849109e224c46581df06da098413483f505d61d0c6f6436f80ae239c08681090cee23a423c83450436089c158805b1d160ac4041805b038e39dc329810d1fe20dbc24e84ab12a6394a49fc3590b160bd429d816291cf0d14158805b00b20ab46f443458562016c73342b1822a043402e805f00b2015c15883451c363b9c75c81bb127d0d16158805d00be01641a28dfb1d4e04340dd840d11cd15662aa85590b7525262f781ce921717f429843458562242c02b810d03760d1449fc2ad02110d16158834488b3008408142b188b2045402e82b11d79238e17e83b89137173c26c42b188b2017402c8dff021a015c0dd81030046004449f88ab0562226c0ce84590836020412182d5059a2524471818508be182c33981f712df0bd41ab48e3821a015c0dd810300423fbc42e81950b06238a4a4c5ff039d24fe22c805d1d5521f61e083fc88b3116433b887c91933c647b387dd1edd1e9649a88c888b31e9422c811500b2015c30182ad1c491e9633b887d08b2045402c8e070cee015c30182bf0576106c3d2845e90fb106c02b887c910b106c43ec18508bd116622c8677110a043443e8948910b19dc20d8057110a117a47dc8fb1c6d2216086845910fa015c44281850c0523ee71787dd1c292216001808300b206141668223032e22140618b1090fb0ab4455445980b2382433b805711d211e422c8ee089830fd40e7445980ae19dc20d845f021a22ac15f81bb0b0a160c02b889b010601640ce887d0bfe3bfc781810d0ca63b4478387dd1fe21274255852f0e7e3c02001c32d022a020c02d805d00be016402b80070002000c22c84c11cf6379473a8e631cb20ab40eb82190c16185432886750cd6086c1118e851cfe3944736862f0fba1a0449888491126077c130826911f63a02260c32d00b6017402c80570982399472d88ff0c05130619684c10f57017402d8e5c8983016c02c80570cee180c49f87ab1cc1116608a805f08b23d4c22c84c112dd310620c81d500a600aa4b7c05d00be) (q (ReplayFast.packedGroup 6 0x171c40151298eb2151a84ec75b2139449e153888d11654496259859d0be1448e1d483a5074e081c161881106ad448645882a6a23f092c138511d8102090a88dc5c7095d44661c6869b048d445e24884b2a22b1e7c1af51138bce206a888c7a70681443e1098e7490a32144489510d8f921f3c885c6dd0da2189a884c5110e4d441e1e28775100144160f282f70641440e0ee86b7052943f606990fca203094c16883f1058d43fe0f28320a1fb033401550fb81f2065287cc2df03ca08f287bc5b109b1241e483848f0a9e108426a50f58c8a1112468c8d112ed43ce7e78800a1e308341aa50ef87f243b67d88802a1d716d426c50e9892212b2873c15f0ac543960fc833e9fcf0f147f3880083730f7c2f0816b0f4e06e41a090e391822222870c6490885437e38883f1058601d41634e0d820e383286ec53f0291436e07c82c0a1b3217c4b350d78bc603cc0dc4f999f320cc286ac1e521a6201414750d383ca0c8a868cfdd0e51433e29d8588a19b1dc43f150cb892213b2864c0750055431e0498246a18b144422f4c8d8eda1dbc64650c38dc6430606b8292a17f1ff427650bd8ce6115a7f3cfe7062942ee1d9828ea17314ec2af50b7875e0a3a85ac5c50eda2002859c3e5058d42c6132884a916b22d448150af8ce6410a856c8d312ed42ae24d85baa15325d447b84b2a14f190c3ca90a58c3a1bb2851c2070581428603d8908926f21d44454481890224da1b5d07b06160daa84fc6630405427609f8300a0bf01d482f509b913221a4842d08501114266054811f0209425e03b9040a03f185c80f509591aa0ff2841c64d2105424e3ab8300a1230134220508f8b061d42846c64d00a6111a084c0ad0211422e46b83faa1131ac412f50878c3a18343cc50858006022a841c0530889420625b85ba82a7054c0f0497180a225c283ac63f20e941ee185907aa0ff18f43f886a0a0fb01ec42a507b8c6e078283cc15f0649225e24a86b48f4b0bd41ac436b8f4a0daa0a9c89702a541de32e805d02260a7c0438de3040541d623d8442a0e700f418481e0a0e301941998204a0df169c2c5506d8c1623a2835c3cd1fb141a606b84d6a0cf057c7cf501582f205226f5c6651bd5116e038845a912f405444b50658c0214c2831c89103c1137645f834089af135c2d584dca0c31b8c3a6505f857e19c4250505d87d60d6282dc5450eb6052282cc5f5119e247282bc2f50641415617e8e02a0a7096c31350518c2a1bb2827c6b1203702ac12f4fed87da0ee27f0c66f0ea10d4e03283529fa717242b04f9b8b96134a777c1590291003600680f49d9702b406e4deb8e661a82438caa515c20da4561400d90e200324bdc5cf0ac216d426a49718aba3bb24b5c071121124de038893692d317b40e04963892e02d24adc3b306bd252e42888a492873e440da48f191e23e2a49cc0f51142080a22ec67708b924de334845c88bf1fdc22f492f878e3b2a3b5c1d70ed524b619a901a924b106477748ff8fb237aa257c7f711fd10ae27a84ae8363069c0d841b7834e06da0f1c1d103c507860e881e08823104421541ff86c63f4a0dcc1a7037106d60d381b48367069c0d941d383a607fa227c413089d080e0e982028403074c1004923859a3f8248cc7f71fd920063fb880090071fdc40148e18fd23e6a462c8e11189223e470888e90f3238443c48d1924a2342480c925124523e6492890091a7249447c485391a6214a428c91910a1220e48c88828d4f252c35348f7929623da479c94b11e521d64a588749177258c45d491592e22452467c971119d212e4b8884a91eb25c447a45a592f6169245ec97b1179245e4a1895a90db25ac436484392d2210a353c9390d4d245649b86a68c1324bc3044913925a18222d2c9130b49234648b85a4919f24542d243a391a20e8a425c8cf07450036425800c9087210c006485190a20032429c85300193c7e40286431e3d413633784569f1701a47c5435d88360d72616c41b18593a160ea8e8483bf18cc0ef40e38352038a084c41d021124ce2f18932868b10641a241498356052212fc1d904bd126e20e849a83ef07540fb444188321102223c419088d117620d845c8603076c1804547883e151a0e0c1a90381110e20c8442887f106421f50278ce6409a301c07d0c05243e20c890e9fab174c7ea504b87660ebc1ab50498a76161a14bc1750055048609088aa85230a441d48296a08f11f447450458ce623a2821c07111d1410633788e8a07f1aa43764fbb87d23eea453c8d3114d40f624b84d8a07702bc08250398bd2001a81bc54f206b2474482c971120940ce0d781cea063075c121502f828216ea741c55b1d053c960e9829f040508160e9820486a7074c32c8f24843301e40eb835304313e6e3218f9aa05b01dc3a850098d5616ea341c07d0d0516062c09008a04f106c03d858508b940962e78562a037017433087db203524ee2ad81a4919b25ac49d488192f623341d148679102250c43350238d2a189a7f8c6691fe140861e68328a03f187438b445b883619a4240845aa03737e43a78fff8f623ffc45345698f8a0d6a2b2c5650b5215a280cc7c50b19111620c8444a02f183438b50118b6a16c42c34f25866608126fcc1d31bf105ce09d817291e33c94478500f899e12f42dd4ff18c7e3fc2804c57b0b75400e02480dc86a3) (ReplayFast.packedGroup 6 0x27ac52443ab8e261c541f8884110220eac37686430c761fd21d5c6f9059a0eaa933c7870fe949960e78a338bda28ca524c3cd1f6a3f6c17c86269467065c0e043ab84a60f341e0906b051e0eac0ea81f31f6a0be43138a3d149228cc282845ea4c7173c21691f30abd449e49983e1224d498615083390361497e05880a909a949762e38b90a43b1f3c90e525b841203fc1625259a45a003c02392578ea2122a92ac495092e097a3acc0070b7619cc3ac857b0fa9494e12c82caa4a30fc43e787c920a549369268bb8a0a73f6c82983b8a49f0f6c1eb8be69b8b3be46c281151b8949368dc8ba6a497012c73f524787b2491a924c385169938e67cb911b163d33b66768e391f91491e1eb8c54905f0fc44175245833a25a2921c2f9077149060b581b0a47f10cc3c8864ea47b183c30587d4927b479c1944895927a225291dc3b91fb6095c313523780f21daa633d23718ce03ac5e7523983e60a4250dca3d01da286a91bc0e901da302291ac255020948ce0268446a463132c297522f80d625a2916c48d090a01c43a8522b885a134a914c42f0a5d489e057825ea44b03ac2f181b6a44707c414852218bda0fcc40d521f8e2a189a90ec7c90c4d486e16682072433028c1225217818613e488b52158a7a157a8f1c6c523c5484e0618116a423095c44b520f87ae3f3a906c7110d3a0b643a6520b8bc206da904c3db036d481e0758f94a40b1c4c44b492f8782446c49789790736480e42f83fca4030fac1dc51ff85c207948de8320a3fb095c35a51fb8d3a47728fcc36107fd44460b29110a3ef05ac2f081b4a3eb0b347ec51f38b6a134a895c6bf225547c621691ef82be15928f6c2f502fa0d628f5c42f0c9d47a62168564a3cf0ecc14a51e5862e0a523e1c7b90f86189a8f1c0c304e1478615391df9162235282ec2f520b9477617080a323b7079412351d9879a0b4c0f991d784a60a3a385c70b0e1e189a49cc0631271458e1e09162a2a3176c8a8509b806e426a8e2c5bf0aa1434e16991c49f8317647e0430f8c6e0c3a69ec63f1a7932ee1f68cba8593024c16446d989ea1b62472c03111c9430e17190c28ff30f3486946a78ff21a9a48ac7f91229475616691d4a13f01a484f50db85ae436a883c5c5220d46ce337908e9f670f047d94df39f9e231a3eecdf30fb21f7479451a98c8e46ca18dc31b2351350e20d8d4288bb01f422e4e8580a63a128eac3f10e2a082c7f251d38b8214342fb51d1841a01ac12051cf92f2473642f887ca39705944a151c9879e057c3c783249ceb081c73a51c7877e0fda8e2c20b0e1e3f928e1c3eb05ea05f41ba83590f7e21021b7c36f036924de0db89370231428e1f490a2a1cf1e2487351c1909217da8dfc17d07d60d528dec3b3074e46ee0f2828ea1930b0c16380a9219142ee1e690bb21a546e61e090b4a36f144408b51b5912e0d463dd835092d30fcc4b4432f87ae092c1fb83a3065e0a828d9c04b051607da8d8c4bb099a16ea8d7c64322fd46b60de83f1020d46ae2f1885b036546a609f90928b1f190c2c7430f861e07828d3c00f11d14696216848ca327353c6ac80492325468e0cd858aa34300fc31c8cf09beb007c6fa519f823e37fa8cdc8112335467637680d90ddd41ce31c9072a3370ed42db88050ebd466610482c0a32f1b1c4015193835a464a8cac7d106bd464e14280daa32306ac0d6861f0c4200aa0a9c637061e054a1d5c3b7075606b406e80df00960a3a8c7c2391a9d350e0d581ad03ae01f40154d3d88f637aa699c2b3020d04960928d4e92730a7c32e84e31271042e03a810a9a6322b446d4d2f9a6234bc08781111a6534be69781131a7934ee0768afe9a6334c469d81151a8546360d481cea31724cc7d1cf911f4535466a88d5708ca354a7d5c6a91f5546260d581ad0832011c0155187870a08f2422c8450ddd46166a984671aa145060279140a307219404251818e5e1bba842c02f210945fe3548de4a2fb07540eb823ea2f7106420d8488a2f307c41464e71835606b43118e70a137426c0ef48e580b60212043c42911ca021a8bbc5dd1e7905ce02d8172a2eb0f6c1fd517391d245c623e847b048145be1068244a2db08241058750a2d7081c1be8244a2d3057c1c281a4a2cf1b3c36d8626a2cb1914321855ea2c7170c87751618bd61f140c8858a867b0f5c19e83fb22bf230446c515d8d5e16ea8adc1d903ae0b028acc189031e00aa342c51d0dbe174c29d842d0d0a157c2fd890ca2830c7c8a0515784b20b1a36cc5c1222d1b3636c86cd0c4d1e863be878d0c4d1d8e3d087630fc5455630b860b0f31454e24684870cd21d428a8c0eb0a0606dc8a7c0050bf145362fc914b822e21e643c89268d0b1a1422884849eab16d42d8858a9e7b06dc139c0050be909be139839304dd368e79e8da308ce3d528a4c20d06b523463fb88d0a28f1aac24d42059bc6081288cc09f05d244628a2c3bf223d436e1d483a50412436a8a1c0770b21450632581f6a27f082411e42c986fa083411e42c585920ebc16244af8b821b1c257513d8dbe134a89dc5370b4944b6103835a91a323444014cbb8fa244b263bccbb19220d9c63b4cbb86d20d8c65d5139840e412c1615137a21e00aa866c369219944d645882a0a267170c48c5131849624ba897c543029144b60c28358916b0a9c45a84eca257)))) (q (q (ReplayFast.packedGroup 6 0x46433c911ca583286c95c887d140f235c7cb83c1140e49c295fc51717054ae63fd8840a54b0fcc2f68a1b24931fec910821910821fb43f481e50486067c1934f1b8e062e7250dcf1b0df2286c45482f5237e05f40fc896901ca2cdc8efc3d90552477c43e4a1ba54a2cdc78d8a1b0df2491c43e88d511620a9c1258b1e943704341e68a1b05ea492250dc8a91e36286c95f8b3694370fcc0d48f1b0bda039450d81c1146649ac0ba92b9079a0ee419081f11bf54afe92383c1212a0fcc1e681a9248e1be445882a704924ae41dc52bd83e61e1c19352b98e6e1cbc8de4f1b9e364ae495dc2f519764aec955d01707820ff459b88d51f224aaa95dc2f5237e05f40fc896901ca2cdc6128b1ea5733c6c08688a91c730f3417a8e389fa33f444454877822e21dc4574f1b821a1fec18183ab039e4a945b0924707820ff446d887511ae3e5c41283f30bda488410c8bb906ce49340af8f1aa04f05d486e4f1b97062e7427f811901024adc78d902703494ade767874504893c6e3a587471e2a11b478d52b589fe112c27452b382ca3bd2940c321064e46f43b09280a5630fdc957cf9303694ab60f2823ea5572c1493f8baea553164c0db8b04a54f092414752a5973a03b459b52a387c206da950c6790e514a7e0d582f71f694a760d483f31f6a0bdc91088410fd24a6c254926f81fe49ba94dc1f102b60c9a94ac1e504854a4e88d90ad242d49fe07483e1241549260e78e3987da06a48df817d077225a412a873180ea04121d5d249169a0eac93f87311c71496607289689c7320948fd8e38a3bb47745dc4e39a48e0f041fe88d71f2e38e4949523f8ec247c28eec36716c144d628e90609bcb07c47084c478ec2200214eced71a923a8c14e8880988b23e446e47318e62073a612c3d910fa092c89a88d48e630bd48df83ed02fa0d643e7896900ea1a748ee87c903ae17b40d48cbb104a04143a88021004a02bc05880a90e622ee4612892f172214748b384d7112e4a52612cc2510fa235c7cb8e3923723114623851d12a51cc634e87091bca49640f687310e7248fc2428547085e17542dd5295885e4872947c793064949fe947927f0756492494a8b4ca5332c1494bd22517394a561e091fb163e24bc5b083d707fa235c7cb9293a49a2e440af91f1085a173c28e87a90ec216d43ff86b709a54a461d982c2a51f49249458b4ca51b173c915528ba50e073a944cf9121294a1e17a8207237d4a1621684d6a5073e4c0db52818d6e1ffa93fc8250755485e2e386c5242d0eae1d58840a40f05940d2501787b20f6c5e74d0d8d520a3a506c3cd07660c5c14643ab875649245a68a0d240e205440987ed0f7e405c17580a31a1a091280bd2070f7e205440987ed03ca028c1218d0d839e086610c876b00ea25a2506c3ab141a31be3059016941b2d3492483ab1032204437c8a0d18de343434f83c1248e0ff446b8f971f961fd293ed05f0ed601e40e04d0d8782491c1fe88d51162312463a824b054e03b468b4c6f8df20bd41ab81f90d3e31bc3fa83c11f9625e442f887d166d31be6248c7507b2092c43e91df0545283640c8811141a1a7c1e086f9176e491c1fe88d52056235c7cb87f50ec21e2440085970b2617146378d0d01da14142764a0d879a0bd41ac835700f207943fc869f06421de4506819922f5283633881d7235e189c12b83b9052a01248c843ab87562102100cfa704010eae5068b4d24920eac903527b87822c1493acfb717390eae1d581cea4cf0ecc1d483b720a548a6282811887571eec3f687e920720eac1f881ed24e6499c3a880a3091248a4245527387660ea4191526f81fa00aa92cc1ed0146091a1d5c3ab13ce1eec3f6903907e2028c8bd835124b2096c37992670ea249b624584c30911499e07f8209059549661a8825b0f761fb43f49039112e1ad493785b50b5649640ac8562a40f48840e74fcb8ec21e247e54a0d941a21028f5c2f90ebd3f2e3ff88010d8217146234a0d969a49244088a0d0d271a4c9334a0d969a492440887130e2a0eac5db8689141a28f634f87f4941b0f043b08779141a1b043ff89e712f2189c42f8a2b141f0f5c1fe4a0d941a283c3134689a386073a2ebc6c118890eae1d5926d10820f3451e8fcb0dd21b5c35b83c10bae1a243dd80070b663eec92783fd11ae3e5c3ff87610fe93f2e37486d720720fc40d485ed24423f6c3f687bb06a210647e284c7245928f68f583c11f96094c90285d70d121eec00385b31f76493c1fe88d71f2e1fd4503c7610f1220042e28ba68baf281c1f885d7000e1fa49394a07940e481c2f18a3ca4e70f341f88a4906a20ed40ea83228baf16cc2eb920714913f2e129920520720f341f881a924423f6c3f687bb06a210647e5922ca4db0eac936884124e6182c322863b24e949e64019277a40625e293ad0390a5e48b2939c3ab24da210437686150d56073c81c81a90bda48843f487ed0a5e48b49378e8324e3079419350398f7a40e2936c2cd24d949661f892210fda1eec3de83510d6a12642979259005603fc935526f8a5e48b492c8446a40f0f0451e9207140d49b612991bb879a46ea934c2f7005547ae0f986930f0e47aa868d0d111b50eae1d58253079a0fc493486110c261ba40f9828f052a0acc06c80d1039e17b40e0829724d717b40bd81c0a4d31c4c38a83f1231a) (ReplayFast.packedGroup 6 0x57c5dc87930ea616345d7816b0f4e37c26ebc00f00320ecc17c91bd1f9218ec06e86d71be933b6301810d25a601bc6768c67160a2d840cd858d175e05ac6f44db99bae0cc26b1cd631b72045470352e3879a4b8a6adcd631ab604446bf52d78f260c8a021d2df03ca08f411f804303ca0f3404980a3033e0c8419381db07660bdc8de87f10c7a3f2439d86a10c32185496b52e98d0e189a973c66710354b9619d8e5ea5330714083404383ca0f34021804125314b8e0f9863d06454b862a385ba862f0c5c1dc52df85ba4b761358b72a5b707cc85d52d9833e0c8296bc02b01a21bb296acdc31b02043c704468188c21a02969c06f1c4109ae1fa826aa1e306348784ed787e23b5a968c2ed06514b1e1f78fb4a3b31b748ec52bb8f8a4ade0c88358a5333f241d98320831f063c2c642198bda0fcc10c527d8782200293ac7d1103549961df8b1e8d9f1b3c44b524984160b0a923c78923cf057c1935145879a479c190511183ca0b8414850018e2a001a76bc7150e262922135d2bb103a09aa76ac78703da0c9a769c6e30521214628288509b9313e468b4d4b80e601ac0d24851a44a03ac7e847318e3a045a35ec67f0fcd1ae68e38d31228915e67c880e92492167c0db426b8af209ac35c8bbb06ea0bd41e7810d039e0fa40d4817d237e0ee415a89688d7309ac95d810d039e0fb41ba82f5079e04340d4817d237e0ee44b480af0e6109ae1c2927504d61ae48ee86bc8e3707ac19346bd90820f3c1f8810d231a0ffc7ed88d511ae236c8058875176e27ac5b08b1f07ae0efc6e485d310a2073c35e83b90492096c80083cf1daa203c3d087151dae488438d86671da521462e9810d231a0f3c1f88851077209641558d4aa0031adc402826d03ba0c8a6a5d18d1fb6352c93283209b932c7c08680df1722144436180c31b9209bc08b81cf100a07740728a33064d214617b82f9076627ac7c883cf07e204348c68fdb0ba6214440286d30dca491c31383270416056c888929890a3174c42846bd8bda3f141e783f11fb60ecc17c926b0d7a1b4c80046bd85ee0ecc1e7880f240a0c6435e526b87e21c5416186752441491e17b82f9076646340f5821b039e44461f885ed1f8a189c93787150595352e8c681eb039e0a5e2f6926b12d23f1414b4851879e203c8c683b305ee0c6490281cf0d7b0f3c1f88fdb0bda3f143d0871504164884165866724de026c12146b9a4ea09ac1f88841021a27ac4f3918d1f6a0be416691d5237a0bc636a86e70c4d09ae93a9111070a21041e7810d05d6491c5db89e513d22ee45b08b37163e0d9c1df824b256e35246a68d4b11aa235c0e788b11102402c2f683f305da0bc4179821907723a8c96381fd03f60774135826d017202fc35c86bd10a1086610c927d24414b3e3c791e8a22349d41c29247021a21045db8bb916c22cdc1b383ff11aa236c45888bd10ea3f7488881cea597094437e82a6a22307941e681a907e64b1c1dc82ed05ee4b2c5c88511259a0a5405b811701ca038c4b49111175d4b3635b8f1b0e4d4b2e1f989e713d61bac14a80b701a20364015926b01ca2e74964c505022d4b1e1f9824907660c8451980e5258b3c6c15352c3852a201419352c1875e0a5295dc57917754ae60ad8320a56f471c58f52758af2207c5dd4579870a15e28e1c20706ad3b361ed92248af31fec2bc8ecd1156470c58248ab878249d2344cf91252d15e6766810d0ff60c0c1d58b8311560f043448b6107ae0ff446a88d711b63e448098f971fba2edc5ce85170d8248944f589e710061ffc3958727160a164c2ca85c50ec219fc37c8ba7177240e4910929d06562ebc3cf926f089625a40b285788d131a2458f52ab8306114c2c644b1884612c2952d083251716a42da84da9d9b22ac086928b1d994a760af82f7204d3b36455810d0ff60c0c1d581cf104a2ee45c182d907822d841eb83fd11b621d41b38b9d09fe3b3494e81189d9b020476792b70e8a215c769846d1d994a760728d7d252b066c4b4524d833625a40e74a0783b649a2344ca07021a1fec926868907ae2d82926c3c107fa235c7cb8a07021a1fec4558bb722562e440e789eb07e20f340d48fb51fb60be494e90f78e2a1c4c49186269457169c87b4a0791561c4416983f11fca075c94f8253105e043441283cd140e0f6c1eb924d17ce28ac0d4922124de3ed433a81f105f2442c147524da31a3eea503c3c107fa235c7cb924d02be281a940c257077149861e681f30f0e0c8a924c1a71f2222c49308880a36b0f049444fcb8d321fd250dc17b052d281e1e682e103ca4a02455ca07257622a49238a1b140e0f042f683f307fa22ac46b80e520163e5c0e08197176e4ae47e58b37064e07746308b1e9157286c0868a0705d61fec18183ab11562cda88ec679048938e68da922098c31b04125826c91572d845c1810d0a622e7427f8e071d9e2edc45587031cca0ccc8ef4a07940e043471c82f519764aaa503c8a914361fec2f683f318c203940e081971082491c1e08a0707f931861f985ed021a286c924927d0df2491c3fd830307560f0488e8c7518c2145c1fe88db10ea3f7408c8729010219e494a524987e617b4924511d87e617b40d49247079a286c08687fb06060eac95286f924fa4b0443e88d511b622c443a8fdd054e09245db8b83173a0ee428b8f83062e)) (q (ReplayFast.packedGroup 6 0x22b693d8b72915705b458288ab02da4ccc0218b4d160a22b45b08b1f176e1b041e2882917721dbc98c52978d3e0912470d107174d22b658f88ad115722ac5b948ad976e081c3608043169a0f1416a837910522ee43b787ff12da25d47c88875115a4a5c1cd826d03ba08f404088e09db33b648515333963e4a465828b3718ce092c97350b1836605948968e7510224a4276cc3b31ce905b65dd81c500861fdc0b68b4d163e2dcc1e2882517720da43b783ff11ae22e47cb8919118e166c76c8b6105de0f5c85883129db32dcc0218b4d17720da41ff88d51162235c1be817d12d203949798b3705b2081c896934d1db14bce12583d90542212c0fc82ed237d309617d8e748ca70f648e3416d838a4ccc58f8b73176e1b040b68bb906d21dbc1ff8fb1118d05b60e28b73163e2edc3609333078a1fdc6128b6105de0d8c99283d711aa235c46d88bd1f2e3f7440187ff0b361dcc3b4888125e6093459b89e913ca17b45ce85050e4e1cac37c8653000e40e4495879f175e227c19f834102da080a612cb73163e0dfc3df817d12d244b41ad80e5166e07e4612535385660baa9a8c53f0a7a0c029a7c3d7238d358e15c8d62a69b1d4c3ca86910c9608fa9a5c207209644b40dd90a2a1cb1e7c87248458c8621129a4c34905814d1e17d83b8a68b0364068802b0e0a0bec0bb90dc8553077418942a585520e6c15253438c820a42942c51d25094d0698e85b512a54cfe3f687e906a210dc32747858f0a1ddc90f5103878a1ffc8818312852f06a405b80d901a2045c0728296a67b1ed41a88301086e04fc2b251f787be47da99dc60b0f294ce61248292a66f05d418050e382d617841a090e303694cd61fb8fc706254cce0218b4ca66318f43ca532f84922202996c7850c4d4946011801501b9204e4098fc524a14cae20f84190abd371e6e38d8d021e384a96ec3bf04d9487e389921e84e30efc1385287a01609c2021c04325b939761c292869b9338946e6810f1b41341672e8dc91a09010e4118042802f009400b80daa57307ac95c5253879e1e3c2e8880e82c310e40b087a89113173c26d85b50acd010e02192dc8cdb186433692530055010e02182d511114ca63628d04a64f1144245532587ae0fda132c2650ffd4c8e320863d064d23864708b9c91134b741c18888a643187430a87d4a63f14ec98ec42d0f514c6e298844b1dcd4c2e91093018fd2210296fc6430ddd231646289669d4f2044753515b83b2075c1615137858e0b0c03a8dfe9fd7082c162488991124b72753c2b706ad22265dd8829105a222417a83c917723a9c3b0876d064a057c5d34ea7a5be0f1c44482f500860f941e48bb70d82279c4f58d4f0ffe0ee44ba824904b222b413681dd0642056c0cb8155226d22260e28888918314ec2e7842d0abd22265dd882d160a4b7c44486f9176e2e742828fea9113010c1f283c9105a2c145b083df10522ee496f83c7176e1b046a7931b22b60394444824907664c2c75393009113353c1ef804307720b0c17681f9173a141498a8887111622247cb8fdd11821ffc39587df0fb20cfa98dd2df176e1b041e3876126331ffc4b68f91262a2e7298bc67f1705063630a86ee830f06340c3802aa62b0f7c912515b87920f948ad82c7058a455c1d9832502b6055410489eb00554226024804b064d25462e789509ac702bc8444d5b9ab6358c08781131b814c4e33c872aa623150c2dd530f877e0ff2986c1f906a94c2e0d383c70fee200c3ff85930ec206dc443900b10960bb498052bb87d64aea984cc67021a041c2068e00a60f0c843258324a60b1e7c2c850f187d643c2900c2f524014c0e1259126a42713e4909530186460ee40ee824904d94bfe1e390b4a5fb08fc123806f0941495692a83b8a5f7020408c52e38ba61b7c4074043a5ba07144168bb7166e010c58f824b160a319c971471b82b61c6a97cc5eb03814bde0be92f58f7e0d62979c24b0fee2d841ee8880a5e3177c815901309da168c2bb52b785ea4ada977c5cf09a54bb633f872aa5d717ac0c881c0a5cf2edc971cb9d224f1c0c89342ad855a022296fc043163d4b6691383b88d9f1c243674d65822a3592969c5ed1f8948be33292e6a35f13e4887c0ed022d400e3d3853706df17841b7440584a60b3414741e3912a078a035c06b00de0b02201c181221d010e96e8823008509ae223908d009a0a32021c04304d60f941f788a884d709ac5b980430806010c1f183af075a0f340868405235e48bc0f28fc90ff20a3c190864303ca180c80186d7099613440cf8247090e19ac25086a10ef237d2917c04307c646bc20283af075a0f3408681e51f920a3c19086e32007400c00c84a1033e19ac12351af880a010c1d683cd235d48a62a087b70ef247aa8d7c1e525b208f2202c405008537c681c88408fdf48843f788408087010c96e48e181d648a2021c3830086238408681c5059e094c1e681e5051e353c1048fc913d637fc7da84a905f246bc76b83270c76067c12340438706010a6cdc4651b35375e17a835491c30e144704ced80da48ba259c5110965238696e92df008607940e28ced05ea08343fc83cd05ea0c844f5819702b6057c0aa83591bf623841474ced83ca180c67682470cd6128403a80791bad37a63ea8813219d375e0f283cd021a319c5828b611bae1fe419092e30fe2) (q (ReplayFast.packedGroup 6 0x440c14d88808d370e3434d8244a58b0df40be81a907e63f6c910835b06b208341d982fd268a0a4c374917ea4f70a3435486470dd9440e7518e011db606ec97240c18746043406081ce86273f5437588110f9a484448642758046007408040c184ea054417083a3008604341f989e513d22d3459b8b73176e0f6498c83bd07ee235446b88db11b222f445c887510b20c4c5b082ef22062e44288881d17724bcc07291b7023202dc06080bb000649ec5d38771062a053435e82aca4f72d341f98b61077a0f6498c83f711aa22f497980e505c22edc46d8fdd0ba249ec966880ea4f70ef41ec931907ee236442c88d511621d8440286ff03ba0a5412482a70df248843cf87e2a2072d345b08b73077a2cdc1ec931907ee235445e88b107e606a440e8bb925e603947ea8b3724f60ee412492c486272dcc0218b4d077a2cdc1ec931907ee236442c88d71172235445889eb07e6043440e8bb9220605f41be89691cae03943cf83a1062643345d3431387e606a47ed929102fa25a42e88313101d440e5b9881d17722cdc4f5817d06fa440c72b8ba70f3e4332973c7a70fc54afe058849aa5231b54373921c86271d84402878b06260c540ee814b2521395e4b480e51cad4a46408921d04ae1ad414a80b104ce06921d0c3a105da4c34150527ba126477e010801b0209440e4b48fd50dd60fcc0d48fdb0f163f7c1ad820d0436387a7efc8112422487272bd22126ae0d6a706c7bd1de909d61d1810d04ea073a633c7bf103509d60a882e10746010c4f58b4d166e2dcc5dd8bb707820f641fe88d711b63e5c7ee910722562e9c5c88c6704322d84420827524421be41c68e0d0fea19e434f92bf0e5138361c68b7300862d341b182ef07820ff446b8f9722562e448838ba70b9e236c43a88b911aa1fdc1f981a91fb61d843f888010dfe166c0ee88810486092405191031706145c14b4c6797762dcc1708b3710820dfc3df92210df205f44b4835b01ca07e48ef48bb922e1eba13ac3f303523f6c2f687e9116e0ee4940827904ea4cfa45bc5cf26a24cf424a85ba8d1310b429843a3904605441d181c50796010c086882911762d345dc8bbb16c22c143b782ef06ca0f7c34488b6918f248c94848b7878a22dc4b683131cae231a45dc3e7059e094c1e5820706f2428c9998811225a0d5c0c0819b03b60bf40818dff22d600947ec863b243d0e8e41183a28af339dc2b143a387ce05441e5804305ba20a47068b4d166e2ee45dd8b610ede1fdc1e283dd05de0d940e28b0518ce069c4168bb71fbe02dc6a788bb049215e41d1896d111a49ea7efd359160922ee1e28fdf052622ec35b8973118d34863b88d209e371d5c3ca4e0d82a2010c4168b4d166e2eec5db83c51c1a2e4478d90c49c1b4d6c9848b37038a2c14633804310522ee441689e713d6383412492e6a6b72cdc0e28b0507c220b45db80b726b321445ce4e0d85ba353c1e5882907ce0ee414982fd0dd21b5c3ca810d243a041c70687db1c1d38360868c671c194c261bc81c526114d5e0fc86f905494d563e88ef4a4eb03641464cef8eba150c1804cc7998e321493a8c7c998f33bc93a8cc699df33bc1b28cb2a69b0bf41ab533585de0c4a999c2cd040e0fa47f253178a8a1d7a19ec2ef06794c4e05186a0867b0d8c19e529184a6082c15f86270dae225a909c2ff077100a631180290601417e010801301b9395e35b81dd080922ae3c08fd48dff0bbc1b193348b430f14895459f83ce026c1234311892213e427642a983ce03641484267808203720ffc2fb06b105b61b483fa82a32c7c08682a9039e0aa45b98043169a054414c816d07de207c98c881d176e2ee472b8b9d0a0a010c5a68b6105de2dcc1eb83ff11b63f7443a88d71172235445e902b078627a44f292f301ca484c08b8119172202fc05c8081000622ac0ff833f0dfe07e42cf85a10622220409d826725da0ab2455c08103762d8417785ed13d227943cf87a724422ebc37c905f1dea1ca41888ba70cfe053415646ff85de0f5c4f489e503fe0cfc0fc83110276088c455889f09de1bfc101431187860c5418887610ee209a49488ba70e5606848f49316a5e725a40718165175e1e9c0ff4e5785522dcc0b68043169a054498c83ff11b63f7443a88d71172207c5db89e713d62e7428292a91cae174c10385ed07de0f0c0be837d038239d489680e505da0e9c08c808125220c4c3b0880f0da61b9490e529183ba09a49898242a4eb0d8c1b38ca69157104c4554cc786d2331a7e6c8112259351e05181a49a8b3f341ff487ba362157a398c17d12d10aa6411816c82a32c7c0a8810d0552073a35cc3ed24e90aa60b68839252205460a88b1e83f71d84154415182da207c0e2816d0086043417589e513d22d3459b8bb716e60f0c12583d92632471c97988d511ae236492288b1117a216407282a705421be4910881d0f3e2ee435c80bf01720df45b082ef03f607fc0d087310276210c43d90cd02a11cc66a28d4710951ae61ec91c711aa22c412582a711b621d439886b8a6330da440e8bb8a5e72dcc1ec824b00862d341e18d491a9a471c46a88d7116222041778b6102fa496497952eb801e0412954c17d24b2045a753c3eb25d5252e7c991f682db05b45dd48ad840e428c16283b31d4d22ae034894b213d05b60b688ab105a22b293dd2a91231) (ReplayFast.packedGroup 6 0x3bbe17b8eeea02b0bdc80a532987b60ff298dc04708852a5e54891f7152d4c663c88322a627170c2e08b96a61b1dfc70141018022003c080523b879a48ea985c5410f8e162a984c5c30b7e2eb2983c1d704794bf67a98f6708da368297bc3ed103548ce3229232a5e70eb41d28328a5db0fb43e4934ca5d7177436352e9877e0f0459252e5800a06d2139c5dd04e606d296bc0c315f94a0e1ed9282a59b487440d4fed85ea3fb2962c1bb0349052617b815502914ab60bf8588a55301cc03a8dd69807170c2e08c0299bb170c2e08cdca4d33f6c93483b8a54f0e1495652958c2e182c3c9529183aa076c9485277878249dc93e518783ca461a948c6250c264b5a947d1b907823f3a93acf011b8609a474b525b8bba0f6c92cc5f7000a06da19fc3d7067d3e8e7d181b6a48b0f848bb4bc99d560ccc7334bc397860d9c5e44bcb87b221f49878bca9e7b17741ed8f3ca44f0c943a99307251d457e48085f8a1ef17642b950e38c4618643ea50c78036003c0b147778eee4cb2825c50925d937d60d48df5038101e603c85889fbf0604109835a9f9b42741dc4faf841e0912690c63b1fd1341e1e08f949953192c3ca48e191c2348465448e18ede238213ac2751a0e189a76ac37f040e412c8514e578c8e07da71cc0790941380674281f70c8e134a6e2ce2d1b8a384a6fac1430771371619a8dfc869b0e1c76a4143869a050a6a0c01125d534fe008800f020534a67e28d409a0f37d401281009a0b0c041dc4ca5891214c2651c23f262608f20a1c143191d32861c281eb013608f2647c75b060131f61ef90e29897085c1ad4c49834e2c12612c177184929367d88d3e94971e2483c4a338bd63bd2470c76d1941231e3569226916f0ef418a48958d823eca32cc6590cba1c92344c28505d5175e1de83fc87470f0440143078a6e108c2a7430584960f0c42542f19f2e44aa128d00b10960c1c136415184960f1c3fb900b10960c1463040c18182341c62586c31a51030606086bf0bad03069948c4880530e8c08681cf018205441d18251116e0b341f8804311c2331c5b988950052207c3888ca9199248847f2879f03f20eaa014c043021a238412983f1035200a445b8cc70d120b3442083d107720bc44088a330a5e34147678efd248a067415f8e6516c20cec75442f18352094c1f883d1077247541669221105e3f943ad80fd118e0c0400980dd05e23f62519c3d11faa248c3ab921e91c34ccc0be837d1f9922de40e8bba84a303040a882cd07e20e8c3fd8b7304a22104388922126663f943cf81f90086331c5a683c116c20eae17783d7264a457c19f425182a20e8c06088b7102220945b987fb059a010c086838d2696094464d8ca5075631f428285311d9e3bf419b8e6502fe4284519425193d60b3445b8811071a4d2c37c882516e60f043fd804313ce2edc5b0836307ae43141fd8b9111ae09447cb88e0916f20945b987fb059a47546f8925b0ea222dc519c7fb0086043464d8ca50756328c282931b191d22de16687fb104a4ccc3f78b7316c20d8c76843a183ce49d2128d1d507e20e8438988110f0a0944313853d1c06409417f8a3302ba49ba1d0c38d074220942f681a9059a4884417930b24b61fb407e88b70b3e1c14813802a87430b341f8820726661efc1bf83a122460bf487b4895877a2d3237fc3631f451a267ed83d1149500a652680290c670f441dc4251859a094214ec20705370df48df425183d21a541c6823f048e0afc94a40c1874604340e7815101820f445dd87f707462dcc59b83d900862d344f389eb07760e941d3826110fa235446b88b91f2e441c5d3829b0e320b844128bb906d23ecc3b789190d6e166c2e3925d04a20a745b0425187b20bbc37f8881062a18cc128803b0d922254678429d86fa43c49a2829d1c010a6e0a883a30536030226dc0b1052d0e861bf835685370eec59b83d117762dcc43e88d71f2e2edc8958b911082010c5a688db1fba21d446a87f707b2279c4f5838d074208645b082ef06c61a2426d8ea31a920a6a344c38d13ce27ac1d4827f05062e7428286891b8a090a700c37d02fa3f7c1ac4dc58cf21a5439486f91c711a26040819b24b2046226dc3a910221eec3f692fd03d20a2471c43a1874a0e9c97b429d83d20a4214bc5cf09b61a2426c40c1874604340e781510746030414e881f176e0a5c5c88511103a2ee45b98043169a4c641f98b37077a0f641fe88db10ea235445e89e713d604341d0821916c24bcc07281bb236e046405b8081173a14bc3818dc51d523994408833b1e0d0e861f983bd07b20ff446d887511aa22c41be817d255235346a489691cae02dc072929105260e849974297853a2cdc2e986eb103e2edc1f98b7300862d341de83d907fa236c43a88d51162279c5ce80ed0e061414153829726710a765b98b3700862d341de83d907fa235c7cb8bbb053a2e4492e912b12322edc4128bb8853b010c5a68b73166e0ef41ec83fd11ae3e5c5dd9107174e1fdc46a89e713d6043414e884117721b8c1b4876f1232166c5ce80ed1c023ebc5b04e018dc64b141be8fdf1c0207a434890c71c3d0a761de8b3707b20ff446b8f97220e2e9c3fb88d513d60e34953821916c20bbc1b1829d1a923a8c3cf829aa54f1efc96251038d224ba27d7c2ef0dfe22040ee92a6853b35347d7829c8537))))) (q (q (q (ReplayFast.packedGroup 6 0x18ba2fec5fd0a6522b61f688ac945f17f4298497d8836103c1178ee8826711340998eff0f5b1194770465f9de6118c770444d889a169e79d84651ecd113623484631e89103e20c841b081e4d849f087450832106c20793610c22186423086a10fae11342d3907f0fda197c11387ac9177457c4bb47ad881e106c20c86a59dc2119c774465f881e106c20c865f1eca3d8c75d874f1fee0cd433086348cbf119c7a68f4b1d6a197c3a78ff7066a18d645d88a2889b184420c841b081e4d8430c84610899169e207841b08323c5c2338f12889b1fcc350440fa7c2103c3a2844c8a9717a42dd444d883610649b1440f88c2186420d8419081e4d9483f8daa881f106c6ce840f089a112c2a5932b1471152e23093e1230a14a2226cdb127c615346b584610c22186420c841b26ca36ac350840f0fda36cc20d8d9d0ae2065c6b7440fa7c6461420c841b08c2186430893651b3a36c46d586350d42169c5188a431482152c51d85db089a461452185bf12fa1f5c9f084f10832106c9b28dab1a6a34e420787ed108e20a440e8db3123624745178a470e9e1eb42d28f9707821a944014a318836107c51885e90b0d28c620c841b26ca36ac23086110c324f2a2d3c6110c32118420c841b26ca36ac350861f083e4cac2af85a70ba21bb46d68a310fda161a518ca31148a1afc52353e3883236524d0c99d13421b044c45185a30a17f49f0c41b08324f846ca8d9d08c636829f0c41b08324f8423584711e6d4f8620d84191e76119c7a95185883610648c28d36a7bf17741ef92e48bff14044eb45fd883a107c2ff85fd0b75366e2398d9aa7bb0bd41e690fea6bf0dd49af53bb87c24eea9edc2d320d54f6616f81e505214cae2e7932aa7af106c20c869f014612229eac5db0bb228ea9e9c5eb25594f4614f8a18a79f16d49774e679e0e15c473353cd8d521ab416353cb8fda1a829e4c10f01094f1e3c79078a78b0f1c36085c3100543863f48643100a39ea668c0471dd932be2b090e10ac531fe339892498ef11442c340f580ba043c27280f491e331dc6578c7f06ca3342331c8f10cc54f0e7d491a0a78319248b253bf8a1a1afc8cb4aeda77e2bb43628ad6a77f1b0c3608ada8ce319943388240a77b1fac73d534987664d229ddc51901d24ed29dcc3db0bba232a981c0f326054ede1e386c1232d4ed62ee85c324b14b361f492cca76303ac281925aa75f0d9c992539f879a3ed49408716913b22747c54def892a136207ac0a7053e03d2331c6631bdd16ae2da85ab0abd33d62d3855e8a0f33d4568850715ad33d628a850f19e94dc62e7855e959b144c28c8acc9be70ef43608df2a2cb17247cf493d879a079449e5009a2ca4024376507985ea0dd483c496192c249f224fc76d0b8e1fdc29b85d9108e246c48e89051f2e153c4008331072a127c2d250ed87821b04876930ea6d71c9c409cfdd12411eee9b8881d14d21eec9d78a59276a4ec49b583ff07b20f5c1b48a5314ae397452a47bba75e29649b885bf14c21e04534878f14aa0da41de878b0ef64ed41f985ed03524e7c4bf89830b7a4ec499283fb14ae0f64529921f10361eec4048812a7634e7c9d853b5a75e29649cf85bf14c24dc452783db103a29a49da878f276629529daca4f275e29641ed936ba6e24dac7ea8a51275e29649cf93b1261d4ece1de836907f64ec68af88dca75f208c9b853ad86d24dd29d5c66908ad4ea62808a5ea73f297c9b88501103e299a3ddc3b326d64dc49d383a70b7a16fc53093a312fe260c9cf875b0f76189a9d3c6d3112d1eee9b887cf0f76295c534882314b24e961b39374a73f4dc40039221103a17a45278a6914c64e7c2fc53a38dca1e2c407539fa73e0f6c9d0c82314b14e7e48d8f9123ee295c17a8a55124e217c4118a59273b0ef40b650bf81e642fa9cdc5d90be9449e0799126a59f057c967524187be4902612c37d18491c6e1c2871aa04f055c813520584b6481292ec5c324b90c3e01d830ea62f0bfc98b51b380f646ca9ccc0331d3d0cbe459832ea193456c86448d18782234286ac3cd21a9465e2e19196a72f10d4777802aa72b06ac90952db8c7a4b6a9c9d1cf223511ee31f847b08894e466ca846f1b554e3e1e38800a71b170c4fe5019830a40629c5c3a506b14e2688d8b12a48f0e2492353878032003c070486782aa219a026c63f009949160749244952f2a5c53652a381d24a8a9c2c91d0bed4e0e00c800f01b54b9697285f6a4671344919538184ba1ad29bfd36126c736549b18daaa6fb16d42d58562a6f70f3c40753799d9e35fc7548efd125a3bea9bbc3ad074a0c8a9bac5f926e721241ff536783aa4d9a6f2c3cd051e379414953718b8629aa9b7c5c317114db6287851516f53bbe29f8eeea6d7170452e530d85f24c329b4c4731e7548060d49200809b01342225361a6c23d142338f5ca6cf07641475365a6c236549b1c4651b394d8623684731e6d33562e085bf19a9318e2e085bf18c5405684184d690cf150c80a417190ce05c29afc1851bad4ce6487843f068a192419346878d0e1282569d33915a54d7631f844499cf170c2df8ce6a6b73e4c9875359877e2c8a9abc5c10b7e2e329a5c2f703294d161e787a1101d4cfe2e984d2a0630754818530783aa4c1a99ec5dd090606ca99cc50715b1035606a802aa65f0bd4996c3ed06a9) (ReplayFast.packedGroup 6 0xb9e7b48dd3094a3d1a09acb1f0d862eda00bc017134e17f44f58017134204d41ed85dd0832265c2fc891b1f2206dc072841b05ce17fc20f89868bff26841ed85fd13d6177420c89970bf2246c7c881b701ca106c17381351432107e1f884a8883717f44f58419132e17e4493885f0e7a268220cc4190bfa27ac4d0873d135a106c79e8eb5148e4e3220dc017026a03948808989136510662fe89eb0832237448085ff0bf100961ed8272803f0ef49dc40178836107c2f692ad038e27ac39c81352442438c0be896901ca10640e1801710823d942e98995003e00940829333135a4f544e88f4d1305271e17a932f04420c8a4d0c017138d242e28c93748c471e7c7e0461f8b8643ca30cc5190bf1184612982d1058d0dc61e08796802f072400b898284eb0f8c1b840179342005c09a861f0c32184431181c5121609d44d982dd134e27c40748e0b0e06275a4dfc3e5059e3f924d0c1cd083227aa485c017026a007c012890b096926264d380f313ad0dc61b887a485cf0b9c4c4444d881a102c12342e781d6282a00bc823002d04ce395915f1299005e09982e7002e07240e689eb038a269c4f8898313664eec4fe4133880e04ca20ec6c7123104ce6a78017038a009430f825f089a13c40e689eb08120ee41768823134e069c2ee89b3135a27f412583c70b860f843fb884b2709005e4118133089a1d140e482d5002e13c40e689eb0c3e1864308801f083a009437787390d42028c4ee852f052e2b344e5891d137e268448592d4939707344f58acd0bed04ce0998f01139527760e689eb038a28124dfc9fd1f2e200c1e389ac933b09a477b490b838a040a09ac1351215262e2f7852a826b106409a473d87b64c3a272c2dd23b513269b585f8826b132422685fd13d604cc09a873d1eca073c27289cb1f8a147c2f489e313f91cf62fe89eb026a132422684f1026616f44e389cb13ae176c2fb891d1f2e1cf428f913d13e11cf62de844d09e217f44f5813509921ce44fb89c713ae176c2fb891d1f2e14bc2e789dd237227f209ac4c9089a17f439e844d026213c42fe89eb02661be44f889cb13ae147c8bd8eb513a219e47c389211fba1c8c35b86c3135a0f4409a473d839e14bc2e98f648993113427885fd13d604cc30f8619003e009439e89f11396147c4c1871713ae13247b289a7020603ac4c5882313f9262e2ed93b7276a26b41ef82cf04a6428c4df44c98bfa27ac4eb85db09e2132426385d313fa4edc7fd89ac826b113430f8619026a04b44c5473d839217f4297844d8e7a1132112c2cf044926564ca899d0a1e28da4cac50d132944f64fe89d1222f0f0489550f38782336a517c37f2259265e20c8a2f0a0214644cb4ebb8b863aea178c2f111ad278e4f889c713c627441e085d9277d2b362df89dc8a0f141c2868acca0e311b46c94d518702354220cc82508313f9e1fa89489f9f23dc4904fc38896139a6e1c3f11b853c5e1b4876f0f3e258275dc3c1277126e67f290e5000d1eb642483fa8e870f641fe441993ee3c5c20c89e30f5a24744938f9710be3f0c40f89fd078246e448c927d275e27744dc8761137e057c83c8ebb079a1d0c4e84fc38b86207c4fe441988323c5c2f4841b083e16249e981651f0a269a20cc9f71e2e10644438f97103e27f42e191b9123249f44ee89b90ec247ba3d6d39b0bf216f475a84f10f5a4e327d4c36707fd3e2e27a85f69ecb06a49694f4d8b82030c8a585f29e2f20b44e34f01814645ea502c5db0bba281275dc419083e173c2b34eb58b82274250cc1b7244a03a450c4eab87d647b274ec78923dd1d263a485309cfb1dc47e148df86d21dbc1e0891907333f9c4bc839911bd391e27b91169bb70da41ff4dc38e220b1a6d9c6e123ad35be7d891749ad71e0c1e783249aa30bd41f692f49a731db45224d3585de0d943d38c7c948f107420c86eb01ae3ff2522c3c121e5290e1e28fcf220d29062b88e8e947f17442b04a3ba37a1fe251cc4f5095d0e1e1c39270932b14644ca4a3181ca06ca4c5cfd90e2d17fe2ff89f0926f03a41f08936930f261c4cb8933131528be4ce8503147d25f648e8f97220d242e2fe89ea8e7304cc9eb89ca8bfb1ce4226869d0bf91eb620e841922791d0e88d89ac8e7b106c20c865e8e7317f430c86110836106430088270d42197e05184868bfb106420d844d0c021212272c1351a9d113609989ca881f399c77443538bca1622112c3e51bb504ce207841906a604cc22682390cbd04ce2078133047608ac11c83531da23aac11288911f4e3e2c0cd8bc8844b1064207813304723b8411a8e970bfa3c048d081df04c2370c0958016826704cc112874b1dfd08961a984650832103c099873d1c323b84112873905b23ad47a484e527a104ce20c841b1aa20d4c2078461026628ba39fc2bf02091cf620c873d08c2103c091841b1aa228ba39ec01f081e048c1a98419004a041416c87ad004a007c2078123020a0b6477f45fd8e7e17f43a1873d1dfd17f62078131083a17f4263841f12fa16ec230890a8e7f25f41a9840f08c2106433c846502663b843a18a2e8bfb103c098897d08c21cfc2fe497d881e106c20c918f1aa10d4e20d840f06a63aec1128ee886a7106c207835303463c5a1a9c41b12fa3a741a9840e8c5f197483843539dd208e47ae819b033e39f472383531f52)) (q (ReplayFast.packedGroup 6 0x26d41b4923b21b2279c8c08a45232b17144ec81a122c9460678b89df03b632ea094c1d703b607541ba8dd7074a04a286cc5c31adf0f041b48d6f1231282678b8a0913bd3c5e4fc916713e6075c0ed90d9134646fc0e3817d07d60dd44f3835f136a170c78b50d986fa43628b9d007273543662f090d913f1459e4fc81d7070215a44ef81db237e268c2f090d98782459c0b283db251206d241dca25107627b272fc9bb13be27644fc861b0c2618944f987930faa0d9c3d3876d1e65280e2e1927c867317746e54015802a397c4f940159406005430986250fae0ce41c28794867300541be90d9067245cc00a500382d6400a8b9c9a31376277c1c28d35136943663eb8a03002a186c30981d7003a18940ea8385033a06843cc85d10a7615848b98e738bd2433a501ca0306730ce40e1897e94130fac0eb81db03224652501ce731cbe0ce400a836106fa0e140d089f3140643648c08a09136a280c4dd89a31a6a279c4ef85dd07f623744808dcb13b217447cf50d9a1b246060e5897ea2e33e5c8994a0387b60f5c50150d9941227e41fd88d71f2e26d489989e69e0f170c2fa4eaf93b24a3c4fc4ea3836e039409b4e95853e3aa272fc38d002928261de83bf14110ce600a838d002a0e1419c4e0f8fc643641ff4d498b8649da19cc023138627cc00a833906c235244dd89a913ce4d3c50088d51f224c544e94d4d937626d44f389df1a6a28026a4c0150672008c0d0819d021a353c30d81d90c4a076c2f781cf13760fcc2f683b907a635246a687d513be1e9c7834d4d8ba2186c0eb801d03aa433c29d88e922e215826a4c9b50c2618943cc89d90ee23c1219cc37d0029098e3108613230100569838e0f033639cc8b389a913e60efc0cd81d703aa00544dd83d706ce397c8e38d491a9a3a547518dbf0672235413188809ce7008c4e14e6b87f643643f24e5582d639ca707d17d0fda4c1c0eb819b06b626ec6fbcdf71c1e395472f4e0f86763abc7514df79db63abc735402387ce008a6efcdf71c1e0cec6ef44098a3a48aa094c32102be4a42011c40924cd005600a80230252036a933c1d903b645ea91dc9f90ede27ca90fc6eb07a24d9a90ec4cb051928964fc86c11351263604f93069067072c4bf81cd1066270c4c68a0094470d8c1ff498d87b626342eb4a2181d64b22500c1c71345263646a8f91244a274a419c1cb1066263451281cd038e28845008a2323df03ac2f18d06a3db4c7447451bd86fe28f28cec1cd138515a60c285689c1b17a47064db385a636ca8b3c1d703b64cb24a1c8d50b26250a87fd28307fd419e27b90ca9e4f026c0f3823c9a971c4440d4ad18f1e419a567caed15a214045674aed8a2a144c27d8ade951b081c4b74a899e4e1f6c7be4a8595da2a1454486bf151928366a583c9076a283487f4ff38b6616dc2c34d4b87ca3ed48de83e5079228347f9828b064e094c921864323ae352c8b381c5233d352e054828b064e190c40282530d521cbc8ce8d4b146d475e16389d7058146ee0b58a56a343140499e518f8a32140c6054879823221e42fb51858a0645fe2878b8aa2cf12d403a89be941b094c1e483e522ce28348bdcd4f0771459e12991bb22ce18ec0cf91daa2cf0f946a7825300924a7c8afca0513b9456e3138e1d0cca12128acc2c722b6282a8a5c019001e03727d6c16b06ca1e9c1ef8fac9d3b3a744879246a27b057c8b2510d87b64a24951510b8bbe13fc881c44b09dd43f612d93a6a1c71b147e050c99f2624ca85fc63d2051414e0028400a08f21e408c50358bb2372a0c4c5430312162a811c7cd0f8e189a7e2c5dd25453f061e092788be714dc2f990350aa1106e129841a9ecb094c30882d108370b047ec841b051912b621184ac9e9b3e444994f01a17e24ca4b0c76f06d2258213ec27d05120ee277bc6670eb6189a4aad07b0e9e22444aa87b09d5f0cdc1998eae9cab39ac19a8e549daf13dc22f473f813a0254015408780ea1cfa01ac03508e201740434eb58f1e3e7a719c07712113876354866f0c4d016602c802f2791382e26b8e851d3d37ee1e093289b9716fc2fa4cab8a6e17642ba4c998bca412264ac5dd25c930d63a987e90fa930ce7f687d4985f1aac056849a802f005c9664acd802e4e5a524c0172475291e00b9344940f005c5034a37802e49a23bbc0170eed0c4e00b8312830f005c0c34a1b802e286a50cc017243d1e1600b87849417005c9374a05802e3b5a4fec017149127de00b905293e3005c93349eb802e48724f1c0172219277600b90c886a3005c1a849d7802e45fa4e8c01722151c2e00b870a8f87005c3e149cb802e4562382c0170e091b3600b86cc8d0b005c34249b3802e459a3d0c0170f4126b600b90fc934f005c6fd490d802e2432313c0170c4d00ae00b802a89c723a430a849a89c30b6c16244df89be38cc2708f6089bf137c2718e1c934301c48234997808e11024cac85f13130d8c99249878fd21bdc73b85609307260c4c38c2f0d7e30ca4c3c6c50d8232524c1cc99186a1b0c655486f802e4c1c88145fd802e4c1c2fe47398fe24cc22ffc63b0e761bba2fec68b204512ae18288d68803140c20044a78a32232a252c01705260a3c054886e883f0f9c31840d5802e033c06a441b802e191c8bf4419802e4bb490f42e785ce10646e684a31b95106625384ab1e75) (q (ReplayFast.packedGroup 6 0x75e00a89ac83ab0054492412d802a2432045c0150c4d00ae00a802a80cb1f6c4aa402380ca3e3a00ec4090b6a4c7200ac023081a005400e83d112fd00762068d4f1fb610340ea81d9002a0a3405b93670046007430d861303ae0f544c6819d0342068c1c6837d04821cec1f986a11032210423083f1102a0a6c90f88050ad204b408f89bb081a075c0ea8ddf130a022c4cc8f0f1dfa3a6c4c78d88811710340eb81d51d2635d4756808b11260c3a4ccc40d03aa0cec7328e4f1ada39a44c7c03b20ed261620681d71c7a390c19d8e3a8ad3008c00e89990ad226124c6c6b700460074206861b0c26075c0ea823f047a263439d819b19461fb41ad8df71452263c14d8a27068228b200ec40d03aa076400a801d07a20a3490f81cb24a137562f2875093ff170c2ed84fb0839274e3de922093770df44dd463989f6232a206c40d05ca18e24e1d0c910f926be3608dd48c7318e44e149a38a021c0c07988b524b518e620681c305be0b5c31c89af13fe0ff446a8f9113a624cc4d14dd58a02170c6ea4ef79266449c7c88393212927fe1ec83db13fd3b6e2e38fc09da717746e0401d803a46724bfc01d138510364bf840d138525fe4bf801c9d6b17748864eaf87b2397e3b792769cab170c2004dc18a324eda363c5c30d8e441a6d9c3ef0c6525fe14d897e9b3707a42024d4d8ba6203a503c1f1140d0d3e1228045047d0d261a783490771003603080a70019163e402858e9a970bec8974d3988f230b23dcc7b905fa0d62450c2d31fb103d614f80f51142427a4a1c3db261e250c8764d219616441c5804c6187d2094c160821307a231844d681ab268d31861e883e904a6353c4718f64944b17a4512499d933a37021d5c3bd075510262e78408988f174475a4c2f87be400a546c1a9258d292e2378d9a946b0eb49a44a25830a4d524c9c2e31325076e0ed8ef6943f1cb469041898bd6062250ec3f11a95285e2e490b8942b0f3c9e34a118ba64e8a507c63d277927c61d789f0897f12fc6174a098dae4842128c3c304a10cbe46e832e8cdb19d433643ab86c60eaa19ec3bd067928062ef92b493f30f1c8f149f3878e31824f6c63b25b5279e1c48a4a93bf0e1495c49d98bd2001c87e902293930bf43af49b586d243fa4d4c835039d22d61ec85930b2e13b445a89030726480a3d6c7ad0be9267e7a6891a93370f4437590c09327035c76949918b8e0e8a31cc3bf135100d631c80348dff0f6c37f91f6916f0d8c17788b69077176c465483387a236ca3a3c503221d1896216922c8c4306842b0429b8046270c011810d103e1894410918d0c421d1c7ed83bb05360ff446e89010c3227b214dc1d703b60f5c14d89ba8e8f0fcc312c625004710340114625904222a2310c82113cd17f633f8e6a8ad315a42ee85fd0c4226422fec50f0a3228d22b4c5fd142a15a44c845fd8bba18842b48a1d142e287c2fe8a108c43266c4cf898f132617f61b3937323a515a67e280e91fa10d062e18fc086471dcc3b4860884c70f341904129870215a2013c37315190076013801d025226ec4fc832312fe1fb4131809f2061098e1a089d90712098c4da43238bfa279c00e8833071227e409489bb004e0d044ec85c507ae076c0ea92771f821d8419183cd107517f64fc812913760074013834113b217141eb83c107fa2374480862086831e7c1eb83c103aa491c41989b513ce0d8c17785c307f2235445e83410f7a277c2ec816b1346070c465897f104a14644f64027803a04a44dd83d713f20f040ea8027248e20cc4da89e706c6170c4f9876107f2235c46d8f971fba0e8c2fe838d0fea19e43a3869f13da2724512851305be0b34394897f135e1be49dd92211345188620089d28bfb18840eb8625071a45f42fe819b1bed27ce41989e70b8626d44e6c36306530f04907880084c70f5c1b18a42804f27e44ec85c5003a04a44dd83d703b6075401387610eea26d41c48323079a26a441290ed13d9009e4fc89d90b8a04a44dd89f9078220044bc885f141d007609489bb13e60d9c4fc83d7003a4a3c4ec401d865227e44f9812913760f040ea801d035e28049d789e711ae170c7cb8a0312321d848f389b4803b009c09489bb13e60d9c4fc83c10c2618944d1801d0f2a26d491d82ef21b2279c8b2814b062a22e446b93ae803b268c013832913e604a44dd89f903aa057c19387611412279c29d85e906ce27e41eb83c10c36007462385930b8e4ac44e6816522cd009e1948129137627cc1b3861b003a009c31289df0faa1e9c13181951caa268a131c129137627cc1b383290c3618943ea89df0f4e34e40ea81db1cbe057c19083cd2442098c7bf8a2513da1cdc76d4d398c2618943ca89b524763cca194c9f913e604a44dd83c106524ebc46b8f97070a26d491d8a031a990ca60ce8328988f0d9c4fc83d707824ebc75788d722ca3e5c623432993f204a469c89e70b863c5c2e189f31376076c0ea8a090ec21db44ec815f06520f344d4853b13760f5c81290e3139928261e08a09140534e64fc861b0c26007431285e51a7217142e3919513b227343ca815f0a76459e8f690ce9a7304a44dd89f306ce27e41eb8f171a721d845224d39a27a34e44ec4f17825226ec4f989f9078226d448c8a0992f2217c9d7412993f2184c312916713e63c5c4ef81851412268c1ed81290f2a) (ReplayFast.packedGroup 6 0x66c12247e58cfe1f92259c6bf09653e8635f851108be1c9c1c9838f1f4141661f781a90dc60f3412982d323b24f6c92180d90d0a4a7c8ac5031890a19cc91650238dc64a123adcf970fee0e8c3ad8d269be70f041ec83f711ae1fdc87686c1049637cc3adc59b04a10d2e12982d307de06a42f68825143a1c4493583b91fca1d6c1a587d4a0371c0c45a4fdb87b2092c8f091c69fa3170c46e890108022e6a4d7c3c7135d30ce9218c329a2b140c68a4fc79f8e2eca7e7c3c5277d35d66ba88009d6b0f0475a4fc792322d2a689c5e31a2522b610388ad01ca42c268ac5191a2938f680d83b89adb1d8493e4a298d9a28a23fec5e30e0603cc49987fd20cd31fe0098546949b094c99990a30df203948334a0da16a401c6e549fb8a024eda4fac3e10a0203cc9da49ef92363c1a4f5d0071f1527a641e81ce93c30b3c1c18a0c84eb059413a49db8862454a4eac43522a5271633989c48c0f2634303432d865a08646fb49cf9356022a4e2c751010626f603b8968936f1f043db808a93630fb43e4881a935715048f549a58bc603cc87f49818fa228724aec17f1c19244604d8c25012600aa447c51f268107062f586130381220e7e388b690f714ec216931d090e05740ab84530056035424b895290b710b44f547af8b561352215cfcf08551b7e4b48c6100ee02c43d0810487330f042e1839914050b2617482c88c230da448546078c2628ca302c5db147110561f987d1256d104e50e8840872b293488d400b8a761e0443d87aa80130e544e2800b072a27143028c7f13d200244d285dd20450e5663f89e9001226941ca89ef1ada17748184395801226941ed8c7f13d21774209841513aa454428089811c7a17e442d89b11236249c07283f12056217c273873d0df218444d5400993aa002463f89e90a06181a004c00913c231fc4f485f9123640ac1ca84168aeb0f049d7441787e6038a1cac0e513aa104c20a816d8bb613a2004c16d138a00240e289a48013069c0b689c5001231fc4f485d9082e105482c87f7001505b663f89e90bb215d444789bd00120fb481189fb07b6105c20982730bea0e540b2891b06c2404c87b879f02d915d62ba89a48c0f070c4c04575801231fc4f4906d13f60fcc2ec841708260e542fa83611236404c87b85750f3e059419b89bd02db20743d289f506d226da004c009130231fc4f4841708261b7c87b891110be1ebc303816d13891b7e63f89e90b8627ec83b86df103a27d236fc607138a00244c08c7f13d2170c4fd85bf13b61e9c4de8a15136e0da436f87af8386269236fcc7f13d2181c4e285c10b7e27bc4ed89cf0b8627ec7ed917511ba24047e885f88c0f00240e48980801300244e2860598fe27a42e1800b904627ea004cc7f13d2104c20b86df202643dc2ec857520ee27bc30c892710be05b42df89db0b8627ec303800b001218144858337137a28544db816f06d2220c4ae87aea0ef31fc4f485c31adb207c4fd46df98fe27a42e189fb0b7e276c2e089cf11aa246c30c89ef0dbe20c492989f51bb626da0b6cc7f13d216fc4ed85c1139e170c4fd8fdb0bb2223c1ed89bd142a26dc0b689f50f023f546b6506d8bb21fdc20b841520d9408e3fb9022a0db0f0482c839d19b540c60d38415082e1fdc2e188cf123a3c1a811c417082a069c82c4fdb877a0efc4db8e9b13550e5620b84150bea3f6c48d8397072a1692801c5c322e624622aec6eb1faa15748344fdb882e10543d6839d073e41627e8c50113a93e3e38893329ecb011c87a4e3d87c238f2799c49501153c5e91786a09e1f179477a4edb8ad200ac21c85609d371e3c7ea436d86da15d23ecc7d90ae53a4e22b89090c16003c2214e698886285a727c6731859390e220843f001e41b271ec0f310b538ee36a898c9c3b06443e88a329bbf0bd495d4c7f838e31fa6ecc2f506ea32ea63fcc7f134936261b3928e9aeb1d8440186b724c531fe4108c7e90b7104c20a85e310b606da00ac2d1002935b698789aa9a570f048ba4c7f93f631fc1e081cb1a5626047ca80eb13a934ae2f189d49a531f442c64d218142069268fc4970ad1329e3b685c51bb246e2447c417082605ac2ba8911111e47da1b7c7a707be05ac1b74c7f839a2712630c5eb219d2f465e880ed01d2302a5e8cc6901d62f4256dc67313412b3617081e90d22091a45ac0ed07b2140c2ed88b5119610041c991211235213642684ec958f1e840e04a4780862b1a516cadb09ea2b8a514c253074e0bec14788a1009600aa513cd2115e9286e1f491389433173c3c085ab0abe4bbc505c53d13f31b4c04549eb8d32147424648e191c2329c68f87751a55278e16690a293b31b8c7fd49d187b2232a43bc0c3049621dc4fc49cb87e20b447f249bb8a023aea4d9c6bf1db526b633393ca802b00546304999802a276239fc0150e7d263e00a8e1c931b00548114985802a456a252c0150949035600a80d48833005420c497f802a31fa00bc015002d255600a8acc924b0054523490d802a34a23bbc0150eed0c4e00a8312830f00540c34893802a286a336c0150cd91f0e00a8a188f0b00543c247a1802a282a385c01513d51c1600a89e286a300541a846cd802a2742342c0150e15189e00a87c28c3700548c44613802a272a2b4c0150e09103600a86cc861f0054342429b802a26ca0ecc0150f41)))) (q (q (ReplayFast.packedGroup 6 0x296c27d8a5e99232a8427d8aa48f8b17bc81980310f8a1eec52a8a4f14d2297c1de83690bb61eb41eb8a57153b064494247c580621eec52a8a4f14be176c2fb892710be288c52b87c51d4e2a7464849818bd22602646cb4116f22ddc6468b6c99fb3e4c9ce4c8da266401c72a4c4d8b862de2419c5bf16dd00c62f78031039d1f060748c5880cf162c2c38183208100c603380308c9f1f049334031a19a00c2319c5b5267d169e1e883ef0c6620cc4508c7301c500c6018881f0b4e1bdc01885ef189a320c3278f6c989b169c37b80310bde3134327c52b02fe105c9548e4f0dc61d2c3a2873519fa2824262898d03d2193a626c17f006232342d3817f006206a4368841707e64aa49428e4f1a821e7c67785a90b6a313426c84d304ee111431f881120c132361f782d301c6393c91585b50b1a094c36887110d6a32344c652858fa24aa2866c503212f14545be4cfda54a0a422d3c8250061019e29d8e4f082d00c62f78aed19fa14c40bf81af035215ac743884107e6105c95483d11c9e1f1c3e687d10af616a48b98cef1ea6203c940806720fe07542d380309c9f05fc2f589571c9e16226d9c6410d4123c647883fe99ef094c6d94aed8a062bb428c8cf699fb1ef420b9221212e32460dd858c991b0b84348874c98f72eb448c8baa98e7012c7084c519bc24a12626d35718a214542fc891d123e249c7cb885910be31cc6268b53219a2f02626c3c110fa42d48838c4c98e72eb493e887d18f631ca628c8f11f7231441fd88d71f2e2e2493e8c8d19fa441c64852db8a1e120a969c43509114a169428ae6a59b0f649ce52c994aa1dc453452c7878229aa95fc1ab2621131e2a0926e82e3131c2dd403191e23c640d081a31c92368409d803102e2022295dc7bd255148ee91d80d100552b7e56f850109ea2b5a56fcadf0a1a2b528fdc38523f54ae62ee85db14e94ade75e83331e312ace558842315654ad612b8292811b094c04652ad87b64e7292cd28113191cde39b92209ba3177492c4c6581d203ac632410f9ba236a40878e2ca55316348a1d221212e25a2752c2ff225d33ce35792be98271f1c3e69173124a47949404be197c2304a672c193031600aa644c1e505c23e32643cc6d01d62f5263dc91907821db49d78c7a8c270a4c148825503e607c40458613134e07042a091429907320c6438cf30eea3392641cea519121db464152a38a32143c66c46d18da21b744c692918e5e48826efd019153b215c094437786ee377a4f5cab3156e2a7455a89eb220d4a263b789cca0df16a4837528595de1dd455552838d6a022a93cc4f524b529de53b8a7314f646e453e51e587664792938c1791ea949be37486d7011548ee91d802aa46b170c2df8ae8a0e3094c166828ca08f1e0c7ea4f35a08e17e26d1c76d0aa1340628c85030a1e3402525cda3149641c479a4ac787de2b1a3d5c5410b1512e651992350f5509e625c82791ab549a68ae8a08a4cf14ec3bb89b724a310dc9b8523b934e258a91ac6e70daa26da915c857212e3f9290fc5eb01fa487c3d0475f8a821d7a90fc543215544fe1c282cd03ca024c89f442b981a10ac60051ed830647b2450c6e1114110ae2158400a423140c2878cd29a07140c2878d02a41f0d8c194c7750651439e29d85cf21cd2f863ba876d17c13f4616982530bd20fc43888a1d0f8e1f347e852038e2240e28f6c179005547ae4d383b8a3c7176c27a8846a3c3143c2ed9167084e211a8cec1c516bd462668a882316bd443e103837d2699434e28d842d090d347e3b887e696bf34544108b5e803b4a14204801d2706347a860c5030bf118ce7ea88330c96094c0d483ef0c66434c3ab868520a728240454b5f96be207c68a4b5f96be2eba5d9c1a10fe92d7e5d890531a2a298c5b89189163a0efc5af8b030bba43047ca4b5f877e20745af88dd120218625afcbb307fe4ebc8878e5d16bd46265318b7120a634548c485bf171e2e943758fd5232b48148ea812ca313094c1e88b9b27621004581892710be0ffc40e8bb3221e0d9c9008b5ea0a7414c5d8518180060ab2829cb7114c6414c59a4fb7877e3eda3dac7b50f8545f63818e90971f17045c751738dce1b5404546bb8cfa1aec39551678bb603b48adc70320cd45664938995877a265268acd1517693f1e33f82ac9a2b34540e68fc6a173452c6ff50b1887215927e3cd1514c6071c5b883c117363edc5814d159a2a0fd47e34d15975e34540e74fd18d9a44dc4504d1596e242e45318d1521620f5c7e8512192021002488c69105b224448b54fd1904a3f445af83ff1cba443e5a583691765345685c8b711a2a0f5c4208b5f145f05f43df8a2e9a2b298c68a83c10b86232c2ed8b9aa1732ebc7e38a63217242c287bd2a9246942e61ec8b34a1630f047e883fca0a7406c5cd4fc7a0a62dc44168baf1f8e298c0e290b12171438e89485ba9f8f20a453181c513c234542e18b0325d63f1a860c0eb173542e65d88dc11639001620080052629414e5b881c5175e298c59a85c31736414c58150b18bba2c0a829d0531f8942560be8d50890717742418fc4a0ef146c9314c7f90862242006cc7f08890026004800c8647002419142ad80120ab2429c00910a5210e004884292270024489492b801224aa304c0090c1124a60048928844700241114fa181da1c0c7d0506d9cea) (ReplayFast.packedGroup 6 0x22aa0d9c5ef039e06cc46fc53b001622ae0bf895718c21f168b480a3215d19566028c0f23723032327c6690b19153e20b845f8f7a48841f981a9079a05fc95d858d255619bc082939f1f7a02a48f2893d06ef0c6470f41b38bde06cc0e7430f9faa1e343be890283670c3c0d9800b0bd60ddc82c8825103e4c24200891d124e3e5c42f864f167a22d41ff86f90d7215421bbc30f001617bc22f837707de094c0d483cd082e023494f80ff01fa1e8450380d9052a1bac42043778016117c18781b30a06411c9848401124221d41bb445f8366176c005845f0a9e1f146e5892710be19541ff47c59752406c599465586c20d9c20a8b2920362d8a2a7cbbd20362cea22fc30f0366176c281800b208e4c2422f8400861f17bc0e7830f03664d5c200800b079a06a42a7865504a60fbc8ec82d324861a1416387638da2379232ac1b326ae1004187854f0016105c3688d411c224442327c87d24fa2cec3b68b328aa32f041b38b668a9f002c493885f0a9e17bc281841701fe2a3407e8a0707de4a7c3d080e504a6056c420892710be248443a83cd07fe045c1b080b72585153e00583cd07fe0d842a7920107d643dc753454f8aa2406c2a74551977a0d9c5b1430f8bde073c0d99357104a100449088750a06002c187837787de219c1c4817f01c61e84072815b25f60692187c401124e217c48d902b0bb620743de841706ee4884072901b0df20c4459741b38bde073c18781b3123a3e5c0058b99174246e45d1881f17422e7c485836106ce10545ad454f96760d9c594430f8366002c18790472612002c823892710be24747cb83cd174621f41d18b310d6e12e60f2840486ef2efc43e8b38861f17bc0e7882500160ddc5c58b9f16b60f5c4d99060836706cc2df8b98836706cc1878b988673174c492430f86722bfa0d9c30f0366002c2fc851917322e845cf9059103e2cc45d183d906271db493b430fa2fe17e20d9c00b03664c248239356836717bc0e7800b036641841bb87bd16b60f5c1c492770ec228f20d9d0970bf100c6504898c8017002c52c85ef0062073a0c8c5db092213d4274403183220c4c01881b3001612e4534854f14d60c3c493885f1446387452b430f8bb61eec7c38f8b14ce0c3c52e454f8bb61eec48c88df12ee052c480931f0a9d12e60c883130bb600c40d9853b00161eec25c916114d6295c4e68a230ec2237446089010a9f3e2c52e43138016297a0d9c00b14be176c0c881b314d229841b493731b9506ce0c8800b14be29843dd881d104a29ac5339107200e3e1a0c8c00b14a905b62808aa88017002c0c8816d16da176c2818af901d606cc646854f0a76165c2e08b6b0bd20c4c77a858702ca11248d541b381d6176c2a8891b1f2206cc0b28e0c8aa3100472a85c116f222ac5b5416d8352002c0188c77032215443278c8d0a7617ac2e885bb091e176c281881f02da255c5ba900d062624848e98b6a8c9f176c25c8b790c9e39541e2891d1f2e20043b088c116d64efc4128b748aa3002c5b64191801606445b685db0a062dbc57c85bf01d6153e2008dd1267a246c1ef81650bd240ac3e28b5483233e4c0058c7716da176c281803116de2ddc64685bf108e246c48e891f2056241442c85eb08c2105c072854f16aa06443e2454f8ee227041b287630fc61f9c3cf86552442207c37c8b7509da0c4433e85a30926244c2a8854f11d6053c2144f93801631dc5b68b6f0b7e100448e8f97220e31ee40e8b7898ef002c5a0440981ca499c630416d8a76105c072816d08924f4a005c00b0812140c28c8ba1168e2e7c6ed88d71f2e44cc40f8ba2881317bc20481ce92071f0c4cc47c58fa21f1435c440998f614ec7c98c770bb617ac0d484171c3a039420485d10b76123c9e9895708920c4c2748903201a217c4908a23080217045ac44098bde105c072803118f6387429d8f9318ee176c005903310821b449e9844909d2123c2cb849108122e545cb928916b140ce481900d10be24845118e5516cd31ee00585eb18ee3e4c63d881f082e03942f58c7b23ea16fc200892710be288c942901b07fe0d841b48b6520662cea952c7d106b54a166ed8bbca3eb0f445d58ba906d2406c6a283ff166602dc46e890108024d5c37591f498f74c24200891d123e249c7cb885910be31ec8838bc106d24e743b887e307b2242c3cf8b3d143a2efa933c44902d93e4e63b800b16a23e4c5a9926724d3207c5a75267a036242c593836106ce2cfc819c17f0fa244b27c9c5db0782395450689271692217c29d93af12ae1f4459f4c7780162e845a38c7717460da4485881f173d31de2e188bb1231002e00585190a0620945cf400b8bde002c0e744b987a205fc25c400b8062002c40e864f8b7a17ac0d49309262614ec46092690c9e31dc3bb400b806240cc00584010bb6117e48d902b1f25002e2f581a908be16f42e185c10b7e2e8c5c5800b1731117e22f9061903a2e8a22fc5eb03520ef43de882524422e7c37c845f171641845cc853b1182173c2c392690f0a11444ac50618eea27346a48b5b07b228bc59850338bde40cc0e74f939f26105a819c5eb035240cc2de85c30b8216fc5a98b451692002e1e8800aa0672d1c40e8401124e217c48d902b0bb62d4c43e8b2707de038c7c9c0e502fe1ef491087c58b1a1be422484ee806300c452c80310f8a)) (q (ReplayFast.packedGroup 6 0x3fc42c345338bde14ac5e68533159a002c2268443027e14ec20382dd0796356c702859f2296037439d802104aa32241dc8c8f10aa424c67a8586889b0b7400781e7089a1a1c11e453380162f3416e893d0bde14cc6828d5a9fa348bc6d9413f9fa23fec09f8cbb830a026c65d413f9ff63f4409f800b080e2f3416e90330a3a19c62f486b90fa219c40c58e388ce3079c15486711f7940ce7fd8fd1027e002c2038bcd05ba17bc0c285310dc61d1439a8acd055209145048e39041e3e4a7fdd03301463fea819cfd1027e002c2038bcd1ff61474411800b05ba24f41e585ef25aa48c43094ea785ba003c0f38ea69ff7002c416813f0bde14c27e8c13f001617bc416852e9f7f0ecc12b83591f271f2c04549c98a822722753c44d047a1a342504e3986b60d6417d820d24751a8e2f4840705ba0f2c226824523b607a43b5803104223fcc3514d4b8c0638e22cfd14b05ba09142cf8617094134168a582dd1d4e185c2cf86670cca107a2cfc40705ba0f2c2cf844d23b6381406e827b0042341209fc00b105a04fa65dc0931a95184e15480d123da06947fd90c703ca476c8c390bb0c0642fc2c6413f8016101c5e682dd07963e4c7df8fd101b2034405191ed0c2604fc229820d00fd04fe30980a301a203648f681a5247604fc65d46138146034406c91ed034a3fec22992ab218e121c309881103ca48cc50481d521753fee06c923b11be08f413d862c9fa33e4c00582dd0146356a7dfcd0100160b747794f9380160b745768ef29d4f12846d94e399b6619a41224d4b833e352c91d49c98f9627226d9c2451b6608f2710c9870ac538762a189a70d9101e62f4876b0c0601e2639cffb18e60a3a351c6a30b2129260748a489c2f008400991df038137961dc86c9191e162a677c5030a322e7a667c5b70d45323683e858698ef079c11f4279838a002a0b8c28d052209e40b84c6d8c164142606c5b70d912f36205800a8837094c838841b12c6079c9ca802a95a30f9412983cb1ff6191c9e686ec949303ac636462d835618b249ec8290015237e3018e210b19191e149864705191d8e9ca926e8da3094c6ff828d0526191c37686a922711b2667783b88d47150467792810115169e30187ed0cd638e42c6450781da03a4606445f878a2de2187c453091506ce3b68b76813b03cc6e8400b801602740d991d90bd22874018830e836706cc00585ef08be1f04420445f836625744a4430f85a6094c1e68fd10ec6370a0f1c5eb02fe2b1a0d9c09d04a6002c1e685e9036647641698a1d1fa2370c0188762836706cc04e85ef1082002c18782530bde073c8c6841718c20b346f241b38016027481c92290f860f342f7892308bd027604e8a590366002c2f7850703c6073c37184170b4e292401841e3813a1a8c0d985070dc6002c6ec83cd0bde073c20b821911be2044018862903e6387c67681e28d47140c28a8cce83c71b8c24e8719060609840f1874b230d078e7b48e9f1ed6368435186c90066078a283c1b30bde002c0e785070da20b8449e499f820e48ea403c99f1f0d1f062e88ad086ef140c28c8ce286330c643e08bf2863303ac0768bcc836717bc0e7918d001606cc420841706323f543c6803106ed0c662f781b300160c642f7800b039e105c8c6884106ee393c3e387cd0b52201c8b98257124906ce00585ef036531862f486d50dce28144c68006982716a48f9418b8326062c91d4ab394be294c4998a4e9553057c98f4a3d87ae0f64548454f89321602159c77f0d9902762f781cf0a9e0fbc0058253079a05fc43385eb158e07c404e80d9231a490c14a926f0f9a0fbc071825300160f340bf88670bd62b1c0f8828d056648822d3c17f20de3d54371851d255613642d38867079a038c91d83af1f7d153e2f7800b013a073c20b8a3d0a9d2a3612b86ce949314741e681f3085e1a3c70f8ced091928f646f86d1079a00c40f98e1f19da0e1456648df8da205fc954906f1eaa4aac28e84d90b4f0344082454f8bde002c04e81cf0366105c8c683770f8e1f3493788411022282419c437787e605fc9548377108106ce2a781ce813b02742f788de813b17bc0e7817f0016219c2f5918d079a28f404e81b304a647641f78ac70b4e490c3c9871a93170f348ff4507801617bc43381cf082e48846a08e110e1a141a0d9c09d001647ec0d9493da31a073c1e6841707e61f1c3e68d411bca385c1d981f3149106ce4c5809d001647ec0d946138ce6199c24545078da20fcc2f583cd24421cdc3848612836702742f781cf0366105c3688d41088238441738a5c813b28f42f781b30a5e141c56f800b0bde073c0bf88670bd62b1c0ad83ef01c60f348c6825324862104403809d034a0d849ba480782fe393c95485a90b6a20443e691730d6a2492283ca3d0bde002c2838319839e05fc43385eb231a0f3442083f3082e0e141bb87c70f9a45cc6a08e11127a201c3c68c1314920c648a2493d9a820f349bd85a90b12114c70f89a7062e24f21bbc17f079a4884837858d255619bc7de939f06ee4dea283c5ef039e05fc0d9800b0a0e3a1c2fc89271bb2086442f8a6123f24ce495b8ab31e7528f62f7800b08bf0e2491481cf231a207441287bd082e1754910845f0f861c4c90f815b257900c64088030940f1e4492849138a76161c03d8ef491bf237c0e748ab8a76) (q (ReplayFast.packedGroup 6 0x175256fc0c315e12b462ed8a290e06246c815842a959f40ac7c881a70922139c22485870b1a14d40b285a5073e06d2560c6dd24712af677c8e951c0d1ace359849a83eb075c8b982930522095c4d381f501152ace0618b188d671acc1dc4a3f8bb628a217ed21105f912ce2e384b2945317047c545f38bb217ca215c4f5085527ee5768ace863b340456f4317863a0c5a4f6c3e9221d27ae1e6910493c7057485849d98bb627ea22fc3bd08bd22861e888a0938f002c8c449bf84a6278a4c2c7eb217d009e1f48026865f0efc19745f38b7e17ca49ec6a91309237e1ed92b08ed70dcc4e341538076054a368c0f322ed1b3605a802a8d930f045cb46c596ea14045b646b98d72336427a8ce28d7314042868cd28d471afc1d146718b822cba299c3d90a65184e35f8340818f21ac063409d87c202722eac4af22361b142ce90a88b3f47041fd45338d8a0d0225ac3d9261d102e06191ae880f4e245bc439587820e521f2d1b9200e478a1bdc1d71f910bf656084f51585089691487870115042624c938080df4ba422f879c80d7094c17e400b801620b4005806f02120dec0c2806b044a0aa62f486b90fa228a2035c06b001601bc08489e1038a208c51292b915be0aa216ed1ed00ee1622084c00b00de0b3c08482251a9e002c0e2845901ca01ac3dd85e900de27841f2825307961b240468c8f0b1605945338a4f2342297a084c00b00de0b3c1e581090423353c0464109801601bc4f0882300d6071495c882915be1eec2fb891d1f2e0b7408485e90422039422c933d191e4aca108c00b00de278441185ef081601ac0e292b910522b7c3dd85f7123a3e5c16e81090a5e17a416784b515a2204482f8ef5212605942cf93df11922aea084c06b15be1eec005806f07ca0b3c12983cb0bde175410883df1ba2039425a8ad10212353c1f1c6c90a950b7653d8a6f226629f213cc6690b0d084691a89eb157907a63ee8f7880df002c416806e83172a640798ae082e32a644998ae0827f323c8f5406f80164a6413c806f197609e4037818b001501be03780a304f201bc0058171080e102c30182dd079617a491b876b0d46084434b8221027e1b320b8c27900de002c16e840b252e08f412281e90d1a101c20582dd0796208c018841f02e23ef4299861280df09e4005806f1976062e16e837907c619c2037c18b00de002c2038bcd0316180c13c82dd00d620a42f48823043248dc3b586a304221a844f6844d0a66293c52d85dd14ce144c154ca5514d61b1c530418b84f2002c16e82a906f232ec11e824503d2079c4d6818b06b50aa60058279179a237c20382dd079617a4154860b245e1f3411f8c77083e07943378ff30126387449e42a990520b741e589bf047e1a8437482a9051e0ecc36849bf8bd2101c1e581e903ca00c46678067083d237e0058407179a0b742f4824510523f4209fc13f0e2d01be037819b11bd09e60358adf04f24ae43dd85f712363e44559493d8bd2161c2c4898d030646440a19258901738240898d808e47283c24446d18336067c049912f2475141e2838c6b01d62f4a215c5db219504fe12b8d0c80f3065c0cd805523d901ae005807904a60b3c1f281c5027e10ac4ec9137027e002c03c842b13b20b3c1298225038a0f9415f87331bfe01ac1c582448857002c03c813f044a07141678253079610ac4df80751bfe191c366c031083d10ae0058079027e08940e284591022208c2f482bf0df2039416782530796248c1c587c30a82162c0c18fef10ba12944a886b719de05940cd911d261217e499e89211fba1c8c58342fd84260bf48bd43a1a3da0692112c3cb059e0f9425a822504a60e84129892304121f0c9ca923a827f002c03c81c507ca0b3c12983cb1a9e10ac1bd818511c604fc49e880b22e61b343e88fdf0da124f603c842b00160b3c12990a28b2317a440885908857002c03c82cf1a9e27840e28253079620b4411808d0856202c85c84590c8e4294180442b8016208c9898079059e353c1e5808d105a17a420589e104a60f9436481c5127a17bc25a8ad10a5e34044088109016e152c2ea8ef502ca05e40cb90930aca167c2108e6d0856381c07593df198904fe10a813e90170b3c12983cb18e51b5640586d5215528a615f835a85fb0bf410a8a288fa71dc460a473b830a34a223fc53b147d113631d9342861f1144333858c82e33ef40b8427b8bd21ae203cc00b253201e209fc7d306b501e603c813f0bd2028c0cd8ef5215e433a0b8d2b50e2d01b60368071219d01e609f800b080e2f3416e83cb04f601e433886e3159a0aa40c58e390f961f4c7df808b052628240688733034a45bc2b44079827e09ec2e7853b179a002c16e893d0bde01e441c8acd089a05c43a2824523b6180c18784c501a247b42af8e7b0b190c3e00582dd25a905c60058bcd0bde24f409f827b00f2113416e8d5b01a247b40d2856902e21a741874171a19a3bca03cc53b080e0b741e585331ab6353c29888c1085a4c7418d928100f204b4228868d091101e66a78d5b0bd201e40b8824503ca11fc50785868a670b7406c80d123da06942b48e7308a6352a13dc13f144a04fc0058bcd127a17bc299882d1d4e101c16e83cb0a5e356c70288230a7617a403c8245047a1a5c0f2827b07723c6c2cf90cf1dea3fc484e85648b3f14ec0cb81430aca) (ReplayFast.packedGroup 6 0x1efc1c081ff82ee07fa0a8cb4d02a200e45dd415183860ba416f82d7077a405c1fe88d71892212c58f8b3702a22eda425c84b163e37cc59b484b877a212a44dc4d7113610dc7994c758026003c0ca47778eee46f260cd2210fda210251dc3d30771272e9c88da0934b0144221479ba03e31bc3cd484b98ea30644258d168af306842bc862090df034c9114355875e0ecc1be8354842f0ebc1ba818510ce4d7c7df8217134d1b8617186e11912027c1c289cb14751a6e045886f1f5d00e601c81c916e500e60e1881d19761a6c01c83d101ae1bac8288b0523ba2e744d28b369977070c01c8b05173a207c09283db176e3bdc59b469b87ea1a6a63ec0f722ad319e17d815721b900e640f803889e72e445ce84f3170526ae06a877c933314ec2a54039839200e45b949038a762f3c2f4899912061f1c3bd83f692df147c93148b782ca0da446f4039976e00e458f48179d4e04b23c6c4fd220508562e98375042a4dec6308026842b0fc43c682148eb7147c2169152802f17b436986e518c2005c3e1880520a900e601c875a8efb135c26c8439092e00aa1fbc8c100cd00e640b83f5007231f41fb833986721b4c3728903131a1df44d543398ba64dec90283390f1a1c544cc43f7a4ca0fda421c167021a210a1fbc3db07ea25bc40e8cc707ee23547c885e916c22ee45ce8b4d0bc606d40db816501de22dc5d3853b1dea1f1c4818bcf8f16494245bc16713ca0f6c1fb88d7117204343b888b7029e210e42182d7013e36024b7c185179d08563be8d310f8625bc87e821503b12f3e1be8cba902f06bc5e78c668acf28442e987130e2a20443e1812d0a7a380c40b8d4d0ace0ed48d84bcf87ea00e463e8bcf06c2027c10382d725da091411e86410f8643f43858a1a9977027c10382d7225a091411e86411a612f3e5e783db24ca0fdc95783db24ca0fdc46a8f911a26039465d4d13a416344c0db4cbb997631f2698c81121fa1c2a65dc165096131f659b93031739319e40e8c7c98c31b4c372870a979f17845d74a318cfe13f439549eb849612d469892dc895b142425649dd877e41624e5d1db04ae1df4437484ba1922f3a0fdc8b9109609240fd4925875a23461d982f923ad1d6e0e18b048d37207c01c467b85d2027c34d45ad87820d8c3ad908a807300e45c844b185ae19ea0aac385096205544f541f5841a083c1be82df07a2079417a87f906421df40aa81f483e70f44129828f1fb20fc494f81f313ba1c543898a050b5a2492351c2d1040e30944df837d0d451ee61f68c66811f023c01541ef87021efc7ef809f05ae3b541038c25047a27b450d80f703de00aa351c0f901ee3c9c01541fb87a207ea258c2d104a6272a1acc509096104f61119182826b05540ad802a80732dcc09a81c3021a00e2078c7bf07e20b4412987b906b21f0c1d382fb197500e66248b05176e2eec4f2906b173a0f6c92e86bf0d46098424884f70bc623444b689751f2223dc0da81b71c8e43a409e80ef01e200e209ac13516e5272e89f837a824b0b4412983f107a2005408f81251fb2191c47191730f8608544e5494b85be3e2a33dc37d1db104d65ce81c3160a2edc3fe8b3707e2178c27b849107b620745dc813507a2094c33d8b6118fa0d9c6308b4d181a0ef451188df11aa05947c8902b036e039435dd1010df23fec2c8467b903a2ee41ed8f8d002a2d340728609877a0da47d1413583862c145db87fd166e0fc42f184f707b6279409a8b1f261e235446b88db1f2222f48058fdd036e06d439587270d76039407780f10cf219ec37c86fb013e0b5c163916b04922d844a5827106ce059c2f480c51462214c1798608a0d72c145db8bbb163e0f6c92e90ec91cb26344d5484382d2210c4724c7d960a2ebc5dc8b610bc20d9c0b587a718fa0e4446f494b960a2ebc58f8b6112961cf25e7d17507f60f645e74f8b9f160bd412b90d49b4714dc6d1506183e200aa2efc5df227512ce1e084b3215a44aa82cd11f1a62194a7e1c5df092213cc7e1488d8b92158a197c93301e6223419744ab87b20d8c17784ab0ca541461688fd8a0671c2c40d500785ae428a7fdc44909cd3fce1e886e70c7a203a7f5c4430022003c2714fd187a21b9c6cd4ea7891a19a4243444f8cf619fc2274d2b90be34aa735c3cd1d4d09461de8e6b0fc61c84128437986f20f9a6ebc3731bad3f261e88fc883f70a3c0fd880e9f930bd49408f8a87cf0f9c16a88ac83df07bc3e14bd389ea2f4a7ddc2d107e24a7c12983cd1b86437c07b8d4f03ae45e451b409d89ea02727c6cfbb05a2353a7c5c2f507da0dcc3fc81d90f9e083c4b74ded84b237b277cc3b307520c92753c1e520e129361668a4c9d2b13d45984409881225a2736c501171538e68b8891c9c3b4dcc7c34e07877e0ef45404e058bb645645144a3586ce242a518c00721ca0b12387c2d90e1e3faa1abc207225a0d5c0b28a31146937b61f48dec9bff176c6074d4b8a1a17e2421c84310c534a607b80c781f200aa01cc0391086031a4adc95b2145002606280089a1b0f045854d058e7a2c3a67aca2315ed31861f882d1253e353c1f882d104a631848358f8d01a607cc8af4cd9947e2bfa667c3bf15e132ee0eb864698ef1c0c4d74c73a57e00aa469c5c11202234c8924bd38a1a2e7a45dc51911764f125e6c5db15db0f1c50645d58b82)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2534393421983fa057c5bb8789070d07f620a8b5f03fa17641e6849304320b845578ac915862b143d385010e0614dc423891b1242404c7ee857308962afc1c281e501464a8412142e18fae17bc42085d916ea2dbc5b68cef16aa03b48f08703108e1e9c4268b6b123631a445989651faa0a943b0833325cd07f65bb841516be425452c881d19ce17645ba89c116de2db46778b5516f203b438183dd0be2213448d89771166253481582a525960a9c393872909de442c0fe83930c56195c40089310ece24aa159c32d07520f34249821909920fcc2f6815f070a0b840f292a71316479c91782b28993209440f841516be2ddc41985d914b22dbc5b68b790a6e1db4281849f0be22dac48e86e3120a47141c2814b13150ea60e2832d07523aac1e7849314b22db40768ed4892706a417a837502fa1a6c7f6420d841a04121d4c32d082a2094249815f16be176452c8b1316ee2db440f850301da2de42fc88770b860f1c8a6891b123a248405b902b20263e5c479938f10061d8435b91f111122da421083a88927207c5e644158016071476d84151e4e105a227c5010e06176c6e5891b124222c48158fdd22b613bc26482a50e5213b4034867d0cfe113c249866311de0f74466917d0d953c9e0728ed49db73b6c0e2841701ca05fc433800b0bda06a440f8d41179a1b7c4a882fd10ef29645bc8b1310ee2daa76dc00b038a209440e8eaa9dab2dd45b68b1316aa1c0c28085db07ba45f442688b2979b2f345bc4eab9d562de25e6cb6d16262ddc5e68b6e9d572dd45b68c77162539b60f693189a630f1c45d90b51751340e28180ed09d932765358a5114be31dc53349af94be29ac53389af14a131a628180ed25e130c65b684fb16d123e695b8e86909b240447c884c95b335d45b74a8f94ce29ac9e28a509407176c27d85f094033e5c6ba432d83860cb2303c439086e181a497c36718f120ee38b866f0b0d1f6606b86e3202a264a0acceef02b20514812470597a639b2313cba90a022e6230fd31325d20f645cb8ba309eb13d441d45a383ca264a20ac373082911de31388dc87d709544b1432d87d60cb459343a98896280423b85a30fb10cb619683eb14a50cb61f5832d07522cec40f861f079e4dd41b0836716520bd4900817d0d3743c481d89688c3f14642818c6887530fac1968b3b0752271c2ec83cd167a0f045068f07123a249c7cb885f14064ebc3b08b3320f22ca21d4d2e9167a170c5868b31125e140c2ed8e5513b22cbc4658a0d123a2ce41eb8b331f2e2ca40af8a0305ea0dd48df8eab0ec20c948f387c9075207b410d821f0d9e1a6a1f5c3eb14aa187c1f587048f3b140c64e4705968e406c934461f87d629541f583f50c3e271c3ce874311ba240438287df8b862d4a382c401168d187e2ec83d90c3e2d4a1f5c3eb0e0a0cb43ef83d90816176c52f48b58bb614044e847df94d20fd40058b5f0bb21eec2fa892710be06a41ff836707e63f2452b440b8f76336c1df8a5087d7102c382832d0352207c3ef8cef26ea0d9c45a83eb1f9122d65b1901b16b51f7e5d0901b1779102e382832d0fbe22d430c8a15230a4dd42fc836712422d6c5ac8b1110ea102a45ac3d907ea4d646818a87116a232c3e08ed4950f17045ca47df8e0a0cb454387df0c33207c30c85bf151d186630c8b2120362c6230cc3d9077e12d466d88dd0bb6240430c8b9e951f2ea480d8b988fbf0f3c1fa85ef142a1e3c92992cf25c61adc4fd85310bf24dd41758efb12420d9c3ef8fdd0e562d8a543c3cf26b21d0c46e8901116a1e3c96792e313f617e245ad35911561d0c46e890108022e82455c5bf175514ce5778a8b0a662b62382c32d0e0a29ac1e087bb07ea0f641fe88dd120229a4189939b16be22ac530470587b20cb454389c70bb2187c5e08ba30a0622d4076901b26ea1be48a68bbf06ce488405b870516cd2a1e1ec832d25d20ff446e8901150e170c72a8ba106262e641fa83d925d20ff446e8901150e170c9cd88ab16bd2a1e8608ba28e0b1c14888432d903a0cb2313c90120690cb676d832d0c4e271c52a8b270a320f644738b528c4f3b6c196862715022ab454793c51f6212d2313cedb065a2c9c1ec901b16a6170c8768c30865b0cb43138a871a62294c1e089c70bb2170c77bd3a913a134c61e085c3138e176428c84a713a23bda543ca8714d530ee2808ae2950f3c9c59e432d950e2cf42e19095065a29fc51e90ec865b425438c83f505d62a1c59e8519065a34542ec88e71b820f5c610432d871237640bf87bd065a2ca2543c71907ea0bac97483d907fa23744808d310b8643b47c38c3b1a2a17642538a8698770e246ec817f0f7a0cb461d4d3187b24ba41fe88dd12023c9c3dd8d309e4f406c5d14edb9db63c9a313c3cd071206a41f582f51d56498494086269e4f209459c4ef787ae2ca276dcedb138e17641ec88250c3e2efa76dcedb104a299a76dc82525d21d0c46e8901177e39545cf44278802109c8854ed9a5d24c2466d4ed58bb22d7a2f9c1e5079a0c843fc814b0ec217ca698cf8715c50fde2f490390f7a1e141fb44dd85de0f7418284dc91371f3c3e4829b1135345e1f090d684cb0bbc1e188d704ca22e499a4d1393e20b0a65dc527091532262e78eda84cb1fdc46a88d711023e5c132484b9f7a182c7f44151839205445b942df87da) (ReplayFast.packedGroup 6 0x23a10bc1c9105a2bf441182170b45187e58388bb149d168e00589fb0bf224747cb84f594262c1a10bc82300162aa45858217181629d445d8bc6842f085c578437b941a2c0210bc3c70bb631dc60d8a0d1821046e08d847b03fa18ac58185c1013a2e6a08dc11b104a085a12ac3890f123a740af86990142149c6908fcb0b0a122a10bc4f50b4611ec12a811b0c5621bc30f89c70b820274479837505ea0b8c1e6886703ca027c56689df0592085c1bd48f38b8222ce2ee85f5124e217c5d08b5b0aea2e8a30fc5c1013a2c649c9861e90df28d42e089648c5713d423d82550236207c31546e39f2224cc5c5462ba6260f848bb80f31715168e12a85a30f82337427a8b6b08f602745b645a384aa11ec27a8cd50b4513d60fe847b023609543158257103e300c37183c107b213d457f46e384aa07f457e43e596020f9457f4257903e2c2a12ac25704aa046c459881f11e50cbe07980e915c5095e23d811b04aa22cc40f85e910ce376419783cd138e1b8c86180d705c62a344378ac1134e148c4c6818325563bd412b432f94ee069c2cc85c317462d9c1978b2494ef4ba43cb4a358dc2271a4b2c5dd0bea249c42f84b51e7a25360798b1891df0efc3cb48b384aa046c23d881f0fb331342d1c3e122ee03cc5b64255823607f423d882504a9095e3ec89c684ab2c0c12a853b15f2207c0af90250ec2095c2d189c684af095c32ac5c31615095e1ec8d491bfe17ca12ac81f15f21954291886711660f3437190c31326035c1718ac10fb241a412a82571882263495548b387b23b644b283d90bb6301460783131f1119560058bcb11ae23747cb890114ee430432a43a181420e8232bc3d90be7333c66d433f8b7e2c0208dc11b1762046c19f847b03fa195c45985f28f07170c5da45f3903a17ca32bc81d182e170c5fa887d11ba24047c38c068c272f4c5c9411b83fa11ec19f811b16ea2c1c40e834110fa2efa1a0c8ef11a9046e19f847b03fa253408d83411346207438283919d762e8a1a0c81d07b2184a08dc65713460f641c4811b1746439c75d8d49068246d427887610d6e3e140b28390823748a41e787831a9a1b9436989b70236022a32bc81d0cad284e57893c5161525962e185bf1829253619f847b03fa2be44a6881d19ba21224a6c1fd08f60cfc57c881d21ce4c24424484f8a32120a19fc84f067e2ec2479c32d17690cfe23d833f109e2dc4459c9a31735213e23d833f109e22cc46685dd177e27bc477cf9112662e7a466c9a3065a2e8a459cb7508f621de5bc89f516d9213e19f847b109e21dc45948bd8b7e2ea2459cb9f116603cc5c985c11e7922ce5cf893301e63e4479e88d50b7e12d45d48e9b164121de23d89a30bba2e8443b87c1173121de6e5892710be37641ff836716b5213e5ba833f08f61f04426c8331093201c5b64767926614048a7433f83fa2c0c0fe847b067e2be4583865795fe2c2c2ed85010b860f044e8461395fa184c585433f83fa11ec19f862b160e195c3b3484795ee2bf41b3850d26e91d9e5848dd90e0a4e9457b46578f3a2c1c6ec865711ba24042fc86638a022bfa32bc4b517860ffa315c1fd15f117ce67589f519bd17c68c78a790a0229d223dc275164d11de0e489c684eb09d4414802486e3027c87c427584ea07f41b8439782b606921c8c3890f7a16343fa8f5520de1364269908908f50e0e1ed884e84eb009440e8b3c82371a2c3fa402596760e5c0e481fd004a0e5c579847702360f244e385c32736246c7c891f7123a3e5c5298b2920f21d84400838f0721046e4e3800b0706170c9cd891d120a17741e487fb166618ac08d8da3071e0bd40a58273244e09d223bc1fd004a0e5c5868af308ee2bcc2ee85c314a617d41e485c3123624747c88f97271e1d8483c8b29262a2cc223bcb0d0bba0f1c2f8439783fa00941b8caf30b860dc45954025804a208c59e4391a2a22cc208dc11b166900960128033903e2cf2012c1fd00662bcc59e8b39067e2cac1cb8671004a0e4459a816b165e2ca428682f506ea28542f98b32872f1e741c8cb3507222cd450a866308ee2cca1c8c66311aa3e448fb8b28867f07f44a4411b966630bc59440e790921cf2019c1fd15e62cf459d87c11bb21d9c01985dd18c617d4493885f123a246c45e8f910bd2069c5958f850cc605945948b31275e0d9c5978397072212441c2809f21f2233c0fc86030a6a4c1419f40338bba318c2fa892710be002c32b83df22ee09cc0308167006631749878c268067249c42f8847124e217c7d4892110ea247447a900b1426316c5498c2318ae4a8c06180e70d860d64137811b00660ab23b3cb390ece2cc428085f9124e217c59586630f3b1bac06b93d88ecf376400587670f39211e62f873d18511e7662c8c6b18a628d454a47678a0217e448d89271f22217c32b931515261cf453f46578cae313a365c3c114191a6e1df85bf0f2d19f659c85011661198e39e8b0c8caf1cf4610432d8b860dc20fec1fd065a0714595462b967617c65068b328ae7185c99d41fd83fa0cb4264c1c51681124e3ae8300882b2d4c5878dc1169d0ea628c879c869f112c7a942e1847e0d3c72b42b3992214542818c8a83fb070c0fe4219938a3f8491041fd838a0ea419682b314b207f420a8b5f0bb217bc10c87d71082494c35b837716ea2db40768703109a)) (q (ReplayFast.packedGroup 6 0x1f3447443599f2e0ce65b393c516c5002648d8f91070a177400483e7162500261ac8215117600140ec800912363e4420f83391a29107e16a815f0a7617a415687a9072f353c8d8435992363e441c285dd16260f9c10a8b130de6246c7c8800503b20ab48c48339a3ee2c42156c38502be0f2420f82ad0672479c192937d03da0be43e1928286730b541f887910efe1f0c04582c321661ad4104885c855b29dc3bf8ef8842b07642f782151072073a10ac00503b217bc10a84c10559085610a85f8855b00143e0918912363e448fb8a1510462d5210ac027259e27ea013c31d0bf100261cb8a82800b07640048af1000a20742ee80091636372c493885f1236404c0028b2310462c4c1c28215163a0d440138b10842b37647d48b108013001440f800881df2074584400983b2002419f8005160203bc57c81d9160e2074584821516064e6c2ec891b124e17cc809885f07ae0ffc57b8361004d08566ec8339108d03be41180048013002440f800480131774002881d00120f6c34d8ba917564c3c46e890123a62e3419c8215174a0d445ae4009800a208c5b7800503b217bc004810d1046073a004c0050b7e20742ee85f51236404c9d081c916ea2ddc0048b71185e2d541ba8026801307244e085dd0b7e17d448e88f50532376419c8b5516d60f7c361917704e601840b3809f05ae00245b680ef0db203141568d8080131b0c256835909220022002c1d90e1e00145784a2994522c5a002ca8f0bba1c3c002882d16362c4c9748a0d104a2c8a002ca8f0e1e00145288b2103922c4c4dd8b18951f2c94387c1d90e1e2c0458583c7107a2bfc2ed8a0d104a2c2241ecacd16151c3e00293090e1e2a3c41e81c9104a0f1c2ee8adf16ee28345b74adf878e1e5a41ed3090bba00143878a8f078e085c41e879714b12a3e53581c911de2de2387d3090bba17d4493885f123a3e5c002870f151e072439e8b78951b0e2491487bd20721c5438987c3044a4c8c3fa470fa61217742fa891d1f2e00141e393c5151e07243cb8b748d97276452f41eb83d600aa002c10d000a07642f78829039d1a4e5d48dc11759175691487bd20721a4c3e140058baa1b2c54685dd261217d448e8f9712363e441c2882d07ce1c3c0024a8da6121b2c2ee85f5123a3e5c5928b1b164642d41c7915116311b2e2ea81d915e2188e585882d0c3d175698486230bba17d448e89271f2e217c365873d0baa2de2365c5dd16264ba45928b1b141a2c8a311c1d9146e2c045848b0b0d962be2013c2f5004e188c73a4a378bb62bfa503c5f90bea146445e4005974600145b349a78ec21954585938f12ee448457f48bb8b862c923dad15117451c3e45d8d3117791756589938f036706cc5b7459595be4b5c5e24397986e001461e436f8a1e17521a8c3df02d60dbc2ca8272869b140c0758dd0855705ac46f41e385ea100c09a81db835a37b20ecc1c307de07641c4877903b603f407f8135064e3be40f182350fea204410f822f0585078e0ec838917a6076e3bc838907de25a40cb83271df20d340ed821b04620b2c3da87f483b70b1c160871304420d443fa41d983b233b41f781c5035217bc92680fd03b60f3c40f80a3013627ec2988a3705563bca0edc1d903b6026c0f141db83b233b407e81350bde071420981a31cba026c91e88930f422f1c82d90290faa0c9c77c822f24d507663878385079e2f2c1cb8bd312d2065c0ed92210e2a1c4c0ec8a07064e0be454641db92d2065c1e7923d2642076c5fa871b134e07625fac17b02ea0fbc0d488930cda096461941db879e17b41f7922f03b6281a387c3850bde07142098bcb072e2f4c4b4819710821c3c5fa8c351df12fd616c8dc297a703f407f813525892f2e17a817d06ea100c4b492c501fa04d2209c5ed08250e5e0bf839703c7219c0f14bc7a53a224c015809322d12f0e2e18bc095ab140c5cc42938b7e40d429b903684230fc494f83cd05a208441e6825305a2035c06789650526191c56a802a966b1c442e785e9000e1f1c3e6829b240a26343c884372009188e0b2862295af146461d40cf84b203dc24b80cf01692b5607c88d0959b2c1c4ec8afe883f1c543e6841e958b403c14a4ac18d7e391a54ac5cf26e216ac269853d0535082e105868b0489277e2358f5c9017202c77947878b5243aa3bcc7870ef21fa44ef4a8d83da1f0a53fce870ae23d4a53cca6b0a062e8a53bc3b31cda27c251ac68d0d2e022a518c6270bf1281e1f781a91bba076419246078a7606a42e7854b092a181a4efc7c32441269e1058f9c92cb0b4412983cd22f123ce93982c09027204c518486f80f6086241dc25912c5058629d81608c571a7c123447793462e8a08dc0d72045025e315811b08ee07f423d809716062ec458e930317351a6634e848a812f11ec04b85c10d324b6c04e883b0235213e7cb8a8e9077072452f46998236025c23d81fd0392002c4118a4f15e244c45854097812e18ae416811a842f29ac3158a60812f046c0e4809708f6085c34c93130f824d5a34cc69915ae201c56a46999a02120a10bc11b012e085c23d462b94a22bb453445a394d6213c5df42178bd2208c00585ef0b4614ec2e7815f1552158c10b87a913f614c424a8d550ab1168e9848c9d19de120a10bc53b0bd2281c4c6883b083d025e08d847b03fa20a410b408f812e) (q (ReplayFast.packedGroup 6 0x29621e4ca51096a294a1b7c37d22590d461b1836916c90cae74a8b2e82db05b4552425587ba3a42105cad7177d07ae52a8503168d05661b292e682671c14309400998ea4e1c43080e0800b0c0c00281fd026600240ac881d0ca9056618181eb02b2002400280970bb207f419541eb83920c0c002813303fa20d40ac80090c4505660048303041500260ac8303000a09d41f08133012e17640049309117620a462692e9096a443420588d523961e420ecc4ad16f1002600481eb0606001413a83e10266025c2ec917704e617d4079816502d6249c6a8885f096a32c2004c30302660724002827507c2025c922827302ca35440044159903a04ce1a88303000a07f409981590caa025c13a939b124e217c25a8af90606001404b81fd0266056432a939b123a3e5c41684f4826709542e081d924a61adc0ac8303000a07f45848afd259e207c57d8b070a2619fc099425586a20c0c0ac8005012e17640fe82750bea249c42f882304a90d461818159041700140fe8af082b30d442e1815904160c0c0028275189a22ec25a88d51f2224cc5d143518606001404b85d90bea249c42f827507c245dc079815904162c6425a87d882b30c0c105800504ea05640e485c307c21ed43dd415983920c0c00280970bb217d448e8f9704ea0f848bb80f3248a0f240ec820b02b241e43b08a51271e2b8a105c20b0606076441192530d6e28543c783cf000a09d41f081a702be025c2b58599083e0d4412584b5077e27ac46a888103ba4b421a8cb1106a22c8a105c30303b2208c50a800504ea0f8404b85d90bea09cc493816b10be082c25a8b548417076450a8b1083b30c0c00281fd012e176410581d9065b2c045848af115da2c2a0ecc20b26120764181800504ea082c04b85d90bea24744938f9710be0dbc5e0832d16ed0dbe1b784b517990dbe5928b1b23722c4a0ecc1c90606082c98481d884170c0c00280970bb207f413a820b10460cfc32b8af8865709d42fa82f9924e217c12ac4b515f1082e181800504ea208c10585bf10662c6c25a88d51f2224cc5cc420b8606001404b882304ea0f842ec91770bea03cc493885f03d612d45b641eb8606001413a83e1129a45da0ecc00504ea0f848bb924501e6297a0acc3e104e649148dd40c78b724952004c3e122ee09cc079816b156900162f781d9000a002406383890f12130410581c90f22027c16b85f30db22be40f58af10caa2c2c57b819507ae05648768e9d160e1a7c94b916d1975082e063882503b2001406385ef1352130468a85d9001209520f5c38902be28543e089a91ad61e4436c934a818f0024002815f03b207ac1058af116120efc0638655161620f457f85db14722bf42e78b350a462c0c9cd891d124e3e5c42f880110064ebc3b086b715ee0bd41ba84030e1d09be9b9939a841707647f381eb801207640f581c915f107ae00481d903d6082c68a85d904aa20b457c425595e22c2c5838dc1149d082e1c2800502be1e3c92991c91df20eb417c820b05b2103439792488417001492986b703b200242f8820b259e208c5fd8bf917e62fbc40985f884170e143c791e70be2077492986b715e2208c5398bf10186234c457826e83d70024002815f03b214ec3e08af103d640944d38a4e83d70764002800915e21f045858a4f15fa16541b74009800a057c0ec85dd00120cac1c48789248e1e440cd81ed05ae17cc0b2820b0db207ac7c28f911236130412a819502b24c4c74e85f70d3e13c492b44c182be2a320f5c009000a0cac2f982d7248e07b43c88789071207240af81d903d616f46268f9f04a907ae002800906561b643c885f305ae491c0f6838902be1e240e481d90aa207ac12a819502b220942ee84c10d7217da36cc2d70712057c3c48ef901f2082486d82c1075a279a12ad2531ad60eb417b90fb11a107ae3c881650bba09540f585f68aa30014004879102ca17cc0e48c3707be09ca12ad0e704aa1ae2195c0090be60014004832b0db2154441c484797822d9c1a88bb48aa30efc2ee879102ca3e1446f8f9113de1542195c81f065520e600488390be62c4241cc00506561b64591881f164a2c6497485dd13de3e447c2815f275e05ac46e8b1d12022cd45144791813e45a2387c15913551b6600280090392057c1c2809f0be62d5420f83df0f820694626816504e51ad6289850116f912b69e28b74883f2ddc5aa835116e10cae00280090392057c1c2809f083e031c2f9832b07b612b40d2816526b63e12256c3db095a481c7c245f385ae0e1417a8207184a100c650802b01ee0964803432b989a177419585f50983246c48e81eb1f223e5c26093c5196a47dc67444c199d605ac65c432b988630dc1a88c3e818f0b5c1c2815f0f1e494c8e4832b23ce3be41d682f905ee07b43e191d718fa031a256d1b51649107e00481c9000a1f04156c5ef108107ae2ee891b1f223e140da83df16a900260f581d90bde27a400281eb0012057c3c485f9042b0c748f489fa83d707642f781cf105a00241c28215000a057c0ec85ef10820f241568d15083e415c0ed82f5184a100c0f5441fa736170c5e1835116cd0ab6156841f0de500260ec85ef0982246c7c883850bba07642f7800907ce073a004c00912363e4448e8385042a1774002815f06b20f7c8fb81b51a2a059429d85e9034a162c2c480a30126) (ReplayFast.packedGroup 6 0xf4c2e783f30bda20942d5c4d312d203f407f85690a2639dc87093cf130d15de27885ef13f610b48188c19141e287c9314551875213c4002801707a6070c8ce80b907e617b491082150aa21cdc38687090e5e007422b840f0acf173c0d4817d02f605d41f7877d26a238f22a8c1c324421be44d74215a44213c42f685ef08262874389878513f6085493185ff1765147694587a888534c8464792d88753001400b81c3233a0ea421445138b9e158c2b2853f08722b1a269c1a902fa05ec0a1923d077239ec12c85692162224a214c1c30f76176421440418b9e06a40bd817502860fbc6ee83b90b6a09642b488930872159450792df052e134c0208ca4875320941d4420fa4420f4c1f981a91082212c175901f099213d44b4844f23be35041808e7f07020d6c14b820f092a1dda27ac17d266d13261dc9255209e0a5a214c5f7109e247200bc1c30172207c00b84f113f610b420589c50cbd102e2168255073a25a46a08e7f12a6135c40285aa873b05ec0cd915284ab48842f6839d03d7065c0ae8157158d005e05c881f103a070c3dd919d0bb20014205842912d203942fb891b1242249c458902b1fba217c00b81fd05d607ac5618a9315921c0c15287290f1a09540fc8679157e0df490c401792d217b407f80fd0ad2132463380170f9e2b1c902812d216113262ec87bb0bee249c42f896901fe03f42b4881f138a20741f985ed264212b498e91e90a7e04b4563873f245e4b4a256c4c10bde14c47a9844b095913065618aa514462ad2256cabf1542288c558442983864674205879f01721eec2ec85ed035205940bd81750bee246c80983ef0a6a15da206c9ad1495102e40e81c30f761764910881f0df217dc48d89272056217c206896901ca4d4c21481fd03d62b0c73384ee83d7376c0f542558bee246c458840b15062a4c12a8aae889f450c2988ee71dfa15c47324429a44225a405c80ff01fa15a41ce440da44202e40e187bb0bb205f40cb839d14b2102e0028e07147a232a1f7c5cf0b76125c644439d8e2a1c4c2b3812d074e159470184370f85038e071840b0a7617ac0bf85891c9e01dc082839d1182125c0548845052d0e76071853b0bd605fc2c485cf1c9e01dc082842d0a3a497a071c53b0bd605fc2c483ef01c6393c03b80fd0739102e29d85eb02fe162477a86730352254424a812d11824dc472791b125f20e946a64401a62617645cb841d17290ea63dd85d914aa29a420e8a6a82db0ea40b643dd86ca1e9c3f2439d8ad24c72154cb9522362c8a149c0a110b5088e3c080a112de10b428f8ea70dca28620a7c00515022a945518605155902e605c83dd0446053c05c81c314c207f41e48ad50bf1088e0a780b903862c6c5308b33173212d446e8901203610045d488312611053e05c83dd038602e41118005082e053c154817f16920a4c5cc850326e90aa600287bb154e2b9c56e83691c3a2b9440f898115d237844e68ab6844702e40e18005233a17641118a6116922eac8018369175a242c40f8ba8844702e40e18a61104a2c6c5d48dc1103a2eb20f5ca9907b212d49ce8a8a829f071440e83d3073902e60a781c5082e00140f580b905522f343fd8b771656105c072856b16da113c05fc81f16e902e60a781c5000a07ac5a08b13078627040e18a59082e03940bf85bf16da140c200891d123e22e47cb8859220e2de440f881d16ea2ddc8a68f35017e02e4001822316aa0f3e3e8836e84471dc41778365062a1f9c0a68fc683d7070c0a7841701ca00140f581fd04460aa41e785bf079210045988ba11d5e2e8a1e7c1eb03fa070c0a7841701ca088c00282a90b7e0f24200861916610f261de892710be0ffc3a1836916750aa60bf81c507e620743de882513a64aec1e989571ac61e6c8de8c0c844707f40028a5114a60f6425a88d511623a4437c89d3244209ec9648a690f3e0d4470741eb838616fc0a781c5082e05fc11181eb000a0aa41e9839d05260ffc46b88dd1f2e2404883840117450e761f98a2f20721ef46b18c0d12ad0aa640f881d19de4dd4149c36105520d420f5c005161e2d1c0f583bf0bb61004465892707ae217c59f83ff06c20aa2111c00514a2295452f85db044629ac10b89d92406299a111c81f103a299c5348f8702df0da49b9414f873a0f240e181c51626001426485bf035e2d7c4e0903512362474490891f202624147cb88751fba21648838b79103e2dd428c881d16ee1dc473e8293029a053c7fa815916aa05f44b48b6d01ca046408b80030172030c111885310fe23b40b78429089632aa0acc77102b10e760e183f516be40d4493885f123a3e5c1ce81fd220e0ef41ff874306d22cf440e8b3a873b070c1fa8b5f206a249c42f891d1f2e14dc1e485bf079e441c511839d16222c94517881f16461844590439d9446070c1fa8b5f0bb24c3c1ff839d073e0da4467848f0bda06a42058ba116ca2f04248817d184a2e541b785d321c5102e517881d16cd0f3e0e183f516be40d4493885f123a14dc2ec85bf0bda06a40028b0f077e4c3c1ce839f07ae233c59f848f02fa28bc5a38b51092228345a28b530ba63094871836e8793070c1e781c314c640d4493885f0792070c5319035124e217c48e8f97000a29548838a2314d6295c1be820702fa20741ad8a6925921e7c1b48e0e87bb07145b743cf838a)))) (q (q (ReplayFast.packedGroup 6 0x20942f68a1d004e03fc05c80fd0ad2005c00e800501c60ea473d931b0ac9038e2f781c3002e14ac8ce8041104a17b450e802701fe02e407e8569003a00141e980df07e606a496281bb01c6319c3e787c9068e1e844fb843d0aca32a402a40e38bb24c4c2fb892710be0d84002806f01be4c8491e86f51cf60b642b28e851d3e26745899325164a2d9420e8c2a808302e400e85ef008225744204041802e070c18e85ef0a5e009c07f80b9000a00741e9919d0432010405180ff01fa15a41f981a9258a454c3f7843508660ae401592130f85010600b86f301fe02e407e8569000a17bc02081a31082021c78c8e491ed23db41868982810f1fa43c292208083176407f80b901fa15a400b93130bde4b142fb891d124e21043f9885f145e4bf40434027802e0074989800507a60fcc2f681c3017217bc20b924d12d246740be819710de009c50e88250f3e37d491e8e7b04b21594449843501c64db417e80410565038e2f7852b0bb24c4c06f80050bee24744938f9710be038c5c48b43083a0aa2071cf531b92112c2604027838617bc9268017003a037c297831d004d021e0028b4316d2288c1ac8c38804f1bcc6e48a851ed1007600b81c301be17b405c81a90bde174440f852f103a0074013843502f6021c07280fd01c61e840dd9221204e319c29f82ff0b76123c24d8615264237a456d92c506c20c740a181750bee176c5b68a5f17162acc6a241758b822e2c5b58409188a0ffa0a1c91b124e40ac42f840907fe2db2043c5ed02f60fcc20b924d12d221bc449848b04b248bc05a937d093204b2013c0b9103e021c013853b1c9d009e05c80170ba2007440f881d010e038c91080ff01fa15a40028e850432009c02387a10886309491e40278386021c00b85ef0a5e0c7474f92c503864674910808701ca005c18e85ef0a5e36841be85ef0a5e0c74013892710be001491e9321095a26b4378830081c717b40d48cf30b7614fc29e87a1087a1f0a043c01703860c742f7852f01be001420b924d12d246740be886f004e249c42f8dc9095900760e180170bde207c29780b90ba2007404380fd01fe15a423f85610816454a043c417073a25a200ec0b90386005c2f7881f0a5e0c742e880df003a03f407f85690ac214fc3d0809b258a01541168ef2803b02e40e180170bde207c297831d103a001420b924d12d205f40cb886f0aca009c3c5877b124e1f0c42f801d2441010656989611459007691e840d11e22da200bc1c50172070c00285ef002e25740718416802f070c8ce83f30bda02e40028017010e0f4c02084f10a2a140c0ba8825041e07f40a1842d003a1b6c94890311cf648bc54a420f904a13c42e783f30bda16ac10a4175808233bc00b414399f6400c67c4041800a021c1e981c307e617b405c81a90082083c4128255028625a48ef8d411cfe10a43e787c911360a6c3a581750a3a4a2c9b883ef141e45048e841758172070c6a08e7f11361d2c0028e85086e1c2c367825d020a1d148e84143800a02e40e1808707a601041078255104a173c1f985ed035217bc0be8175028648dc990923d085249541dc924d121a097c0ce922f002207dc12142558b9e0fcc2f692210e6e1cd4384872f0e66159c4b491df1a8239fc3be84d719da01d47428240841f010404381c3233a02e400285ef041e271442081c305d617bc00280b9041e0f4c1f981a90f7e0b8412a896923be350473f8c8f24aa0ee4463829684ab10b40cb819b0e4647a2020c005010e0f4c1f985ed038602e42f7825500822094269896901fa03fc2b485131cf60ea6488923c808309544e283d307e617b4020896901fa03fc2b493010a2509562e785ed2442104c3c289e302f615942b184370a7a1f0a0bdc157032e2b1a043c017103e33bc04380b9103e070c002825505d60b84216817b12d2477c6a08e7f075231849458ffd179e125438543a9903a0fcc0d48429101215420bdc42d138a20742e783f30bda06a40be817b02ea4c8491e83ef0b6a066c486922f09110b862f783a884ab021c4e283f30bda02e412a896901fa03fc2b485130f161dec3e190fd025a48bc170842d263a1224205c53f0e7d0b861f985ed017209544b480ff01fa15a4289878b0ef61f0c87e812d245e001404390e101ca271440f8017038617bc29882e11d0a3a7c79a830181023da497e909b22990b8631987a884ab021c4e280b9103a173c1f985ed038606a42f7817d02f605d4990923d07de16d4486922f04aa10b4244924d01fa1cfa12ac0870bda06a405c85cf103a05f491e932102f605d41f785b5121a19d41f9922f0386207c00285ef0a6206ec0ce8197033619b421c824312f646a499f40878172207c0e1808709e2102c4fd40878bde001405c81c32442207c8ce83f303520954175901f099225a422791df1a82358c2168e7f05c20e9c1808a110aee14747fe81a1092e021c1ad4577900a275c8f481a106b50b8617083b90aa34dc4406928a899317bc40f9221203e0fcc0d4819709ea0b848f483a98a623bca170c809100a132212ac2550171005e1f981c3017206a4002801707a60ea427885510aee16e4170896923be350441285f085c3001405c83f30bda06a40be817b02ea48dc1f7853d033a209499087d50ace48bc3a082e08be310a473f889a8b73001405c81c3002e0ea42a8857709e2) (ReplayFast.packedGroup 6 0x38e45bb409d85de0d940dc406f802e2be4019c17500de031403081d90b8217740028033013a038c5a3403386562c34257803283b32c5c59784b50dc623520bac06f018a005c5788afd15e60be466c413d8b820272037c0c500c202e4002881f00de0b6c6e188250766207c9898017000a059c2ee81d90279053e42b84e0827b00145878b45168e28e45a940c580c202e40028523103e01bc0628175027a0284216829304aa039c8a9848d090e3a9c54a807b0d1e1d8450787951e3614f498e814b02a6053c42383510731053e002847b168e270c5a9413d82ea207c2ee8005042a209409e825b0b862f0c59e814f1745096e1ed85dd0bea1eb448d83691f222e844998b3a827b11ec5a3813d16a508565968b7d13862e220bac81f002e00140ba829302cd05d600b865515e62bfc57d83d90bb618e2062c00500c202e4291881f00de005c16d8711058a05d406280e7814210b412a8683090d031616d8dc3104a0ecc38882c5000a215c06283db0bba039c0ec8783178617a445b90ce81cf2d2c5a38b4316a617a486784fb0b86059464a40c581ce03140ecc3db0bba1eb4139836106a2059473a40e78bba00145878b5301ce3c1a0bac825103e059e32a8af516162c243b79003139a05d20a7c0f3136904f62e18142818b170c9b78ba3017b13ec1a74061829e2dd40a78b1300c207640a78b2b26062db2030c005029e2d0458981d9017208545b585c116ea17741e193bf16f2474c48d8f91103a2ddc4908fdd123a23d42e8850d0d8627040868b6d1c8e43a406280bd08420a6c050825b16aa107c1ef93df06ca059c29d81b700c204f43108d8e84b7028416b9007040e0df48b5825b25da28d214dcb7516d61b0c5b4881d20962dda10ac14f16ea2c4c0ec85dd01721b142fc93b712362de47c8881d1206107c1f882d70429097e7d688c507b907660a781d884ab028428f887a84a306b41f7401d8f7e00720bdc53b07ed05d65818a2515ed053e0ba8005029e05ec2e08b4504be04cc2fc417b82f6053a111c5c115f9053e0028017029e2bd20bac0b902ea03bc1ed822316722c841a0930e84470f6c0d3817b04aa0ef412f83fd0bf223542808f911f0a059458c85c30b320ef41fe88d910b2140427888d70cfa1ad45d1824b060a12ac050842d04460bb45ad848717420fb4512836904a21a0c88a4255800a11ec3b38b4682eb02e400280ef07b605ec2e1817516422d3c5df80e70bf213c412a8b85014210b41118ea7091a2ef433c8369273a236442c87e70ec225bc9b886e51415095627d8b9e82eb05d412a825f0bf2140458c425f877a0e0a12ac17b0b8605d41ed930f01ce23542fc8f910a023e140b286b51746088c4818ba1173634d42588b5a82eb001468288dd120205d42fc417b8bba17d4493885f01c605ea077c01701de198c58340ef802e00142fc8af501de2c1a116c01715e1050e1f080f309f6374205cc0b916de02e40a181d90bba20cc2fa891d1f2e00145a0910703ff207c5bc41d9802e2be20a1c1430172005c4198af916ea2124595414381722dbc05c8005028620cc00b8af90bba17d448e8b1316ea2dac3618f9703b227045a088f511721ae45b690e91c8e109405e881d16ee1dc416b822d16e209540ff8b5484ab0f0c177836527be210c18a422d87e217742fa891b1f2215ac20f821586fa22b20ffc1850961050e05c801715f22c4c5b785dd1b9624747cb81d9123e216448d8f9116ea00145a083f1103a1b145bb814316d2147c16b8ef282871dc433f8d1f0fc20d841b2879f16aa0b5c1ab40b9828607fc05c420f86c60aaa0ffc1ff07b6177458d85bf0bea0014587891d124e3e5c42f9107273a2c944188b2283ff23bc40f9308817302e40a1417f8f3e07e41d541758a022d1a05cc01702ea02e20a7c017160e2bf40778d4a8287050c00b814e8287005c0a1833f002e2c1c57f80ef1f0d05ee1ed8005261e2c3a0bac3db01c616fc58d930f11ba2404518415387da0d7a0a7c33f000a2bfc2ed85f5123a3e5c40f8a2681df005c48e89271f2e217c50983ff06d203ba0a1c00515e9038e1de8796817300145a48b0f0d362bd2020c09f05d204da013c163035640ba00ec3811fbe0fa40ff802a802f071400e83f30bda070c05c81a9000a005c20b817f144a14ec2c48e171a8228cc03b86df191e04142a580af0ba228ea00bc01d03fa005c0e1919d0082009c18e82fd104a461451690030a662a62013c01703864674020801d03fa009c41285d9262617dc48e8f9708020f242034027802e070c00e80268083007400b81c30082207c18e4041903e009e2f7852f05d63bca00ec017038602e400e802701fa03fc2b4804101c6050c512853b1c9e053c05192c4829f0bf42788361241a1adc8c28a2d22c60f5c52b4143802e070c0718041104a00748ce9185145a053c09cd00314d1038e01380b901c614ec72780a301c6009c05c853b1c9e17b40bf85890892010450e87cd01fe03f42b480e5003a005c2a48005258a0d8416c81430ec215947428d39086a3a7c015813902a638fa0a1d313000a01bc0a185f70bb62db41ff88d71f2e20045d14143a6260014037891b123a40ac7cb8801174606445cb40e38082009c05c80e3014603fc10c80fd0d3220942f68a1d0e961d1496988930056409c63382ff076649ac3ea40e38082)) (q (ReplayFast.packedGroup 6 0xef40308ba905aa2ec410780b880c3005c5cf85c3018a1dd40308bb1139a2e1481c87bd16c64aac0c2838101e104ce6ba91071751009600f81c3160e005400b83d1026617045c980d70dd641440124133802e07cc012cb3907b620745cf8bbd19fa24ca00fc015004a007c2e1813302ee11dc59e4177802a009400f813326264c242e183db0bba0ef40fa87830bd20b540bb8a2504aa3bd45e0835117121e7c2fe41f58b86005c2ee83bd041e1a8c5b34133802a009400f85c1026607d416d867083eb007c2df801701ae07d427886b50c4e157444741f5903a04cc1ed81f513464eb45d041f5a7662cea099c0170b8216642de83db0bba069c1de82d104a6266c9ab881d024a2a1c1a88b59273a237c177820f11ae05945c781fb0bd23bd43738e3a803f17741de81f50446007c170813313a10b8659e8fcf165d007e11181f5003e140427883db077a19f435a8ba310fa49dc46b87751f2e35d45cc422383ea0ef4111801705a20f6c2ee80d7003e13c428086b5174602848da8ea283eb07d400b422382664ee20fac1f3077a207412d41f387b617741de82d104a62074092899b06a204cc2cf4025804a07cc0e1865483e700540e1881d15fe2c2428093ac804b005401283bd03862bcc45a8afe804b005c168825303860094111899b0ca9009600b81c3077a0c0c0128b0b15fe176c7c393bf123a249c57e8f9710be033c48c8a2724fa288c584876115ee278c00e402584a60b444cd8afd024a2bfc7028af6802b07d400a802517260b8400b801502aa2d3a012c01503ea0f6c0128bbf169e005c108847b13862e7a012cb4f002e00945c981f305c311ec10ac13d173d00961e680d70dd6411c74d9051004a22f43688b9e802b07d42ee8015042a14348e9891d1f2e445c5a982e108f61ff41c842e182aa005a10ac01503ea08545a989bb168d085600a81f5042a233423d421587b6177400b821126261b2409988ca802b07d410a801508f61ff45a381f50bba08548e9892710be005423d87fd12363e4400b809723ee0ffc1b0894b16b500560fa83db0bba08548e9891b1f2206d40b2902b0b82143492d80e5002e0f44129801503e62cfc8fb8b4b07e244046068b470df216442488ffa842b005c10a8b4503e611ec16dc9a3171508561e880d70dd6414423d89a327b22d1a0fac1c3160e2bd416d8097042a17641ec81f50caa43cc58541f585b6025c2ec80170f3a2bf48e98927103a217c58483ff06ce0aa40fa8af685b7005c0f98b0b0782084457e8a37277d07ce00b80d385a20fc4069929f03e634a437389251a9e3ed216ac5e90a7638340bc818304a3094464440e7923a249c7cb885f1446039a030c5db00c1078e1ba81e28573176c68142b38b9e26aa151c3d905450aae2f18f0080df0dfc03742a9870a0dc2149c60f11c9034e0698964804b0c0c0124275835233da04bc303012d08b60a38492842f03441f54215860609d2105c3f1115907fe166841a83a300bc8c041b981061f12019c5c50625005e00b8033000a2c3c10a8b2503fe2c8c8998977120207245288e551631005e15481b903a21fec0ff8217002e00141058a67169e2ef480191331a2a25b45128f9116c64c545cf420b8372085c0e88ed30d950746019838b0372085c2ee81ff03a208b44118a6b041617e448d891d1f223e5c7e28b3d05aa0f9c19c83651da108b64118bc083a300cc0dc82170bba001441181d0842f0aa41494017842e005c58d4217842e17742df8017045a17d448e8f97220e0854592422d802e00145874217845a005e019882d002e085c58082ab0bba085434942ab842e06e45304217842e0aa641680328537116c2c642178372085414985dd03fe085c14d83c3000a1bdc2df80330552168c5e08b3d0ee20b5478242a99b8228345de4217842a07fc14985dd0372085a14dc00503a10a4e10a81b9002e187c5854215904600ca0ffc829006507767898f290a9a39120ecc85726fd074620a8a5483730724019414d8ee214e40a691c483231dc4183417782ca061446f836906c63332093c883131103de64f91071a2100f601e81d118fe41ca062c97d206901be1f887bf2385018627d86c6806700cc00b89488067005c0378af90bba2c4c0308b6b0066207c5bc8a3916d900ce019806f002e2be40308b6b16ea14342e085dd034e03945b6849123a6374499e891b073e0f7c81585a516aa0644215856d0df209ec5b8406180de0014093881f16f2313400b8af90bba2d04062806f16da00140198b13024e207c5bc8c4d0a462d041e1801715f201845958933110e3e5c0bb406181ee03e44128bcd0ad24c7c0304177a20e2b62093c06f00662c4c00b8af916ea177407280050d8a2db49db930316f22cac2e9809f05ae05dc1be820722d6047c093823d03ba3a143208e0b09aa106463085b1000d05de40e8b55083e0f7c48188331ba105d60bb8c6681c7140c473406f81c601ba077c9ef16a5039e5b3910716b9038e2ee803301ca0f6c0db8f9111aa00142eb8d0481732d8c0f78bbc80df005c0778a37002e0014412881f02ce0cb2030c0a10eb500ce00b85ef039e01bc2ee803300c202e40028b4116262db41e180e316d628e40ff40e396da1774291881f16f231340718b2b028624cc5b48a01110d038e291881f189a2de438884e101ce031661888250bee) (q (ReplayFast.packedGroup 6 0x412076c5f9123e21644908875123622c403087e30fce1e7c3d387a30cfe488437c8b2b01fe03940768731196103fe79a8117054a000c1029084817b04e440f8061017607d409c80bf16ea01840a18b5f254617e448d902b002e17b42f780bd06ca2d54398817d02ea03942978b6d027a2cac07f8ac7043205bc22582cd1dcd02f6030814316be4a8c2fc891f10b2174400b83d107e617b40d483030bde0564595808d0a5e2db405e8b55045a1e9c2dd87e30ec2203c36a84bf0022006401080b1027e493408740bd80c2050c5af85ed0e6205f40ba80e501fe2b1c10c80bd02df3cd404089d516d105662fc891b205601845b6813da2ce2daa05fc06114b102ee00a813d0272207c2ec80bb206a281c53040bb82de04e405d806114b2146405f40bb827a04e440f8139060617e400b83d1123e21642b581f5035202ec7ea908722aa053404687571fa21e620a6cfd50ec21bac2e983d10e2e48843cf8c350e161f8c3988ff30c960d8470f8ced00ea090a05dc0610bf2247452c891f10b2248443a890510662dbc5ba89c116d606440ac814d16aa1cc407291b71e6a02ec0e841f5802a05da0f9cfd102cd05de03089488287002c00b413983e6050c0308015002e002c5af90030bb2170c0bb813903ea2e542878fcf0bee2ef4493885f14463e3c5b2413982ee07cc0a18061002a005c0058b5f018a400c1e285c30bde04e45d58ba11caa4ec448e892716123e5c42f85ed0826200c4008a230d6e1d845b2920502fa05d438581eb158e10dc06c88888273050c0308015027107d60a180610273005c005813916bd07ce0bb814300c2005400b800b16be400c59d85d9078a170c1ec8cda82ef050c0308015002e002c5af900316ed050e5e08015028629e49d6414396f2018600a81c5002e01844f0882300c2050c00b882d02da002c68a85d90fbe17dc48d8f9115ea47dc1bc8b3e828707144118017138e20a40a18b0920062c2a0b3d333040e10620a1c82d00c2005c16788290286271c2ec81670a3217e448d8f9123ee0e2c1058b65002e271c2fc891b1f2247dc8018b6682cf005c4148a69138e400c5354143802e271c5df9003177901864118060827b271c00b41338e061d1c15c8727016e123c35b928b0b7501860e2801700c204cc23d8015001634548018829167504ce03085c3002a005c0058d150bb220b42f7813319de17dc241891b123a24845838aff20563e5c43a8fdd01da1c0c568874710f21c9c276872915fa02dc04086b7091e19e414b8a27070a1392099c015105a293c52f89f514cd018659e8015105a04cc56b8b0b174601842d14133905a2efa092cc8701d303b40748c0e82370cbc54d40f181d603a463540d389a2258a05cc2d31fc9025e37286d31319019e1d3938a804b17b43dc8840803f20442c5401d9022019a00ac017002a070c0e4801d15f22db400f882516ed007e2ee801f1b9628fc5b78b6b0236207c05c401f85c6246c48e8f911f2e24cc59582531f76370c5a0811f226622845bc401d8392070c00b801505c6007c293881f01e200941298fbb104a1c446e180e5012e17741ed81b7110e3e5c34e920d226a1adc1d1801c812f2bfc58581671612176c1e0837a804b00544128025002e005400f881f012e47ec06940f1a612046c98940d381a62e845e08b51027a24cc5ca888702363e5c8838baa81a7177406990d913de3d345a340d387b617745d18b5301e6182204bcb3b08f6436459e4025802a007c0e18825002e2c2457f85db103e2c2c1e08a0d160247ec0b3401f8386005c00a82e3003e094c7dd88251b86039408f88a1004a17741ed81b71f22235404b85c317864e745a940978386005400b801f1f76209417182531b86047c450802501ca3cf2012cb0915f62bfc58589ff15e9007e0e18015003e170c40f865526de2e8c59e893309f6453a00fc015104a007c06980251742050c5c34025803e034c1ed8017002a0b8c012809f01e20f3404b83850dc2476c9cd917704e6247407981651f2e2e8c4598d6d0ed503c65a38143168500961ed85dd0049034e23d83bd04b5007e0e18015002e2c2457d8aff15e6280c1ec892710be4e7457a81e5003e264c57e40b996d23134501402586d20ef43d6401f8b82005c00a8aff140624747cb801f15ea1b841c281e516160f9493e876123cd007e4ff8256803b4c4c5bc8b97161649e45d14015839200545ba81c315f2007c0128c4d16f2117c05c85dd1f9e2dac0678b6d1f0e246c48e8f911f2e2464883880116ee2dbc3b082d513c62dc48fb801d16a9009600f8303002a070c57c8017004a02e65958b7516da1b1440380618e06165c155402587a217741688253103a0fc4092899b083e30345b686c516aa2dac2488a3f07be170448d8dd127be40ac07281650d75007e00a81c315f217745ba801716820f3400f8b6b0b8214348e9891b123a3e4447a8f97004a2de49df86bf071e342c6e881b50ec203940b28061012e47dc5aa8d5120f22ddc24f8b6e80c30f3416882532202353c5b68a051c8e02dc3234025803e2dac5a0801701a611ec3fe8b6c803f2d0400b821108f621dc74d884c802b005400f81c3160e00945df90d900c22e4c05c8215167102e65cf8a3f124e217c51180b880c30ef40308b39173e170c4998143110e2e147cb851f0265018686c8bbd0bba) (ReplayFast.packedGroup 6 0x1b746a78016830f0b3499989bf040e094c0c380f91a9e075c17d808c830f02a48a5905f1c22099c25281e7207e18ec120418184a649ec7ec417d8b1241142c540bb8fa202ea0b7c7cd2001031e31d903e817f00145b040bd800a2dcc05cc005039600e45dd8041800a072c5a680410396070c00283c1175e2c1437f8b60808301040f780050386072c5828b9d13862cda050c005170501060028191000a060402081cb0386001401c817701420014927836917762d843b780bc814305dc050800500722eec58283db112a02e45db40a1800a0da401c80bf014200146248bbb160a2d8459b87f70f4e05ac26e40bf800a405c00283691776290c5d340a1800a0fb480b8c4904c200e41e9800502ea0da401c83bf04c22eec59b87f7112a0e541258653176e2e447d988d50a46173c35b888105660bb400780c71c020b22020c005032200140c0800502de0744020817d0396070c0028151163e2c1405080050ede02fc5c183db0a3e497472f40bf800a0da412f86bd16c2259c42f92cd0d462cda050c0050bc2061c5c180a11ade4ab492e88d501ae3e4405f8136830f1dbc1b486bd1a56259a020c187000a05bc02081d183962eea020c17d000a072c5db8b1f038600145828041000a2c142f08c490fee13c42918527173a49745c88b8309222464225896d12c23e4481585a50ade3f0c2748d170df203948808b36808317849568d6f11aa49747c880d724120394020419183962ee20c3c0050303072c5d7417d800a072c5a64177800a2d320b7c005039600e20b6c42d251a20142af4159902204244c6413f827e2f743b68be2829b0f6c44a414395123dfa09fc76f0fa504f61ed83fd11aa235c7c88f971d9a03de07b8d1c827307a43b088ff0fba3dea099c8150fa23f32093c4c5212104664e581191ece11c47a2411988ea4da2087cd7d1d9e04546df401f8bd2007a07fcbe1183d03be1de812680530014014409d81d60272071c3d7017903161f4820706de0d5440882ca817b0f141fc8a450b36099205cc71107e20b64103837d14364bb416187cf04b224444f840898146454a021c0050085021e0028a4681031184044406b8bc24432030c4550b19005e12983e911c61a1416983e900d602e200ac8550e99002e0c0837d229100160408087002e00141e68015001607d41a581fc802f0314040808700c207f4388881f104a005c00a800b06961f7c1dd8b51002e271c9cd892710be4ebc59f8017266607f2030c01500c102ee672858a80c302040438017138e02ec030871105a620bc07280c515ea17649048f9101dd018600b80bb138e021c23d806107b203fc05e80e281ff021c23d80bb155a29bc4e18aa481c72f8c0718bda80c3021c0308a9f189a2f641f0834d190102ee40f80818176020400283f1253e01842f781f50bda03fc42083890ef24a6c5638197070d03fe04080bb000a094c1e683f103ea06a492183cd03ca47548b9840481cf0f341ba81db03c60bd482b840320c1020600a801701ce03140438081138e02ec0b6817711ce0f5c07f8a2f167d03fe03082ac81cf021c5a98081802a005c0438b4f103a021c5a880bb018a043c0438a550a3203fc9ba85f906c20d9c490887502663f5413a87570bda207427a896901ca039c08c8799010207ac962413383e62f5a07fc08707b603fa087c087169e031405d8087103a2d440878519010e005c030814316be17642fc937512360d9c8158b3f168e29345a2410f810e295207fd151168d039e7ea86eb07a2094c3258fa5052903160438061168102ee00a80ba817b3ad45a940bb810e07f40bb4087817620940fa80bd002a02ec09c80c5145e021c5338b9f16c6456472a4087817603145178015002e271c09c85c3103a0ef42ec85ed0bde3f3c07f8519094e465c2fb83d70d6e039c5ac810f010e278c449813281ff297c52b91591f0d031600a8017138e04e42e183bd0bb203145338b3919de2742062c015002e271c09c80c50b8602ec40e83bd0bb217bc07f813d0a32129c8cb89d107ae1adc1708b29021e1efc0be8731070208341ad413d9dee294a09cc0bb002a20745d18bbf14d6406c59e8a2f16ce0d8c48540ff94c203fc59940bd83ea018400a8017138e04e406280bb103a117c62685d90bda17bc5ba86c514b22db45b78fcf232e17dc5b586b7123a043c7cb88010ec2278c449896901ca02f4595813383d6144a05ec5d90bee24847ee8875123640ac2e785ed035201843818133084e02f209cc06118f602ea08dca4f1a762bca074ca7d01d22f5208bca490235043e10b80a909b503fe1ec84a681db12544c640bb802a005c09c881f01762ef405d8139021e03fc07686eb1faa045c5d0901b232a2cea08bc0bb14d103fe00b806101762ddc1de814316be2a1c09c939b124e217c511874301fd043e05d806116ee005c09c80bb103e2ef405d89c714d217641de88ab0272129c28c83d907ae17dc493885f01ff0ffc1b08b3b03e62d92076c0bb00c22dda05fc0e5241102f62168b688177005409c80bb002e207c05e8cef275902f64e383690f7609ba05dc0bb03ea04e405e80bf002e207c0308377103e01845ba8fd50dd646544e38fd50ec203b41b0836500c22d542fc891f10b2248443a800b07a22844375881f0bde1cc40728d41022e02dc14b8495092e053438581871896))))) (q (q (q (ReplayFast.packedGroup 6 0x87402988570cee01f408786031a5205e43a8418980a6215c043821d0cee01f42e4855b03d20624694875102f234820c4c21d0cee215c2ad80870b9207a4301810f9a420614816408780a6350c42b8479043a193433b89a1043601f408682b11ab6021c223810f0c0605d401580b1039e062449d81bc839f014c043864d088e19dc4d0885708f2086c15881051ab506fe1448348837b16ec0df8106821f350c33b807d020a06240d281570ad21e840588e83069a043a0c4c197037603f42e4810f8626073a07ec563211e03f2082c53b205903f642e8558810f19340298d430cee268442b847904360ac46ad810d00fa021c74280431c360d3407e85bb0ea2125424b885d011600ac08281bd03763a9415a831681fb014c42b84790c9a19dc4d0821b0562021c74280431c360d346ad85b501fa4afc81640fd810e3a1402986771342215c23c821b0562356c10e807d0056043c0de81bb01fa1d44301857b0f49043e0298d430cee268442b847904360ac46ad807d005602bc0438e85043a043408783170576041a09ecd7f1b061c7c6c2410f9ab606942be902c810f014c6a18857085a193433b89a108f2087410d82b1021e356c0f28087004202bc0588163031216bc3c3926f051215043ae83b9027a0aec4d88602831311e46ad810d0cee01f41a881890b0606920c4d1b10b7612942e583cb258a073a043c677134211e46ad810d00fa00ac1a88103020a062415f8207141226dc043435188f240b46ad42b1821a014c6a1867700fa19341a880a900560d549258357201e0ac43a843578a86151409e905286ab0434708435190ae11e433b89a10436202a1a7ce230e3e1c84786434d8cee01f46ea434b8e9a061c3a885e5257d0ce66e383391aca36ea1a3c507031629ea1a0c77b2429046608c848d01410bd628480a0825700e4155412385ea17341554099921e420c25b895081230264048812302561b3219fc683205a0b020e2c44b014100568208014810f071c0e280868673044c0888d5c85a3122c168432f88460282073d29f01cd0cb62ca8a4e86574dfc05042d185a2028218dc275014108b61168a3a8143028418d882117110c6e18d8b69039a028218dc32b06360f5c1ed8b57153a2bea18dc31b165a02841978827170d0c6e05083390ff63ee44158827170a2e1c4d983fd00662dec46b8b7f1f2e0c6c1968afa86370cac05085e5144a2d5c29d85cb10562e141f881a90b76125c3038a170f521d840a5831b1a4e03bc3608b431f6a2c52197c32b0672296c3fd8fb901420f6443e803311ae2dfc7cb832f15f644342c9927d1ade1d8489e8b42865f071c050432b9702028419c832b065d0ce60e580a0865f071c57d432d91aa3e4452d8ecd16f90cae2f083c114b63e540758b7c863b110c9e08440860f10cc183431587e2444a0eaceed0c9207542ac84950885072629b896d12e6241c2ef40bd839202f2189c029039207a2186c02903d10c1e4088297a61a1f0a09ec0771fc103fe07f8bab0eea2f0207fc0ff039a0a5a07fc297027a071c07f413d995a320c1e08297039604f455542fb969e0bec69687751a450c160bb83bd03f505fe1f88a1d0e22094c0bf82c280eb0e148c391db00ea1a1a180c3a5058d0bfe05983b885ab0fc43e18d1281f700a407d81e885a34bf416882d51b390bf65e0877117590bee3b787711a490be6784871d1e150bd62e6803885e30fa44ad42ed8de6030478e42e385c639a2174c65d1e490b8e50b805122c9000633080008187030c0fe42e1992e0d8c65f42658dca27e2105c20d04160d8c1324281808e0a0216ec37327b90b6e73082db1e621c8479742db9cc20b6c38f8f2c85b71c7473042d38dd20b4a16cd29511d10b562348daa85a710bc76e42d188ea277a167c98d21790ace1e082b285930fb481942b9874a4b02159c2f11bf50a3e0e58a6684df13f4284826e84eb1a946c041fd84ea2bc40e381fc84eb0acc528828f04e90ace0e581fc84eb09d458981fd163220840758d0716490a3e2f18b1884eb07340fe418d8c16063209fc13f01fd07460d585b30b6e06b416e802a810f0a3c043828f04ea0a3c02181d084eb0d9c0218274855b07ec155817706d207aa0f6c1ed139d0aae02181e8854b0f04877429d9386079a032c03904e5000619a874f00ca1ec4000895f114e37e2002c00509e5054600281508073001401c4297800a2382060c00501810a3e0028cc684eb001455c4273800a2eea137c00519fd099e0028c5484cb001465e425f800a32ca12dc005199109660028bae84af00145824223800a2ffa10ac00517cd08460028bde841f00145fb420d800a335a105c005192508160028c8483fb001458f41fb800a2dca0fac00513c907ce0028b9083df00145d341eb800a2ee20f4c00514c9079e0028b9c83c7001466041db800a33820e8c00515d506460028b36830f00145db4181800a30220b3c0051935047e1be82cd002e059c8918922823b4a5483f406f8c02123200bc37d040e005c99982cd00de486c226841880df0b3400b93331f1e04742268181074e199403786a0823b005c7c79333059a06041d3820706fa41b206ec50b09f22df2025c0a9023a099a00bc017074e26fc025829d2171012e08f89be802f26fc05482cd2666094c1f48187002e0a3c6cd804b0d0a03749ca8d28802f) (ReplayFast.packedGroup 6 0x3b5c111812905be377c06780d5057e023c066813682f70f6c00e806502ee1ef441483050bd20ff446b8f97220e079c46a8f9107b6178c0da92b303dd059e41481fb031201940b1816702f605d40f7920f017d062600e817682cf20a400e806502c640e437c9203030e070c2f487bd02ce4124224818902ee49740f9911712da25e44ca81948313083c10281db041a178c27b84910b42196c273416780ca20a400e830502c640e437c9203030e059c0ed8ed70419059e032925d02c640e437c9203030e070c00e85e910521ef40c4820b222e25b40ca83630422064c0b3419583c608540c9c5e309ee2b3a0c4c06524ba00740bb81ef065202fa07cc19301f2084c17841638072058c13941758b8a07ba0b1c10b03860262085c82903f500761c48827055620a441381fb104e070c00e8a8d021504be0b28942821704ac060401d904e04ac414801d0baa0aac0e181fb018309cc04cc191053a095a00ec827055617a400e816f20721c4c11292290f861ef404c8857055e1fd4050863f018209d204cc01d0bd205bc81c8713044a48a43e187bd07e20b5c433815b0fea34a432088f281233bd429d8c8c803b209c155809102b6057c3de801d013103060cc829a803b1fc46ec85a7104e20940c380a1025617a43de8695013e0aa4222801d10364ddc1188ef304ea13f483e8df703c500760c380a10bd215ac00e8fab182609bc17680c11ee23dfc75f892d1b4902663fa8971013e0462048c827104a02843de853101221fd418f8971013e07641214091904e2094298852909e237640c385e910521ef42d387f10122206c1d783b126ee026433c80a102561a2c0f6809f0462225c13a86b70e5641f44a78df710be096c133887d04bd02466ec85a7104e2094298852902b6057c43385e91032007463786651f5625642da85b7088a1ac40488317251604bc11e4109a1a221f207ec53b12263bd40bc825081af1edc3d540d39d1615c47bd40cd8a3e146c0f440b38d6616ea057c08305a1021e2e28db90aa5007e88580a08013014c326807d0cee086c42b89a108f202bc0048603003e04dc0438447016605d40eb40b38012180c742864d00a6021c2238677003e01f44428790810f014c6a1885708f2086c05786771342007c09b807d0442035c06a84d1099e3a1407e80870a861d42043d00f2366052200fc6770c9a014c1108d430436215c23c8087003e038403e80af03d2386c1a680090c06034c22380cd0d56022c3a8849b13921f2c059877f1eaa06fc0fb40cd819a16ea070c74d021e299a069ce1b0ea203840458495257e00ac12e80d3021103864e487cb0eaa3d5424b8ce4803f002433b801f0e2e021c41581e8803f007c04381e9069a19340298e1b1a86002430180af043a19dc03e849522ba1d442a185810afa48ec1a4401f810e07a41a6864d00a6386c6a180090cee01f4223801f22ba033629d8750803f20ac38b4009815e021c0298d4310ae11e432686771342086c103801f019a111c07086a9131e14f400481e91c360d343978821201100263268053088e070c09b91a905161e440af86f5188e0022070c64d00a6086c42b8479010e02bc00f80cd088e087433b89a1021604dc8d4828b124a038423c8677134204dc0e18447040e00248b440e188f204dc6a184bf01c231f41d281631d06156419241638b0645a2085c21b015e042c1f891568217021c0f4834d0c9a014c70d8d4310ae11e410d80af003e0334223807d005614fc8a385ba819b19dc4d0807d09a212ec2668137107607a4085802a803f014c110821b10ae087404381890cee268403e8195019a06940dd81630282007a0ddc6771342069403e8557003f007c7f040cd8c9a014c110821b10ae021c1038189056e0af40ca81f7019a07340e581f902ca295452c833d14ad0336057808700a6215c23c821d0cee268410d807d03d204dc06681d70ea20a1c31683a0832b19340298d430cee268410e8857010e088410d80af040e062415e82b708f201f48ed8317034a065409b8fe1236615f42c2900f052e111a0cac2b700fa07a40ca8fe123da258c1838446832b071c03e80db037600842be81948377350c70d834d0396403c76585ba831311e43a6810f02070a3c0c340fd821e12f41a540af810e014c42b84790436088405782bf01fa1d34087818714ce34a403e80870396040a087ce23069e0be2081c02103d2071c08140fd8cee40b407e908d099a02bc15a82bb010e014c6a1821d0c9a19dc4d08105031216bc08781bb03ee0a243b141bb85ee0c5c8974189899a12ec2dd854124de3a1418b81a482171d441a692be815f03f4846821d00a6350c33b864d0c0606240dd81bd0976073c2c080af0bd641742dd84c703ed02be0298d43039e03f484681bd031206ec3018677021602bc1a8828924de0fb4471435180a6350c84684bb0b02180c10e83499d0a0fb43d242b18396061a0e7c677205906f6326885701fa42340c481bb08f219dc81686030cee01f484c8787145613642c584951f2506ee3018677205a1f4483741898c0619dc03e8884820b15f42c191b081fb03f42ab818900a6021c0828157021f350c03e802b1a5202c40f4834d0b75041603e80531a86062407e85571e5619dc03e87510162152a07ec21d0cee26840d280531a8619dc0c4807d0376043c08280fc821f)) (q (ReplayFast.packedGroup 6 0x285c687810b046e0092085c10b169e1dc46d8410b82164ddc6eb8d1b19861db46c88d7b066635c20bbc03f1dd208dc11c8d8b00820c2c83d8b4f1132042c4758d1b0eda10420bac1951e6d05ae348814f056105560dd8dac829f00140e58697037a06fc52f414d934a3a0c097c60b006f00dc00c88e881f7046407d84d6825735540bd8d5681f7407435585fe81f336bc7b5817b037606547bb8f491fe23d82072c6010231038e6d681951ebd02660e58098808301047ac8da703163d02064d04d217a206a060cde300b102fe17e8b52817b3d1c0508f7481730bfc2dd407583763d1a021ce9f273200fc6c9404180823ce40ca8d98808306ec10940378c1a10dc24d4029877e07f2012cee11de606ec6c04005800a00a4186802503fa055418981fb00720302002c313061a00e40bb8005006e0074420400582ee0014186831303f602e4020836903d6027c88c867b1bbe4064004821d1ff1010618981fb061a01040c8802904ae0f6c0f3803904e60f048c54041800a0c3401286a303f9001618981fb061a00e404c802503fa02fc0208841000a05dc05c80430bd205fc0c8400580820c4c1868039108207ec05f81e70052095c04f81eb06ce026401281fd02aa07948fd838500ea06444c98005048e03cc3a28e128087079c186831303f600e413983c1017e00a412b804107b607ac1b3918a808302fc18981fb061a00e413981e70052095c04c802503fa007412c804102aa0e240c880f303ca027c923862b02d607ba014c1c30619009601480bf004a05dc15580430be60642021c1c304ae0c4c0fd802502ee04ac14e8272804b00940c38029017e0c4c0fd80430322260405e8257006e03240f440bd81f61cc2021c31303f60f6401480bf008607a405e825701933edc0f340bd805202fc18981fb07b2010c0128187077e209439881eb055a03941fd8fdb11b21be442c9221103e1e7c139876f0fc5010e181831303f600e405c8273003a28940f581751cbd0096186802503d60c4c0fd8039038609cc0a68256804b010c01281e88087007401bc3030179009601b81e70e3200a405f8313103a009439882730df203947404037862622a2014c029047a09ca014c31303f603240f583670086095c01b81e90052061c1eb83bf275e4a3c46a88d703de3e447cb91f7223609640f985e904aa079c2f189c311be06dc0c8816501ca1c440a790ce808700dc0e181e8806f010c0bb831303f60d8c01b80c9805220940c34037862607ec0f5876f01c500a618981fb00520d8c0bb82ab062607ec014836302ee0f5c0e18257006e05d48764037813e04bc8b440298d820c4c0fd87fb0fee0f5c1df81f5238e0a9446a88d70b36171c92e81751162402c7cb87ff01f207e40c889dd049627cc150803711020a8c31b80a705e61bf4380892910d600a406441f98ec20c4c0fd83d7238e236c7ee88d51f22092437c825f0e4a00a40f581e902de23040fc4249862607ec1eb91c711aa3e4438c8df1061a07e60e1825723ee096207cc31303f60efc36083d7238e235c7cb87ff11b63f7446a902b054a05d492e85930b2e07d40fc865904b6064407c8249049a09747d983230ee61da40f588a7125624c44a0825f04ce07e41f8870705860b2c04c80e503d2141484f84e884cf1c9c39283f1058602640f486810379097e37c87270e4a13c433c8715003a079c31281be84bb0c4c0fd83bf0d820f5c8e388d71f2e1ffc3b088db1fba0a940ba925d02ee097437c872703ce47c40df425d82ee03e412481f5062607ec12d819103f20fc41618099055503e60fa831303f61b041eb91c711b63f7432c83bf11ae3e5c3ff900b11aa0a942cd85970fee09c407c888104da00dc179863704ba18dc0fa81e1112224a437d81e684bb196448a892920c5096e36083d7238e236c7ee8659077e235c7cb87ff20160a942cd859711aa1fdc4ee8df3049627cc01b88810c6e0bcc0f0889112521bf4353423d80720c3210cc86f137a0862112c60105a1088e2e787ae843b1494293830c843729fc7b742159e863d6c0c58da88427367c0c08da6842317944a8420f80460cec7ff420d801e1112105c16f037e3e0a02ac055005505ae2f1853702d607141b6924083ef07dc7b140bb837a082a010c0130042150c05d40e787d2039a04cc03904e60b940fd81c305ae0262105c16f0e55081e1e381fc840b05bc7b341ff8c7e37aa0b6c42d02da09442af8495012a205a0fbca411f0107b6023831c83c729641598a6a83b72e2c5cf89b3174507667b18f6d03023d2a0ebc5c9195d03362f280cd219d028623980a0839f13fc05041bf89fa02820dec517014106ee23880a0836b11bc050419988da02820cac46b0141064e23480a08317119c050418988ca02820c0c463014105ee23a80a082df19fc05040d381a63d720b3c8c3067d02ee2f480ba823b1fc408e404187ea0102078c0f10315058e2e38ac081730fd405c4151830a0f3a09bc5d10681018e03182e8818f1cb406341298c3a0a4a091c5e902dd045e410812a8217048c9bd40f987ae16b2074c1ff0951035600789da819f25ac9d58118819b17242f28f0f0a764594339856111d2003c0ea408f822e03a200ec827003a0c32032c4ef0b3a13aa00ec10b0f7a00740a8816302ce03e4414830500ca40e437c9203030e070c086817b0302) (q (ReplayFast.packedGroup 6 0x18c49798a5f18a206fc7b64035836e096c05f8245033a068c0e3813f006a046416884bb0c8a13442188453257e00ac0d691b10b021504045898f0d5a02d40038106806b068c0ce813f020202fc0d08131036e1fcc31d8229046e08cc1be83851a9e00d4149858d012e2054018898d0d5a08b201acd4f263e12747f8845300aa099439c8c511df63b8c6c38ead006a3a6202ac24504b6150475285bb092e12fc02a410184aa040405f8245033a0684739826d0a7606e47104101870a0674098838d017e091408a81a306c2071c0db837d020218ec11b8d4f024a2054018898d07a6125435683e2824b04542c686691fe249bc0f780fb08a6467c405411584b64c2a080c11909a2191425d82d10dee096c122898f04d643d409587590b02040431883d5024a045417d81bd1b9109ae16881190c8a263c122825b09764afc268813f08a610c4045802b23221ab405a8759020d02fe00e80be848326cc53540bf84aa02fa09fc30f264d031e0f781d30c9d02fe1c281a3018e046432286ed0d5a40fc37981a1038e06dc853825d088e34fc05f82cd060209aa05fc1c70346031c0db81190c8a0684853825d088e34fc0099233211a1bb4356903f05a21bcc0ce836102621adc010860304820a0c05f8a5d14ce314452f8a5309ee1c0c7b940bf84b634bc6f283d5024a0454641813f052e3f0405f42978b2643fa08acdbd1c5604546b440c798da068c0e381b70c76031c37682370452187416a8107052e202c52e4297820e202c5338a5f14a613dc55e41899eee3dac0c98f6080df01bc79d8f3703263d12037c06f1ea606247b3406f830206d47ae400580de0012033c0670009013e027800481cb03940024295a0ee0012020c041000903ee07d800483db07b4002429386a600120ebc1d700090a3e7e980048423084400240cd819a0012145d01d00090a267cd8004850f22340024275863a0012139c837000909c6171800484df0b4c002426d9e1e0012133cc990009097e50b800484bb4594002425b8bca001212cc5c90009095e2f3800484ab2084002424d907e00120e3c1c70009092e29080048493146c0024247904e0012122c5cb0009028677080a11b0108fe3008004847b0c54002413d9dfe04f4112c17b1de5087600285e50fda024210ac3f102fd084e00285cb0cca3eac2fd8716841f182c222420180e23f820fdc2cd048907a601f81e914b907e6244832a83eb089400241f3a1a600120f7c0250d4107ae4c680fc83cf36040ca8ee88383085c0e0408190ca02020e5c07710b902c600380ed0b0101be05880a90685019e2a18352809f209c02781cb14d1013e1e0932911aa3e447668ba080430df413d81c30e76114438b86b11f7a1f4400283ed004217940c292a500ce351c0518601127e0a04024804f00de3b7414a822703cd07a617a803f14cd079e93a82e7162d07860d681ab0055077e93a81fc8387070c39d41d5837a06fc43841c3830a215c3e881c283a700947f141cd82320754095c12b1a6d070e1be835a836f072c00241919946009411f418b87ae36220bfc0251e2d03ce55a80f3152104960928506829f20ac0024131839a0012086c25324560b02085c1c51eb9040e0128dea816702e405940698bda16ea020c5cb207900fe0de80dd172500e671b87db1c690096012863f0d2e043401c82270456215c08540398c8200940868e9f007218fc31d863d0d2e182c0208f1d1e7e3dc475f803f20f622447d38069208630b46d28e271fee079c4088f7e80d30094086863b008218fc34b8103008708e47794041821a00e401286410c7e18f43488697032231bc4088299008601a4020814e80d33b3c7888f15047204c2020c04100d208e40c5821511220cd4330820080d33b9c77e806901331f6c0bf40419df608e402040438d220644637829910221904012810d1d3e00e431f863d0d2e1a54305862920864eac474907d008636cc2b5805701320b340e981c3113e228c49a891703be07840db8f211cde3c8c330874f06761eca0e9ceb11d82396c76187db066e0daa0e1c1d30406198479183331d1100067098dfd1c56000471641918c8200940868e9f007218fc31e86910d2e1a5430586290322410c61688e920fa010c6d9809903863af40f38e131c5218bc6f341e780c63daa0e1c89f126a33c413081e103be3c640dbc30b2706373a0c8c0250c7e1a5c779823902d5042e0858ede829f3aa40a782391aed062e74f8043008241ec7888f150263062c6c6410d821a04c430081e8830f0e9485b413182621a5c0c38857044e18fc18d418780721a4434b86950c1636cc04c86010e9105fe6fc83350cc21d3c31a4125824a0c649478c65160105de5f58ccd196e47bc66241759e963d8c0c58db0821b1a4434b810d20c90176330820e80b7017402d8e5a82d73cec6d0818b1ea5040e0818f3e829f3acc0c58eb8807308dc01c80251de500e634b86950d221804298803907162102085cd7f03163b9a081cf5703163692012c14f0d221a5c0128b9301ba040a000c7db00010096348814f0c7e1a5c305816b14ce009408590431b2a30b40898e188217009431f869702ea3b8411c8d94804b1a5c0c081bb0d2a18ec31f84f10d22053c0b58a67039e346424e86410c7a182c314802502ee3a5c11c8d72804b06ec0e7818709e2410c22b885720fa) (ReplayFast.packedGroup 6 0x2e4a023c8c911f604440898bd11abe1c746b0402d8a760a3c12e802704b6025c0f681d7017e04ac008800f09c61562013c53b04b6009c98f825d051e025c21c80fd017e19cc82181cc804f14ec12c825b033e065c0af81571dea009c460842d02da283c08c402784b6067c29d8097025604641088437092a07aa000c25b029e007403c806d000214ec460937104ba025c8d8819f0255000612a8027000200b431d86450232067c0cd860b1a8e410a013c0010c761914002c48500dd000603c801d004e00c40008819000a036402390110b1a0a2c0cd843103fe0b42023c1c7036e34fc03c80d9001e1b5c036814f0cde263c38b875f074e03a2002c07904b600c40368005131e150498b80ec800b01e412d82450062071c0db90110b0e163495f8541020247b2000c07904b60914013803100da071c0db823d0c62041c1d682170ebe49bc00292bf000248ec8f68060800b01e412d85b5097640448d1866902310006013807901b204c412d8245003a053c018806d0c620eb43af926f07aa0ec40db81c7047a041c002805b005a15ac2dd828b0862014c140804702ca15f4168866b0002012419c8084809300e407c80491b9a3d4c6d080f51d79012626f81d5173d00e601c8e14800303c40d888871f2e03dc02280011d3d01160df81cf14cd009e002813100f200740a7802d036e0f4c3778fe9092a1ab413d8027001e011404380b100a204cc0248d08816301e41228045001e04c400e814f04f60f4c01681c7036e34fc043881507c630346a782eb01360b2c0d282270b0a02fa043c18d047a0bac2508086808b01148d48e8501f5021e0c68190804f04c412d8079048a00740a78495257e09ec35683d3031a00b40db8027022a395c60683f1102a0bac04391ed005616340d292ab2085021e0c6801909420642002c13104b601e400e814f00da016c01681c7036e1adc43381290e36045429a813d003204040c68fe9027e02c40838005000e10842bf80a3010d02c60a786ef0d5a3fa40c680190b6e16d40988dd900b600b40db80b51cc602c417584a10cbe15ec2be8df70146382440580f28163096c03c824501620fc416382cb044e121209fc01d029e07bc47490f500dd040600c8100827b01e4036871b0252219c8f6802b027a49bc0188060827b00b403c806d0e36219c8f68131003a04542da853500b606dc35b80db0516108487a873f010f06940a5808503fa04f409f81b3010e2dba09fc3db1f6e3f042e28b98827b2de47db8ba2810b29a452c8a6b010a298208ac07904b603b605c801d029e096c8f6802b0b12114c09c809721ea046205cc245035a3f5a036c25b00f2091400e814f005a06dc321880500da3c7c37b8eeb0f26219c1e68541022a065c0c1832103e248ec0158e71235a02e2036c25b00f200740a788050c8614ec07e87cd1cf6219c554816104a2025c03681cc80f301e40988b6b026201e45b68079029e04c45ba805b036e04c40a7807901da1ff459582550de60b3477940ed81da29745c9850519a503b60768a6709ee2b0a076c51109f2338a004c00903f501e602d83db003a053c35b807904aa03b40ed80eb0bc63b34443888b1f223e5c80688d506221be44c88bc107fe0d9c13d8b6681db0f6c36483fd11aa3e4491281da80f306dc52e814f14ce016c1ed82550481016e0e381b7149e016c0a781c70262095457c8b0716160f0457e89b3218a0f5c37c827b15ed016e0e381b7149e04f4122805b003a053c09881b704b6068431d81b5027e114c7f880ed0b1601e42dd828b07620edc7f78d4f044e1a2414282cb131e466c50f4079838e06dc24b84bf10ba01e41188d5a81db053c00e81a100b604f431d81b5027e3fc4122802d036e1adc12d8083034a06e407685ba8373464c684413f848a096c24384bb09a210c409f85ba836b096c0cd845b0b11068609e805b0146096c08c84d1086246c409fc1d11a5d04f612d805b003a053c04b80bf027204ac8d881188273096c85791a2817f0a4c0cd82d0812f096c0f781d304f1016e00e814f005a071c09881b70d6e14ec05f809703860954580805b14e62fec5fc8bfd02de1db40de8f67023a3db202dcb0100b629ec53e8125831629c202dc125181e307c60e8bed0a0a016a092cb010b8a0e8c4ba8fdd160e02ec58440bf838e14ec580801d029e00b40db86b70b1e09545278afd160e2c2458585c70a221db47288f98812f150429d801d029e00b40e380970af61144229926f1e3e02fc22d8139161102fe098801d029e1504132853b24de3c7c2bd857d0b6e16a401681c7036e096c2b58b09027218ec50f80b104f60bac2508df726f22fa4538850517c9025e2a18541029e071c0db80a3090e0b442688431012e060c2bf91ed017e0406937923b0246041a05fc5b504aa17fc72986ad0c6246b405a40978146121c21081c70a762c042a08535003a00b435b81a5027e052c1328b0916161db4043408587b600ca02dc3671e31015629d828e806b3db47bc81b51e9500b60a7819d006a00b43f980c6805b00d405f81a302320b4409584bb042243d400788e9003a00d40d18119026206dc08080bf025612ec10890f5005a1914168825b236215044c782450b02299c0ce81a10ca219dc09e80550dd60bac14c8a5f037e368402d808510c63e9c1018ebc80ab04648418a670f26)))) (q (q (ReplayFast.packedGroup 6 0x3ce0a78c0a81e304c45b540ed84b2157a074c2450391037606e80e3848e2dda06ec25704aa2de44ba88f716da058c05b80dd117e127400b82cd1cd62d545a082ef06ca038c37c89b881c71afc4a3910881bf2db447e88f51f2e038c06e80de81c7038c0fe825516f2058c2d080b71cd62d02071d21701bf09545bc40dd96da3e8459540db836e127457c911712ea23dc57f81631f4202dc1968e6b15e502be0cd80ae81af053c5df40cd829e2e7a028c0510fa901ae1e0806a8183068c16840bf836e041a05ec1190402121205ac5810ec9009e0db80268167355c6a981991a6d01be11f806e8163095c97b40ad836e036a055c25b08a631ca053c245011649bc6f740a587822d9a050c1052141026e04d8efe808f121c023409b844a360202fc2450ea2022c00d849525c100ee05180a50076091c0a781b7002a068c77f81931dd20d7422e819b00be37dc04d80a0814b08fc779403b836e04c405280a30ad612040d1819f029e066c720840f03a61fac11a87d704563a5c7688bc900760dac778803b06120dac44e8eac814b00545af40a1957606f4665409f83c6293a04dc1a306b5025e33481ee807b05bc01e408f8262021e0db8b5e80f304c452c4075833e0a1a036c24509b1019e12d817c80bb2984042805c80c32c0402eca7d14e6049453d40598a6e329a028c53d0ea60a1a016c02d0311009e175804a804705c453d4011802208fc01181951ed10046008823f01c63d5a011c011047e038c6d24011802208fc0aa8f688023008c7ba80510022356433493ab10aa41f4007935d042212dc02c8ff1049a009a028c0231e9e19a483e8e79275615ac42b8eb7002209146ac8051049607bc3eb80590b023dfc02e874f0fe23d4202cc25b01ae125434a808a80a3018402c4011804601646ac80111e9e0144030c0751e7d01460db87450a590046749825b00a209d4008800f11d2138c305843f0ab209c202cc0231b2e36d431f866900b2469c22140598cd218fc6ac93ab10aa215c616800f1af2359c2228211096e12f46d2821d1abe044469e80a7127236da011cdad00460182028c14d0689008e0bd8f6900a2117476390a1217a3a4c7198e8d1efe131471880230182374a028c17b1ed2356412d805104b214ec2dd84b7025e3faa028ce4310ae3b1c0938dd304b615ac6ac8245096e16ec2c0857d1efe3a3419d802311462294772886902e601647258e3100a2083c61640639212115c305820c80c319e405e405b83ce3bca02ac8570219014e33281ee809f3bfc6c081991dd1012e0508efe808f05ac0238d9503023672023c16b032a06ec79b404384ae00fe1238214807b3b147bb829f1c5d00e64088f54806b0a440ef402d9cb21c7c38e8f74802b005411f802c802b08fc049861b002a028c0e1809b0336068c0cf8131000200d4739858d0526019c8418eed0f0e00ac19380ab01a2095440a822c806b028c049861b0136066c0cf88e9019a083a016c001002a028c0cd825b182604e42c44015847e067c051809b04ea01540e180930336068c0e38131003a010c01c8015006a219c016802b014a3cec78c8e491d0e04ec01f8c01197e23e40b4821f007a3a7a01fcf6702de053c5c940359e322dac02382e0802b028c021803f04e6067c04d827500aa00e400e80010386024c0cd81a3026200d4016806f05b20c9c1178014806b1bdc01a80ff1906011c0ee8b8c808f0da44974035806a3ca47268e8f046a08ac7508ec906120ccc63c4043803a00040cf80a3013609d402a81a3036e297402181e904e60b9c06f898b0dee31447a584a31ef9010e0cf80551e76027c01c80a3065e298201cc0a301ba010c0518093007212744cb904100dd00e6051849d132e000401c804b05cd00e605180dd093a265c04f80391d3e3cec023885700dd011e24e8f6b05ce3af471280df00c609849e140398146037424e8997043e08bc3a682c5157a043c638832f1dbd00b601680378cd200e2016c02d006e182c31f93230346121c01cc14f03dd00de0a781c7036e00b443380270002096c12a80370b1a161c0ce819b030615043c983270072420c02340398442095412d85870a821e4c243908d18821e1c8cf80d104621a3416a880b14ce07f4024814300721b04047404994f62bbc0278aca806f095443381d3070a351c0518183006e121a023c231063500de12d857f130a0c9c84680b9188100b6013815b0002096c0db819f032e0a4c2c685a90b6a16dc3338811029e031c243863f02b22434223813523fa4e0c3c34027829e002629d825904b6009c004819f032e057477a8e730ce600b404b812b039a160408c803704e100b600481971ce6096c77a815d02be067c013800108a615a4016811908660562016c1ad0ce6096483a825f141e153c0964009804e14ec000825d051e19240168435001241d41338e7302b247b2004c53b051e00b421a825d04b2096c05f847d08a600244bf8585232206942ac849912aa09542bc400984ba14ec1478649005a02fc228845308fa10d40138259038e096c0db800104da06740c291ed035a156424c885d015a04b4045877f0eae011c5338a5d0012407c16d887109ee3962004c25b07e202cc1e98009059a0a42023c53b04b2096c6ad804707e2001c05982af07a609fc1214047a03e1284023834702ee2e846e284f90a0a) (ReplayFast.packedGroup 6 0x15f440d83a5075e0ec400a80e521060284562400f801e004c00a814f001e002c01182470049004e011800b047e033a007c023000a002c0318257000a002c841802b04f600b4009800f01b210ec033807d10360ae42618000805b06dc002800b004601e412a83f5048e11143058c2d12d20172015c14f0016008c00288192082003c015844518de0b3402a402b829e008c0059041048e01c4012c09701c9008e1238257036e053c002800b04aa008c015817f03de047401283ad074a0ebc30b87f918a200b40ec8175047208d490e8186805b095c1d89083009a0ae48d884c300020032015c1f5029e06dc0058005005633447b2908300460954533823f033600540cf8a63064e31440fb8811005900ae005806e80470014005823f0182095c0a7817f034608cc11b83a5075e0a340c3804d0996011a002c257029e002c002802301224eac123817f074a0ebc015823b046608dc146818709961344023402b84ae053c0db824704aa008c00581ef00f20fd40028053244205fc1d680310ae60244531867923aa04042f0823f020e085c33593ab14ce042c4f1803d050e14fc0158057012606940b288df10e207540e28f5b1d7202647ac403d832e15a40cf807e806307940af82628047091c12b807900160014018825500a207d442b8e330432032482683d507da0fc40118f9111aa042c1fe4023829e06dc5338023007a2a5a028c14f036e298c533896b047e066c10d80d3008a05bc570403184ae03f2002c14f048e001400dc23f0011001612a82470016001400d90bd00de39dc2aa8257017207d40cd8eef0126322200dc14f0fd6074a002c23f029e095c0db800b048e074c40a88111412001421c8437059200c416782d10036014429f81c723aa024c4cf405180ea0b4200dc14f03a60b440cf8050800b095c12f80c90009002e12b8249048e002c216801b0072017c40a9031245e30d43ea853d01d9017e005842d0492017c14a80ed04461b5c374853d0a7e0364068808b00560254753405f84ae06dc02f881b07aa48845048249001610b400d80890ec200e4531825501463a9c045853d261a4c740a581b700f2042c1fe88d500d23e4407791f714dd01a60db8a5680bf053c124800b085a006c0448819017a084c12987c3059a14f40b3931d033e07ca01cc42d048e092412a80391022017c03480730113182c31e922c80e71e540af82dc80d3053c4f6901e80bf10b4124829520aa1ba449e403984ae0fb421682491412206c4d882c90f9e40c4937863d0529006e0a7800b048e0924004400b84ae0914005801b257e49c4018842f04ae006c0058039048a4afc93887c71412092400a8a350231006e12b81b70072282400d826f0592091c12a807907ea071c02e401b84ae002c00d81ab0492017c30b85450ea2403c32f405f84ae002c00d81ab0492017c807808880bf095c0db80391412002c123825500f20fd40a380690c160b2402f83f300b9017e12b8039001606ac40d8277245e017a034c249011649bc2178c1280bf06dc12490312466038201cc1b70016006c0d5824704aa0914408881900be01a401c8a631fc20234039814704ee103a039c2570016006c1228249102201a401c8fe104aa091c40c805f035601ca046c25700363f840d58249048a023201cc257257e05e401c408d828a01ce8ae900f146a0012034c257036e0954123800b1022206402f824904de1e4c053922f0cde121416880690f0e161c531807318a2066c0fb407383360522034c257036e06ac12a8245097646c495f8141028a051c53181f704fa4084628405f829e407c98b929f0ded002e0a7807904aa091c124805f00d2071c00584d704de342435b893d203e2814086400b838e01a440880d901a2002c0154069838e095c03480b900be092439f8119004a01ca034c05f0492304c374806880bf10bc046805f00d301f4910807280bf023402f84bb085e09140348072811b095c02f80a9011a0b341cb408d885e02a43e182531032017c36b86b7086201e412a82470b6e1d742a08a05011a0a0c0b3810f0f420432054c14f036e204402f84bb0dae091438b901f1f5619bc936810f0242041c2c6854700d101f6018912880bf10bc02f81c700e50106015923b01520102039c257036e01e41fa824704aa2824164805c80db094c10482cd0585017e218842f04920914408806d0c3a185435780a701a200ac02f800b00d2063c2a3400b836e091c12a807907ea002c02e405f84ae06dc03c8255085e092405380d108620fd41238245015601ec03e821900be0ed40a9805c80db053c0db881908620924039866f0e2e044408981cb00ee467c0364113829e01cc21888190cde1c5c129923b08a60b340b3411184321e840e04073821e071c039410f903210c4124821724761cfc12b814f05a248bc38b8253059a4662039c1b7049234cc039919f10ba01b2039c1b710224aac039840f14c504360db8a6b036e314408587ff12f2217c0db8a4f14d24ab452a410b836e4b1a084c257048a09242168c1302da055c1474105836e297a080c14f036e299c53a8a7d14da1c0c022810881ff053c12b816f02fe032408540b383f202cc8404079836e01e2011c1b7004503e612a811e81ab092406a40098262002207bc2492349010e0a7804281eb09644cc4021829e0082034c1a900d1)) (q (ReplayFast.packedGroup 6 0x2bfc007825516160034394872b0df21b0425481fc801b00040048003000a002c57f800f04aa2c2c33c80a301ee2c040c58af706fa031405788c8800f0004004800500162bfc007824504aa2c2c01f802d000e09240068679014603dc1688b0100ee017c0c581e1016a2bdc1be88c8801b000412483f10016095458587290e561be435b86c103fa01b40204007848e0024000800507e2002c57f800f04aa2c2c02d816f000e015c35b8729002a070c09192050df22bdc616823d07ae0d9c0fc898d251e10dc5804005800200240058aff001e02fc5798049000a082c1248e24800b000412a8b0b239a253a001c1c7048e002400080050206014c01b8003001a099c0478f6f1ea61e9c0e280b117c900361238131000a00dc029800300d2066c1238005000600dc023935d009a00fc01d40058002071c028800a8007000402a804501e500060048003001a00040b78025001e0074002801307c21c0c3948945128e3e44458902b1f2e345c153801f00ca05941c9808f089239cc098825516de42d45bc4007848e002407f808e800b0fc4123800100ae003411f805080070024006800102de0094007801d0bc600f44458fdd0e521be40088255005100060068025003a178c0018001009e0f6c0308f9503fa009c1de8255016e39ac5a94001848e000c1f8800d004a06bc098800101e200e437c825516f2008c35f85c703fa005c16684a900da001c5aa8d4f00420f7c07a81b306623e5c0024007848e00240478025000203c4098800307e2003401c86f904aa2de401181fd047a005c8ea82cd16aa48f49908d4f00ba27f45a04001848e04c40068025034e092412a8b790fee000404780a3000e07f410380190d8200c45b781b30ffe02dc2e280e8800f002400182530002023c09883f1014603e41668b5502ce30bc0f98b6e8003091c0048131049209545bc8003004a001c0008b6f0b8a05445aa802b110e3e5c48c92ff216a2d040fe83bb0971000e0088013001a00941f0800f0bc61ff4981804b224e009c001802f049e032c4368080802704c45954011801a009400e85e300c23e541c983bd224e2c9c08b8b3c801b002401281310022013c0fe803d1f222354956801300b2006c12a8dd901ce003401a4059801200940988011007a3e4446a857504aa035a018c0250062009c439839b071e4a1a01cc025003a178c03390668053002487f8f9506ce00a499980a4804b04c40124033885a092498e856518261d8435b8d26804b0024012806b0ff603340fe820716da1b0439e83db112a016401988d711b62d1c5cc8f971fba1ffc91f805a804b091c004806b0ff603340988b6d07b60f0402c9329006623545cc8f91047e001c5cd802523ee2cc45ad83f10072015c028406b84aa2e8a00cc2470492001c216806b01aa454c07d8019015901ae124842d02123a9c09b826480a3002402a82048013071c00440438922014402140098012091c0358ba100c209545e0406b848e2c22034c21b0b1a021a002c0dd0009019e06f800480c7036c0024061a3de001202fc1b7039501160db814f0089007e00f800480bb0274002405b8176001202cc14f03b5015e0a7825702fd01560de800480a7053c0e9405181860012027cfb70009012e49b8004809306dc08d40438966001201fc1b71a7d00f67668004807737240024035836e3452018ca21000900b60db845880574c54002402790a20012012d27f0009008e94980048007000c0024021836e217200ec0eb0009006e0a78b628027053c5a74011829e2dd2007c505000900360a78005177e01ac59c400b829e2c1a004c13101c5001e0a7801a800b04c40db8a5904aa071c0a781b714ce001452e83f5013d00160db8007000a10b403c824704aa0fd404281b70012298c003824700f20fd412a81c700920014216842114fa01645804009836e001c03c824707ea071c002842d04aa00240308151004100260db800700f2095412383f5000a10b40424005829e06dc03c8007048e092412a83f5000a071c0048001051201743e881851ea9001600380a3036e0014003824904aa03ec9c19152800f08fc0e3814f048e001c004814f036e299c03c800507ea041400583f110320bac781870314a5002e0a781b700f20fd412a8247020a298c53380ff0091001e0a7800b003a003400380c701ca053c0db8079000a002c00e81fd020a0114007800d000e031c1fa9083047e000404d8e9f00220bac13481231b9a4e0c474400f829e002c00e800d000e031c0fa400d802a002e0a781b700f20fd45338a6304aa071c0058247020a01241f880fe801706dc0a7807907ea001400582eb0075002e12b814f000a01e41fa800b001a03241f88063004d003603c83f5000a07d4005c257029e4eac006400784ae053c002807907ea001c850819b00160036007800d007e06dc0a782eb063500360db814f04ae091431f8043001a0bac6a7908100b5003e0a78617048e07ba005c0072142066c0fa4007802a053c12b807907ea001400e800b048a001c0e9857f01660b42003c14f003a001c02981f4800f095c0db814f00f200141fa800704aa0bac027831b03de420c026818d0069002e0db814f04ae0914041807b20fa15f447490410246206c17583b1002a026c2dd84b7009500160a78257001600140118247012e00ac00780832142) (q (ReplayFast.packedGroup 2 0x217c0028af315fe018c0218af5002e33d2002c001001609545858d0d0006473c89540038002002457e8255161600144a3894f1f2e217c8dc8b01047e000c019815f07fe0da457a40058012000400283f100162bfc00782551616001c006824900b605bc360872903fa1be4254400d8002001c00283f10016) (ReplayFast.packedGroup 0 0x1c70262000457c8131000209540058b0b1a1a000c24e912b12f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35581 : (runProg 6 (evenMask 217) (s35581,get4 s35581 0) p35581).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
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
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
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
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  intro h14 h24 h44 h64 h76 h78 h80 h84 h103 h108 h127 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s35581 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3181 u64 64),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z958 u20 20),Z4202,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5282,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u128 (R u80 Z2481 80) 128),(R Z7107 u24 24),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩⟩,⟨⟨Z141,Z3427,Z141,Z141⟩,⟨Z1135,Z4800,Z1135,Z1135⟩,⟨Z1854,(R Z5600 u103 103),Z1854,Z1854⟩,⟨(R Z2652 u20 20),Z7365,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z347,Z3686,Z347,Z347⟩,⟨Z1304,(R (R Z5066 u14 14) u78 78),Z1304,Z1304⟩,⟨Z2038,(R Z5792 u103 103),Z2038,Z2038⟩,⟨Z2794,(R (R (R Z7668 u24 24) u44 44) u108 108),Z2794,Z2794⟩⟩,⟨⟨(R u76 Z546 76),(R (R Z3979 u14 14) u78 78),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u76 Z1449 76),(R (R Z5151 u14 14) u78 78),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨Z2232,(R (R (R Z6822 u24 24) u44 44) u108 108),Z2232,Z2232⟩,⟨Z2984,(R (R Z7830 u44 44) u108 108),Z2984,Z2984⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u128 (R u127 Z3293 127) 128),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1019 84),Z4426,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1712,Z5419,Z1712,Z1712⟩,⟨(R u113 Z2517 113),Z7140,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u76 Z185 76),Z3501,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z1169 u24 24),Z4828,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1931,Z5633,Z1931,Z1931⟩,⟨Z2675,(R (R Z7549 u44 44) u108 108),Z2675,Z2675⟩⟩,⟨⟨(R u80 Z384 80),Z3761,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1354,(R (R Z5098 u14 14) u78 78),Z1354,Z1354⟩,⟨Z2070,Z5845,Z2070,Z2070⟩,⟨Z2852,Z7709,Z2852,Z2852⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4044,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u29 Z1477 29),(R (R (R Z5169 u14 14) u78 78) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2305 45),(R (R Z6856 u44 44) u108 108),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3003⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u128 Z3316 128),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1038 84),Z4652,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1760,Z5459,Z1760,Z1760⟩,⟨(R u113 Z2552 113),(R (R (R Z7231 u24 24) u44 44) u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z260,Z3575,Z260,Z260⟩,⟨Z1195,Z4850,Z1195,Z1195⟩,⟨Z1961,(R Z5682 u103 103),Z1961,Z1961⟩,⟨Z2749,Z7609,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z441 65),Z3820,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1383,(R (R Z5116 u14 14) u78 78),Z1383,Z1383⟩,⟨(R u109 Z2121 109),(R Z6122 u24 24),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u128 Z2881 128),Z7745,(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨Z776,(R (R Z4145 u14 14) u78 78),Z776,Z776⟩,⟨(R u29 Z1504 29),(R (R Z5190 u14 14) u78 78),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2331 45),(R Z6974 u24 24),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3033⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3341,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1095,(R (R Z4761 u14 14) u78 78),Z1095,Z1095⟩,⟨Z1818,Z5546,Z1818,Z1818⟩,⟨(R u49 Z2590 49),(R Z7333 u24 24),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3620,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u84 Z1240 84),(R Z4880 u103 103),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z1984,(R Z5727 u103 103),Z1984,Z1984⟩,⟨Z2775,(R (R (R Z7645 u24 24) u44 44) u108 108),Z2775,Z2775⟩⟩,⟨⟨Z505,Z3860,Z505,Z505⟩,⟨Z1413,(R (R Z5133 u14 14) u78 78),Z1413,Z1413⟩,⟨(R Z2184 u108 108),Z6727,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2946,(R (R Z7778 u44 44) u108 108),Z2946,Z2946⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z4167 u14 14) u78 78),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1567 29),Z5244,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2395 45),Z7057,(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R (R Z3073 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u128 Z3197 128),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z968 84),Z4318,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u128 (R u80 Z1648 80) 128),(R Z5287 u103 103),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u49 Z2505 49),(R (R (R Z7111 u24 24) u44 44) u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3463,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1139,Z4809,Z1139,Z1139⟩,⟨(R Z1868 u108 108),Z5606,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2662,Z7375,Z2662,Z2662⟩⟩,⟨⟨(R Z351 u103 103),Z3716,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1321,(R (R Z5070 u14 14) u78 78),Z1321,Z1321⟩,⟨Z2042,Z5811,Z2042,Z2042⟩,⟨(R u127 Z2815 127),(R Z7673 u24 24),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨Z551,Z3992,Z551,Z551⟩,⟨(R u76 Z1455 76),(R (R Z5155 u14 14) u78 78),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R Z2237 u108 108),(R Z6827 u24 24),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z2988⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u128 (R u127 Z3297 127) 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1024 84),Z4494,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1735,Z5428,Z1735,Z1735⟩,⟨Z2522,Z7148,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z221 65),Z3527,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1173 u24 24),Z4834,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1942,Z5645,Z1942,Z1942⟩,⟨(R u113 Z2708 113),(R Z7570 u24 24),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u80 Z390 80),Z3765,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1358,(R (R Z5103 u14 14) u78 78),Z1358,Z1358⟩,⟨(R Z2077 u103 103),Z5864,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z7715 u44 44) u108 108),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4130 u14 14) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1486 93),(R (R Z5174 u14 14) u78 78),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2314 109),Z6861,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3015⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3320,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1042,Z4696,Z1042,Z1042⟩,⟨Z1765,Z5499,Z1765,Z1765⟩,⟨(R u113 Z2556 113),(R (R Z7265 u44 44) u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z269 u14 14),Z3582,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1199,Z4855,Z1199,Z1199⟩,⟨Z1965,Z5700,Z1965,Z1965⟩,⟨Z2757,(R (R Z7615 u44 44) u108 108),Z2757,Z2757⟩⟩,⟨⟨Z455,Z3829,Z455,Z455⟩,⟨Z1400,(R (R Z5120 u14 14) u78 78),Z1400,Z1400⟩,⟨Z2136,(R Z6449 u24 24),Z2136,Z2136⟩,⟨Z2885,(R (R Z7750 u44 44) u108 108),Z2885,Z2885⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R (R Z4150 u14 14) u78 78),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u93 Z1527 93),Z5219,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2356 109),Z6987,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u127 Z3038 127)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3357,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1114,(R (R Z4765 u14 14) u78 78),Z1114,Z1114⟩,⟨Z1824,(R Z5562 u103 103),Z1824,Z1824⟩,⟨(R u113 Z2604 113),(R Z7339 u24 24),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z308,Z3637,Z308,Z308⟩,⟨(R u84 Z1246 84),Z4887,(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨Z1999,Z5739,Z1999,Z1999⟩,⟨Z2779,(R (R (R Z7653 u24 24) u44 44) u108 108),Z2779,Z2779⟩⟩,⟨⟨Z529,Z3866,Z529,Z529⟩,⟨Z1426,(R (R Z5138 u14 14) u78 78),Z1426,Z1426⟩,⟨(R Z2188 u108 108),Z6745,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2953,(R (R Z7798 u44 44) u108 108),Z2953,Z2953⟩⟩,⟨⟨(R u84 Z922 84),(R (R Z4171 u14 14) u78 78),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1590 93),Z5254,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R (R Z7061 u44 44) u108 108),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,(R u128 Z3079 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u128 (R u127 Z3242 127) 128),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z972 84),Z4374,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5294,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2509 113),Z7119,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u84 Z173 84),Z3488,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1144,Z4814,Z1144,Z1144⟩,⟨(R u45 Z1873 45),Z5614,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u84 Z2667 84),(R (R Z7381 u44 44) u108 108),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z357,Z3724,Z357,Z357⟩,⟨Z1328,(R (R Z5090 u14 14) u78 78),Z1328,Z1328⟩,⟨Z2046,(R Z5820 u103 103),Z2046,Z2046⟩,⟨(R u127 Z2822 127),Z7689,(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨Z557,Z4006,Z557,Z557⟩,⟨(R u29 Z1469 29),(R (R Z5160 u14 14) u78 78),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2241,Z6836,Z2241,Z2241⟩,Z2992⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u128 Z3301 128),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1028 84),Z4600,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1751,(R Z5435 u103 103),Z1751,Z1751⟩,⟨(R u49 Z2528 49),(R (R Z7153 u44 44) u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3536,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1182,Z4839,Z1182,Z1182⟩,⟨Z1947,(R Z5655 u103 103),Z1947,Z1947⟩,⟨(R u113 Z2720 113),Z7580,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u80 Z397 80),Z3794,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1367,(R (R (R Z5107 u14 14) u78 78) u103 103),Z1367,Z1367⟩,⟨(R Z2081 u103 103),Z5958,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨Z2870,Z7723,Z2870,Z2870⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4135 u14 14) u78 78),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1491 93),(R (R Z5179 u14 14) u78 78),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2319 109),(R (R Z6866 u44 44) u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3023⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3325,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u29 Z1057 29),(R (R Z4753 u14 14) u78 78),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1799,Z5522,Z1799,Z1799⟩,⟨Z2575,Z7311,Z2575,Z2575⟩⟩,⟨⟨Z283,Z3595,Z283,Z283⟩,⟨Z1230,Z4864,Z1230,Z1230⟩,⟨Z1969,Z5714,Z1969,Z1969⟩,⟨Z2764,(R (R (R Z7636 u24 24) u44 44) u108 108),Z2764,Z2764⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z3833,(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨Z1404,(R (R Z5124 u14 14) u78 78),Z1404,Z1404⟩,⟨(R Z2159 u44 44),(R (R Z6542 u44 44) u108 108),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2916,Z7760,Z2916,Z2916⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4156 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1535 93),Z5231,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2361 109),Z7014,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u127 Z3044 127)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3385,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1119 u24 24),Z4772,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1831,Z5568,Z1831,Z1831⟩,⟨(R u113 Z2614 113),(R (R Z7346 u44 44) u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z318,Z3649,Z318,Z318⟩,⟨(R u29 Z1266 29),(R (R Z5058 u14 14) u78 78),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2030,Z5745,Z2030,Z2030⟩,⟨Z2783,(R Z7657 u24 24),Z2783,Z2783⟩⟩,⟨⟨(R Z534 u12 12),Z3875,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1440,(R (R Z5142 u14 14) u78 78),Z1440,Z1440⟩,⟨Z2209,Z6776,Z2209,Z2209⟩,⟨Z2962,Z7809,Z2962,Z2962⟩⟩,⟨⟨Z926,(R (R Z4176 u14 14) u78 78),Z926,Z926⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5259,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R (R Z2456 u44 44) u64 64),Z7066,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,(R u128 Z3089 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u128 (R u127 Z3246 127) 128),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z988,(R Z4392 u103 103),Z988,Z988⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5303,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2513 113),(R (R Z7130 u44 44) u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u84 Z179 84),Z3495,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1148,Z4823,Z1148,Z1148⟩,⟨(R u109 Z1917 109),Z5623,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2671,(R Z7509 u24 24),Z2671,Z2671⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3756,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1342,(R (R (R Z5094 u14 14) u78 78) u103 103),Z1342,Z1342⟩,⟨Z2050,(R Z5832 u103 103),Z2050,Z2050⟩,⟨Z2840,(R (R Z7705 u44 44) u108 108),Z2840,Z2840⟩⟩,⟨⟨(R u76 Z593 76),Z4030,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1473 29),(R (R (R Z5165 u14 14) u78 78) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2300 45),Z6845,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z2996⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u128 Z3305 128),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1034 84),(R Z4624 u103 103),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1756,Z5444,Z1756,Z1756⟩,⟨(R u49 Z2532 49),Z7175,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z250,Z3564,Z250,Z250⟩,⟨Z1190,Z4844,Z1190,Z1190⟩,⟨Z1953,Z5661,Z1953,Z1953⟩,⟨Z2738,Z7597,Z2738,Z2738⟩⟩,⟨⟨Z406,Z3806,Z406,Z406⟩,⟨Z1374,(R (R Z5111 u14 14) u78 78),Z1374,Z1374⟩,⟨(R u45 Z2090 45),(R (R Z6003 u44 44) u108 108),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2876,Z7738,Z2876,Z2876⟩⟩,⟨⟨Z750,(R (R Z4140 u14 14) u78 78),Z750,Z750⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5184 u14 14) u78 78),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2326 109),(R Z6889 u24 24),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3029⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3333,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1082 93),(R (R Z4757 u14 14) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1813 u103 103),(R Z5534 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2579 49),Z7323,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z292,Z3616,Z292,Z292⟩,⟨(R u84 Z1234 84),Z4873,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z1974,Z5721,Z1974,Z1974⟩,⟨Z2771,(R Z7640 u24 24),Z2771,Z2771⟩⟩,⟨⟨Z495,Z3854,Z495,Z495⟩,⟨Z1409,(R (R Z5129 u14 14) u78 78),Z1409,Z1409⟩,⟨Z2179,(R (R Z6634 u44 44) u108 108),Z2179,Z2179⟩,⟨(R u113 Z2933 113),Z7773,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4162 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1555 29),Z5236,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2383 45),Z7044,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3054⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3399,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1125,Z4780,Z1125,Z1125⟩,⟨Z1845,Z5589,Z1845,Z1845⟩,⟨Z2628,Z7357,Z2628,Z2628⟩⟩,⟨⟨Z332,Z3677,Z332,Z332⟩,⟨(R u93 Z1287 93),(R (R Z5062 u14 14) u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2034,(R Z5765 u103 103),Z2034,Z2034⟩,⟨Z2787,(R Z7663 u24 24),Z2787,Z2787⟩⟩,⟨⟨(R u76 Z542 76),Z3879,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u84 Z1444 84),(R (R Z5146 u14 14) u78 78),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2215,Z6813,Z2215,Z2215⟩,⟨Z2976,(R (R Z7820 u44 44) u108 108),Z2976,Z2976⟩⟩,⟨⟨Z936,(R (R Z4182 u14 14) u78 78),Z936,Z936⟩,⟨(R (R Z1628 u24 24) u64 64),Z5264,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z7097,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,(R u45 (R u29 Z3125 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3182 u64 64),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z959 u20 20),Z4206,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u80 Z1638 80),Z5283,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2490 49),(R Z7108 u24 24),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z148,Z3428,Z148,Z148⟩,⟨Z1136,Z4802,Z1136,Z1136⟩,⟨Z1856,Z5601,Z1856,Z1856⟩,⟨(R Z2654 u20 20),Z7366,(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨(R Z348 u103 103),Z3688,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1307,(R (R Z5067 u14 14) u78 78),Z1307,Z1307⟩,⟨Z2039,(R Z5793 u103 103),Z2039,Z2039⟩,⟨Z2797,(R (R (R Z7669 u24 24) u44 44) u108 108),Z2797,Z2797⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z3980 u14 14) u78 78),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u76 Z1451 76),(R (R Z5152 u14 14) u78 78),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨Z2233,(R Z6823 u24 24),Z2233,Z2233⟩,Z2985⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u128 (R u127 Z3294 127) 128),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1020 84),(R Z4438 u103 103),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1723,Z5420,Z1723,Z1723⟩,⟨(R u113 Z2518 113),Z7143,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z3503,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R Z1170 u24 24),Z4829,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1936,Z5638,Z1936,Z1936⟩,⟨(R u49 Z2682 49),(R Z7567 u24 24),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z386,Z3762,Z386,Z386⟩,⟨Z1355,(R (R Z5099 u14 14) u78 78),Z1355,Z1355⟩,⟨Z2072,Z5847,Z2072,Z2072⟩,⟨(R Z2861 u64 64),Z7710,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R (R Z4122 u14 14) u78 78),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u29 Z1483 29),(R (R (R Z5170 u14 14) u78 78) u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2306 45),Z6857,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3007⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3317,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1039 84),Z4676,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1761,Z5461,Z1761,Z1761⟩,⟨(R u113 Z2553 113),(R Z7236 u24 24),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z263,Z3578,Z263,Z263⟩,⟨Z1196,(R Z4851 u103 103),Z1196,Z1196⟩,⟨Z1962,(R Z5683 u103 103),Z1962,Z1962⟩,⟨Z2750,Z7610,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z446 65),Z3823,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1384,(R (R Z5117 u14 14) u78 78),Z1384,Z1384⟩,⟨(R u109 Z2122 109),Z6138,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2882,Z7746,Z2882,Z2882⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R (R Z4146 u14 14) u78 78),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u29 Z1505 29),Z5210,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2332 45),(R (R (R Z6975 u24 24) u44 44) u108 108),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3034⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3351,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1101,(R (R Z4762 u14 14) u78 78),Z1101,Z1101⟩,⟨Z1819,Z5552,Z1819,Z1819⟩,⟨(R u49 Z2591 49),(R Z7334 u24 24),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3632,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1243,(R Z4881 u103 103),Z1243,Z1243⟩,⟨Z1987,(R Z5728 u103 103),Z1987,Z1987⟩,⟨Z2776,(R Z7649 u24 24),Z2776,Z2776⟩⟩,⟨⟨(R Z510 u78 78),Z3861,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1414,(R (R Z5134 u14 14) u78 78),Z1414,Z1414⟩,⟨(R Z2185 u108 108),(R Z6736 u24 24),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2949,(R (R Z7779 u44 44) u108 108),Z2949,Z2949⟩⟩,⟨⟨Z908,(R (R Z4168 u14 14) u78 78),Z908,Z908⟩,⟨(R u93 Z1580 93),Z5245,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2397 45),Z7058,(R u45 Z2397 45),(R u45 Z2397 45)⟩,(R (R Z3075 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u128 Z3198 128),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z969 84),(R Z4340 u103 103),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u128 (R u80 Z1651 80) 128),(R Z5288 u103 103),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u113 Z2506 113),(R Z7114 u24 24),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z3464,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1140,Z4810,Z1140,Z1140⟩,⟨(R Z1869 u108 108),(R Z5609 u103 103),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u84 Z2663 84),(R (R Z7377 u44 44) u108 108),(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R Z352 u103 103),Z3718,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1322,(R (R Z5071 u14 14) u78 78),Z1322,Z1322⟩,⟨Z2043,Z5814,Z2043,Z2043⟩,⟨Z2817,(R Z7674 u24 24),Z2817,Z2817⟩⟩,⟨⟨Z554,Z3996,Z554,Z554⟩,⟨(R u84 (R u76 Z1456 76) 84),(R (R (R Z5157 u14 14) u78 78) u103 103),(R u84 (R u76 Z1456 76) 84),(R u84 (R u76 Z1456 76) 84)⟩,⟨(R Z2238 u108 108),Z6830,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z2989⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u128 (R u127 Z3298 127) 128),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1025 84),Z4496,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1737,Z5431,Z1737,Z1737⟩,⟨(R u49 Z2523 49),Z7149,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3528,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1177,Z4835,Z1177,Z1177⟩,⟨Z1943,Z5648,Z1943,Z1943⟩,⟨(R u113 Z2713 113),(R (R (R Z7571 u24 24) u44 44) u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z392,Z3767,Z392,Z392⟩,⟨Z1359,(R (R Z5104 u14 14) u78 78),Z1359,Z1359⟩,⟨(R Z2078 u103 103),Z5866,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z7716 u44 44) u108 108),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4131 u14 14) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1487 93),(R (R Z5175 u14 14) u78 78),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2315 109),(R (R Z6863 u44 44) u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3019⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3321,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1044 29),Z4702,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1770,Z5501,Z1770,Z1770⟩,⟨(R u113 Z2557 113),(R (R Z7273 u44 44) u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z272 u14 14),Z3585,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1200,Z4856,Z1200,Z1200⟩,⟨Z1966,Z5702,Z1966,Z1966⟩,⟨Z2759,(R Z7633 u24 24),Z2759,Z2759⟩⟩,⟨⟨Z459,Z3830,Z459,Z459⟩,⟨Z1401,(R (R Z5121 u14 14) u78 78),Z1401,Z1401⟩,⟨Z2144,(R Z6450 u24 24),Z2144,Z2144⟩,⟨(R u128 Z2886 128),(R (R Z7751 u44 44) u108 108),(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R (R Z4152 u14 14) u78 78),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u93 Z1528 93),Z5220,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2357 109),(R (R Z6994 u44 44) u108 108),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3041⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3372,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1116 u24 24),(R (R Z4766 u14 14) u78 78),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1825,(R Z5563 u103 103),Z1825,Z1825⟩,⟨(R u113 Z2605 113),(R Z7341 u24 24),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z309,Z3639,Z309,Z309⟩,⟨Z1251,Z4895,Z1251,Z1251⟩,⟨Z2000,Z5741,Z2000,Z2000⟩,⟨Z2780,(R Z7654 u24 24),Z2780,Z2780⟩⟩,⟨⟨Z531,Z3868,Z531,Z531⟩,⟨(R (R Z1437 u12 12) u20 20),(R (R Z5139 u14 14) u78 78),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨Z2189,(R (R Z6757 u44 44) u108 108),Z2189,Z2189⟩,⟨Z2956,(R (R Z7799 u44 44) u108 108),Z2956,Z2956⟩⟩,⟨⟨(R u84 Z923 84),(R (R Z4172 u14 14) u78 78),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1591 93),Z5255,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2421 109),Z7062,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 (R u127 Z3243 127) 128),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z979,Z4377,Z979,Z979⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5295,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2510 113),Z7120,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),Z3489,(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨Z1145,Z4815,Z1145,Z1145⟩,⟨(R u45 Z1885 45),Z5620,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2668,(R Z7489 u24 24),Z2668,Z2668⟩⟩,⟨⟨Z360,Z3733,Z360,Z360⟩,⟨Z1329,(R (R Z5091 u14 14) u78 78),Z1329,Z1329⟩,⟨Z2047,(R Z5823 u103 103),Z2047,Z2047⟩,⟨(R u127 Z2828 127),(R (R Z7690 u44 44) u108 108),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z558,Z4014,Z558,Z558⟩,⟨(R u29 Z1470 29),(R (R Z5161 u14 14) u78 78),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2297 45),Z6840,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z2993⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u128 Z3302 128),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1030 84),Z4604,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1752,Z5439,Z1752,Z1752⟩,⟨(R u49 Z2529 49),(R (R Z7154 u44 44) u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3542,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1184,Z4840,Z1184,Z1184⟩,⟨Z1948,Z5658,Z1948,Z1948⟩,⟨(R u113 Z2726 113),Z7589,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z398,Z3797,Z398,Z398⟩,⟨Z1368,(R (R Z5108 u14 14) u78 78),Z1368,Z1368⟩,⟨Z2082,Z5998,Z2082,Z2082⟩,⟨(R u128 Z2871 128),Z7730,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4136 u14 14) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1493 93),(R (R Z5180 u14 14) u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2321 109),(R (R Z6867 u44 44) u108 108),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3025 u63 63)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3327,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1070 93),(R (R Z4754 u14 14) u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1800,(R Z5524 u103 103),Z1800,Z1800⟩,⟨(R u49 Z2576 49),Z7315,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z285,Z3613,Z285,Z285⟩,⟨Z1231,Z4865,Z1231,Z1231⟩,⟨Z1971,(R Z5717 u103 103),Z1971,Z1971⟩,⟨Z2768,(R Z7637 u24 24),Z2768,Z2768⟩⟩,⟨⟨(R Z483 u12 12),Z3835,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1406,(R (R Z5125 u14 14) u78 78),Z1406,Z1406⟩,⟨Z2161,(R (R Z6574 u44 44) u108 108),Z2161,Z2161⟩,⟨(R u113 Z2921 113),(R (R Z7769 u44 44) u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4158 u14 14) u78 78) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1552 u78 78),Z5232,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u109 Z2363 109),(R (R Z7017 u44 44) u108 108),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3045⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3393,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1121 u24 24),Z4773,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1834,Z5569,Z1834,Z1834⟩,⟨(R u113 Z2615 113),Z7351,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z320,Z3656,Z320,Z320⟩,⟨(R u29 Z1267 29),(R (R Z5059 u14 14) u78 78),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2031,Z5750,Z2031,Z2031⟩,⟨Z2784,(R (R (R Z7660 u24 24) u44 44) u108 108),Z2784,Z2784⟩⟩,⟨⟨(R Z536 u12 12),Z3876,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u84 Z1441 84),(R (R Z5143 u14 14) u78 78),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R Z2210 u44 44),Z6797,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2964,Z7812,Z2964,Z2964⟩⟩,⟨⟨Z927,(R (R Z4178 u14 14) u78 78),Z927,Z927⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z5260 u103 103),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R (R Z2457 u16 16) u44 44),Z7086,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,(R u128 Z3096 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 (R Z3263 u125 125) 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1016 84),Z4404,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5307,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2514 113),Z7137,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z3496,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1160,Z4824,Z1160,Z1160⟩,⟨(R Z1920 u103 103),(R Z5627 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u84 Z2672 84),(R Z7510 u24 24),(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3758,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1343,(R (R Z5095 u14 14) u78 78),Z1343,Z1343⟩,⟨Z2067,(R Z5833 u103 103),Z2067,Z2067⟩,⟨Z2841,Z7706,Z2841,Z2841⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4034,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1474 29),(R (R (R Z5166 u14 14) u78 78) u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2301 45),Z6848,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z2997⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u128 Z3307 128),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1035 84),(R Z4628 u103 103),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1757,(R Z5446 u103 103),Z1757,Z1757⟩,⟨(R u113 Z2549 113),(R Z7176 u24 24),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z251,Z3566,Z251,Z251⟩,⟨Z1191,Z4846,Z1191,Z1191⟩,⟨Z1956,Z5669,Z1956,Z1956⟩,⟨Z2746,(R (R Z7598 u44 44) u108 108),Z2746,Z2746⟩⟩,⟨⟨(R u1 Z408 1),Z3811,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1380,(R (R Z5112 u14 14) u78 78),Z1380,Z1380⟩,⟨(R u109 Z2110 109),Z6030,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u128 Z2877 128),(R (R Z7741 u44 44) u108 108),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4142 u14 14) u78 78),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1500,(R (R Z5185 u14 14) u78 78),Z1500,Z1500⟩,⟨(R (R u109 Z2328 109) u125 125),Z6890,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,(R u127 Z3030 127)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3335,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1083 93),(R (R Z4758 u14 14) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1814 u103 103),Z5535,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2586 49),Z7324,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3617,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1237,Z4874,Z1237,Z1237⟩,⟨Z1975,Z5722,Z1975,Z1975⟩,⟨Z2772,(R Z7641 u24 24),Z2772,Z2772⟩⟩,⟨⟨(R u76 Z499 76),Z3855,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1410,(R (R (R Z5130 u14 14) u78 78) u103 103),Z1410,Z1410⟩,⟨Z2180,(R Z6719 u24 24),Z2180,Z2180⟩,⟨(R u113 Z2934 113),Z7774,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4163 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1556 29),(R Z5239 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2384 45),(R (R Z7046 u44 44) u108 108),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3056⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3412,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1127,Z4781,Z1127,Z1127⟩,⟨Z1847,Z5591,Z1847,Z1847⟩,⟨Z2633,Z7362,Z2633,Z2633⟩⟩,⟨⟨Z334,Z3680,Z334,Z334⟩,⟨(R u93 Z1292 93),(R (R Z5063 u14 14) u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2035,(R Z5766 u103 103),Z2035,Z2035⟩,⟨Z2790,(R Z7664 u24 24),Z2790,Z2790⟩⟩,⟨⟨(R u76 Z543 76),Z3881,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u76 Z1445 76),(R (R Z5148 u14 14) u78 78),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨Z2229,Z6815,Z2229,Z2229⟩,⟨Z2978,(R (R Z7821 u44 44) u108 108),Z2978,Z2978⟩⟩,⟨⟨Z953,(R (R Z4183 u14 14) u78 78),Z953,Z953⟩,⟨(R (R Z1629 u16 16) u64 64),Z5265,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z7098,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u128 Z3195 128),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z960 u20 20),(R Z4224 u103 103),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u80 Z1640 80),(R Z5285 u103 103),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2497 49),(R Z7109 u24 24),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),Z3460,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1137,Z4804,Z1137,Z1137⟩,⟨(R Z1865 u108 108),Z5603,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2660,Z7368,Z2660,Z2660⟩⟩,⟨⟨(R Z349 u103 103),Z3708,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1309,(R (R Z5068 u14 14) u78 78),Z1309,Z1309⟩,⟨Z2040,Z5807,Z2040,Z2040⟩,⟨(R Z2809 u63 63),(R (R (R Z7670 u24 24) u44 44) u108 108),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R u76 Z548 76),Z3982,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u84 (R u76 Z1453 76) 84),(R (R Z5153 u14 14) u78 78),(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨Z2235,(R Z6825 u24 24),Z2235,Z2235⟩,Z2986⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u128 (R u127 Z3295 127) 128),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1021 84),Z4462,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1730,Z5426,Z1730,Z1730⟩,⟨(R u113 Z2519 113),(R (R Z7145 u44 44) u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z194,Z3505,Z194,Z194⟩,⟨(R Z1171 u24 24),(R Z4830 u103 103),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1937,Z5643,Z1937,Z1937⟩,⟨(R u49 Z2687 49),(R Z7568 u24 24),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u80 Z387 80),Z3763,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1356,(R (R Z5100 u14 14) u78 78),Z1356,Z1356⟩,⟨Z2073,Z5848,Z2073,Z2073⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z7712 u44 44) u108 108),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R Z4123 u14 14) u78 78),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u93 Z1484 93),(R (R Z5172 u14 14) u78 78),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2312 45),Z6858,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3008⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3318,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1040 84),Z4680,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1762,Z5476,Z1762,Z1762⟩,⟨(R u113 Z2554 113),(R (R Z7241 u44 44) u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z266,Z3579,Z266,Z266⟩,⟨Z1197,Z4852,Z1197,Z1197⟩,⟨Z1963,(R Z5684 u103 103),Z1963,Z1963⟩,⟨Z2754,(R (R Z7612 u44 44) u108 108),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z447 65),Z3826,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1386,(R (R Z5118 u14 14) u78 78),Z1386,Z1386⟩,⟨(R u109 Z2128 109),(R Z6185 u24 24),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u128 Z2883 128),(R (R Z7748 u44 44) u108 108),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z4147 u14 14) u78 78),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u29 Z1507 29),Z5213,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2335 45),(R Z6978 u24 24),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3035⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3352,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1102,(R (R Z4763 u14 14) u78 78),Z1102,Z1102⟩,⟨Z1821,(R Z5559 u103 103),Z1821,Z1821⟩,⟨(R u113 Z2602 113),(R Z7335 u24 24),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z300,Z3633,Z300,Z300⟩,⟨(R u84 Z1244 84),Z4885,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z1996,Z5735,Z1996,Z1996⟩,⟨Z2777,(R Z7650 u24 24),Z2777,Z2777⟩⟩,⟨⟨Z512,Z3863,Z512,Z512⟩,⟨Z1417,(R (R Z5135 u14 14) u78 78),Z1417,Z1417⟩,⟨(R Z2186 u108 108),Z6737,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2950,(R (R Z7780 u44 44) u108 108),Z2950,Z2950⟩⟩,⟨⟨(R u84 Z920 84),(R (R Z4169 u14 14) u78 78),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1581 93),(R Z5250 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2409 109),Z7059,(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R (R Z3077 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u128 Z3199 128),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z970 84),Z4350,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u128 (R u80 Z1652 80) 128),(R Z5289 u103 103),(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u113 Z2507 113),(R Z7115 u24 24),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z3465,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1142,Z4811,Z1142,Z1142⟩,⟨(R Z1870 u108 108),Z5610,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u84 Z2664 84),(R (R Z7378 u44 44) u108 108),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z353,Z3719,Z353,Z353⟩,⟨Z1323,(R (R Z5088 u14 14) u78 78),Z1323,Z1323⟩,⟨Z2044,(R Z5818 u103 103),Z2044,Z2044⟩,⟨(R u127 Z2818 127),(R Z7678 u24 24),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨Z555,Z3998,Z555,Z555⟩,⟨(R u84 (R u76 Z1459 76) 84),(R (R Z5158 u14 14) u78 78),(R u84 (R u76 Z1459 76) 84),(R u84 (R u76 Z1459 76) 84)⟩,⟨(R Z2239 u108 108),Z6831,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z2990⟩⟩,⟨⟨⟨Z35,(R u128 (R u127 Z3299 127) 128),Z35,Z35⟩,⟨(R u84 Z1026 84),Z4506,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1749,Z5432,Z1749,Z1749⟩,⟨(R u49 Z2525 49),Z7150,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3531,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1180,Z4836,Z1180,Z1180⟩,⟨Z1945,Z5650,Z1945,Z1945⟩,⟨(R u113 Z2714 113),(R Z7575 u24 24),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u80 Z394 80),Z3773,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1360,(R (R Z5105 u14 14) u78 78),Z1360,Z1360⟩,⟨(R Z2079 u103 103),Z5869,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z2867,Z7718,Z2867,Z2867⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4132 u14 14) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1489 93),(R (R Z5176 u14 14) u78 78),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2317 109),(R (R Z6864 u44 44) u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3020 u63 63)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3322,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1051 29),Z4704,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1771,Z5518,Z1771,Z1771⟩,⟨(R u113 Z2558 113),(R (R Z7275 u44 44) u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z276,Z3589,Z276,Z276⟩,⟨(R u84 Z1228 84),Z4859,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1967,Z5705,Z1967,Z1967⟩,⟨Z2762,(R Z7634 u24 24),Z2762,Z2762⟩⟩,⟨⟨Z469,Z3831,Z469,Z469⟩,⟨Z1402,(R (R Z5122 u14 14) u78 78),Z1402,Z1402⟩,⟨Z2156,(R Z6451 u24 24),Z2156,Z2156⟩,⟨Z2889,(R (R Z7752 u44 44) u108 108),Z2889,Z2889⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R Z4154 u14 14) u78 78),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u93 Z1531 93),Z5224,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2358 109),(R (R Z7009 u44 44) u108 108),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u127 Z3042 127)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3373,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1117 u24 24),Z4770,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1828,(R Z5564 u103 103),Z1828,Z1828⟩,⟨(R u113 Z2612 113),Z7344,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z310,Z3641,Z310,Z310⟩,⟨Z1254,Z4899,Z1254,Z1254⟩,⟨Z2001,Z5743,Z2001,Z2001⟩,⟨Z2781,(R Z7655 u24 24),Z2781,Z2781⟩⟩,⟨⟨Z532,Z3873,Z532,Z532⟩,⟨(R (R Z1438 u12 12) u20 20),(R (R (R Z5140 u14 14) u78 78) u103 103),(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨Z2204,(R Z6767 u24 24),Z2204,Z2204⟩,⟨Z2958,(R (R Z7800 u44 44) u108 108),Z2958,Z2958⟩⟩,⟨⟨(R u84 Z924 84),(R (R Z4174 u14 14) u78 78),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5256,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u127 (R u109 Z2424 109) 127),Z7063,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,(R u128 Z3083 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u128 (R u127 Z3244 127) 128),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z980,Z4378,Z980,Z980⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5296,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2511 113),(R (R Z7121 u44 44) u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u76 Z176 76),Z3491,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1146,(R Z4818 u103 103),Z1146,Z1146⟩,⟨(R u109 Z1905 109),Z5621,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u84 Z2669 84),(R Z7501 u24 24),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨Z366,Z3735,Z366,Z366⟩,⟨Z1330,(R (R Z5092 u14 14) u78 78),Z1330,Z1330⟩,⟨Z2048,(R Z5824 u103 103),Z2048,Z2048⟩,⟨(R u127 Z2831 127),Z7697,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z564,Z4016,Z564,Z564⟩,⟨(R u29 Z1471 29),(R (R Z5162 u14 14) u78 78),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2298 45),(R (R Z6841 u44 44) u108 108),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z2994⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u128 Z3303 128),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1031 84),Z4606,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1753,Z5441,Z1753,Z1753⟩,⟨(R u49 Z2530 49),(R (R Z7155 u44 44) u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z244,Z3543,Z244,Z244⟩,⟨Z1186,(R Z4841 u103 103),Z1186,Z1186⟩,⟨Z1950,Z5659,Z1950,Z1950⟩,⟨(R Z2731 u125 125),(R (R Z7590 u44 44) u108 108),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u80 Z399 80),Z3800,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1369,(R (R Z5109 u14 14) u78 78),Z1369,Z1369⟩,⟨Z2083,(R (R Z6001 u44 44) u108 108),Z2083,Z2083⟩,⟨(R u128 Z2874 128),Z7733,(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4138 u14 14) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1494 93),(R (R Z5181 u14 14) u78 78),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2322 109),Z6869,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u127 Z3026 127)⟩⟩,⟨⟨⟨Z87,Z3328,Z87,Z87⟩,⟨(R u93 Z1076 93),(R (R Z4755 u14 14) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1811,Z5527,Z1811,Z1811⟩,⟨(R u49 Z2577 49),(R Z7320 u24 24),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z286,Z3614,Z286,Z286⟩,⟨(R u84 Z1232 84),(R Z4868 u103 103),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1972,Z5718,Z1972,Z1972⟩,⟨Z2769,(R Z7638 u24 24),Z2769,Z2769⟩⟩,⟨⟨(R u76 Z488 76),Z3850,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1407,(R (R Z5127 u14 14) u78 78),Z1407,Z1407⟩,⟨Z2170,(R (R Z6602 u44 44) u108 108),Z2170,Z2170⟩,⟨(R u113 Z2927 113),Z7770,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4159 u14 14) u78 78) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1553,Z5233,Z1553,Z1553⟩,⟨(R Z2381 u78 78),Z7040,(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3049⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3395,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1122,(R Z4776 u103 103),Z1122,Z1122⟩,⟨Z1837,Z5577,Z1837,Z1837⟩,⟨(R u113 Z2616 113),Z7353,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z323,Z3672,Z323,Z323⟩,⟨(R u93 Z1281 93),(R (R Z5060 u14 14) u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2032,Z5757,Z2032,Z2032⟩,⟨Z2785,(R Z7661 u24 24),Z2785,Z2785⟩⟩,⟨⟨(R u76 Z539 76),Z3877,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u76 Z1442 76),(R (R Z5144 u14 14) u78 78),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R Z2211 u44 44),(R Z6806 u24 24),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2965,(R (R Z7818 u44 44) u108 108),Z2965,Z2965⟩⟩,⟨⟨Z928,(R (R Z4179 u14 14) u78 78),Z928,Z928⟩,⟨Z1606,Z5262,Z1606,Z1606⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z7088 u44 44) u108 108),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u128 (R u127 Z3291 127) 128),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1017 84),Z4406,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5308,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2515 113),(R (R Z7138 u44 44) u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3498,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1161,Z4826,Z1161,Z1161⟩,⟨Z1924,(R Z5628 u103 103),Z1924,Z1924⟩,⟨(R u84 Z2673 84),(R (R Z7532 u44 44) u108 108),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z380,Z3759,Z380,Z380⟩,⟨Z1350,(R (R Z5096 u14 14) u78 78),Z1350,Z1350⟩,⟨Z2068,(R Z5835 u103 103),Z2068,Z2068⟩,⟨Z2843,Z7707,Z2843,Z2843⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4036,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u29 Z1475 29),(R (R (R Z5167 u14 14) u78 78) u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2303 45),(R (R Z6849 u44 44) u108 108),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z2998⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u128 Z3308 128),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1036 84),(R Z4632 u103 103),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1758,(R Z5456 u103 103),Z1758,Z1758⟩,⟨(R u113 Z2550 113),(R Z7215 u24 24),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z257,Z3572,Z257,Z257⟩,⟨Z1192,Z4847,Z1192,Z1192⟩,⟨Z1957,Z5675,Z1957,Z1957⟩,⟨Z2747,(R (R Z7605 u44 44) u108 108),Z2747,Z2747⟩⟩,⟨⟨(R u1 Z421 1),Z3813,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1381,(R (R Z5113 u14 14) u78 78),Z1381,Z1381⟩,⟨(R u109 Z2115 109),Z6070,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2878,Z7742,Z2878,Z2878⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4143 u14 14) u78 78),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1501 29),(R (R Z5187 u14 14) u78 78),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2329,Z6898,Z2329,Z2329⟩,(R u127 Z3031 127)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3337,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1088 93),(R (R Z4759 u14 14) u78 78),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1815,Z5538,Z1815,Z1815⟩,⟨(R u49 Z2588 49),(R (R Z7325 u44 44) u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3618,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u84 Z1238 84),(R Z4876 u103 103),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1976,Z5723,Z1976,Z1976⟩,⟨Z2773,(R Z7643 u24 24),Z2773,Z2773⟩⟩,⟨⟨(R u76 Z500 76),Z3856,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1411,(R (R Z5131 u14 14) u78 78),Z1411,Z1411⟩,⟨Z2182,Z6720,Z2182,Z2182⟩,⟨(R u113 Z2939 113),(R (R Z7776 u44 44) u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z883,(R (R Z4164 u14 14) u78 78),Z883,Z883⟩,⟨(R u29 Z1564 29),Z5240,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2386 45),Z7054,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3061⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3417,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1128,Z4782,Z1128,Z1128⟩,⟨Z1848,Z5593,Z1848,Z1848⟩,⟨Z2639,(R (R Z7363 u44 44) u108 108),Z2639,Z2639⟩⟩,⟨⟨Z340,Z3682,Z340,Z340⟩,⟨(R u93 Z1293 93),(R (R Z5064 u14 14) u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2036,Z5771,Z2036,Z2036⟩,⟨Z2791,(R Z7665 u24 24),Z2791,Z2791⟩⟩,⟨⟨(R u76 Z544 76),Z3950,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u84 (R u76 Z1447 76) 84),(R (R (R Z5149 u14 14) u78 78) u103 103),(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,⟨Z2230,(R Z6818 u24 24),Z2230,Z2230⟩,⟨Z2979,(R (R Z7824 u44 44) u108 108),Z2979,Z2979⟩⟩,⟨⟨Z954,(R (R Z4184 u14 14) u78 78),Z954,Z954⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5266,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u80 Z2470 80),Z7099,(R u80 Z2470 80),(R u80 Z2470 80)⟩,(R Z3179 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u128 Z3196 128),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z967 84),Z4236,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u128 (R u80 Z1642 80) 128),(R Z5286 u103 103),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u49 Z2502 49),(R Z7110 u24 24),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R Z164 u20 20),Z3462,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1138,(R Z4805 u103 103),Z1138,Z1138⟩,⟨(R Z1866 u108 108),Z5605,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u84 Z2661 84),(R (R Z7370 u44 44) u108 108),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R Z350 u103 103),Z3710,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1316,(R (R Z5069 u14 14) u78 78),Z1316,Z1316⟩,⟨Z2041,Z5809,Z2041,Z2041⟩,⟨(R Z2813 u63 63),(R (R (R Z7671 u24 24) u44 44) u108 108),(R Z2813 u63 63),(R Z2813 u63 63)⟩⟩,⟨⟨Z550,Z3984,Z550,Z550⟩,⟨(R u84 Z1454 84),(R (R Z5154 u14 14) u78 78),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R Z2236 u108 108),(R Z6826 u24 24),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z2987⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u128 (R u127 Z3296 127) 128),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1022 84),Z4470,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1734,Z5427,Z1734,Z1734⟩,⟨(R u113 Z2521 113),Z7147,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3506,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1172 u24 24),Z4831,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1940,Z5644,Z1940,Z1940⟩,⟨Z2705,(R Z7569 u24 24),Z2705,Z2705⟩⟩,⟨⟨(R u80 Z388 80),Z3764,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1357,(R (R Z5102 u14 14) u78 78),Z1357,Z1357⟩,⟨Z2075,Z5863,Z2075,Z2075⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z7713 u44 44) u108 108),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4124 u14 14) u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1485 93),(R (R Z5173 u14 14) u78 78),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2313 109),Z6860,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3009⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3319,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1041 84),Z4688,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1763,Z5489,Z1763,Z1763⟩,⟨(R u113 Z2555 113),(R (R Z7258 u44 44) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z268 u14 14),Z3581,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1198,Z4854,Z1198,Z1198⟩,⟨Z1964,Z5699,Z1964,Z1964⟩,⟨Z2755,(R (R Z7613 u44 44) u108 108),Z2755,Z2755⟩⟩,⟨⟨(R u65 Z452 65),Z3827,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1390,(R (R (R Z5119 u14 14) u78 78) u103 103),Z1390,Z1390⟩,⟨Z2133,(R Z6187 u24 24),Z2133,Z2133⟩,⟨(R u128 Z2884 128),(R (R Z7749 u44 44) u108 108),(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z4148 u14 14) u78 78),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u29 Z1509 29),(R Z5214 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2337 45),Z6984,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u127 Z3037 127)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3355,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1105,(R (R Z4764 u14 14) u78 78),Z1105,Z1105⟩,⟨Z1822,(R Z5561 u103 103),Z1822,Z1822⟩,⟨(R u113 Z2603 113),(R (R (R Z7336 u24 24) u44 44) u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z302,Z3635,Z302,Z302⟩,⟨(R u84 Z1245 84),Z4886,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z1998,Z5736,Z1998,Z1998⟩,⟨Z2778,(R Z7652 u24 24),Z2778,Z2778⟩⟩,⟨⟨Z524,Z3864,Z524,Z524⟩,⟨Z1420,(R (R Z5136 u14 14) u78 78),Z1420,Z1420⟩,⟨Z2187,Z6743,Z2187,Z2187⟩,⟨Z2952,(R (R Z7797 u44 44) u108 108),Z2952,Z2952⟩⟩,⟨⟨(R u84 Z921 84),(R (R Z4170 u14 14) u78 78),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5253,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z7060,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,(R (R Z3078 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3209 u125 125),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z971 84),Z4352,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1659,(R Z5290 u103 103),Z1659,Z1659⟩,⟨(R u113 Z2508 113),(R Z7116 u24 24),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u76 Z172 76),Z3467,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1143,Z4813,Z1143,Z1143⟩,⟨Z1871,Z5612,Z1871,Z1871⟩,⟨Z2666,(R (R Z7380 u44 44) u108 108),Z2666,Z2666⟩⟩,⟨⟨Z354,Z3722,Z354,Z354⟩,⟨Z1327,(R (R Z5089 u14 14) u78 78),Z1327,Z1327⟩,⟨Z2045,(R Z5819 u103 103),Z2045,Z2045⟩,⟨Z2820,(R Z7683 u24 24),Z2820,Z2820⟩⟩,⟨⟨Z556,Z4002,Z556,Z556⟩,⟨(R u29 Z1468 29),(R (R Z5159 u14 14) u78 78),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2240 u108 108),(R (R Z6832 u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z2991⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u128 (R u127 Z3300 127) 128),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1027 84),Z4532,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1750,Z5434,Z1750,Z1750⟩,⟨(R u49 Z2526 49),(R (R Z7152 u44 44) u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3533,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1181,Z4838,Z1181,Z1181⟩,⟨Z1946,Z5653,Z1946,Z1946⟩,⟨(R u113 Z2719 113),(R Z7576 u24 24),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z395,Z3774,Z395,Z395⟩,⟨Z1362,(R (R Z5106 u14 14) u78 78),Z1362,Z1362⟩,⟨(R Z2080 u103 103),Z5954,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u128 Z2868 128),Z7719,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨Z724,(R (R Z4134 u14 14) u78 78),Z724,Z724⟩,⟨(R u93 Z1490 93),(R (R Z5178 u14 14) u78 78),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2318 109),(R (R Z6865 u44 44) u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R Z3021 u63 63)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3324,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u29 Z1056 29),(R (R Z4751 u14 14) u78 78),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1789,Z5521,Z1789,Z1789⟩,⟨Z2574,(R Z7308 u24 24),Z2574,Z2574⟩⟩,⟨⟨Z277,Z3591,Z277,Z277⟩,⟨Z1229,(R Z4860 u103 103),Z1229,Z1229⟩,⟨Z1968,(R Z5709 u103 103),Z1968,Z1968⟩,⟨Z2763,(R Z7635 u24 24),Z2763,Z2763⟩⟩,⟨⟨Z479,Z3832,Z479,Z479⟩,⟨Z1403,(R (R Z5123 u14 14) u78 78),Z1403,Z1403⟩,⟨(R Z2157 u44 44),(R (R (R Z6466 u24 24) u44 44) u108 108),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u49 Z2895 49),Z7754,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),(R (R Z4155 u14 14) u78 78),(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u93 Z1533 93),Z5230,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2360 109),Z7013,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u127 Z3043 127)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3375,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1118 u24 24),Z4771,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1830,Z5567,Z1830,Z1830⟩,⟨(R u113 Z2613 113),Z7345,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z315,Z3644,Z315,Z315⟩,⟨(R u29 Z1255 29),Z4901,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2002,Z5744,Z2002,Z2002⟩,⟨Z2782,(R Z7656 u24 24),Z2782,Z2782⟩⟩,⟨⟨(R Z533 u12 12),Z3874,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R (R Z1439 u12 12) u20 20),(R (R Z5141 u14 14) u78 78),(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨Z2205,(R (R Z6772 u44 44) u108 108),Z2205,Z2205⟩,⟨Z2959,(R (R Z7801 u44 44) u108 108),Z2959,Z2959⟩⟩,⟨⟨(R u84 Z925 84),(R (R Z4175 u14 14) u78 78),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u93 Z1593 93),Z5258,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2435,Z7064,Z2435,Z2435⟩,(R u128 Z3085 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u128 (R u127 Z3245 127) 128),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z982,Z4386,Z982,Z982⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5301,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2512 113),Z7128,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u76 Z178 76),Z3493,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1147,Z4820,Z1147,Z1147⟩,⟨(R u109 Z1906 109),Z5622,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u84 Z2670 84),(R (R (R Z7505 u24 24) u44 44) u108 108),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3739,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1341,(R (R Z5093 u14 14) u78 78),Z1341,Z1341⟩,⟨Z2049,(R Z5828 u103 103),Z2049,Z2049⟩,⟨(R Z2836 u103 103),(R (R Z7698 u44 44) u108 108),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4020 u103 103),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1472 29),(R (R Z5163 u14 14) u78 78),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2299 45),Z6843,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z2995⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u128 Z3304 128),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1033 84),Z4608,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1755,Z5443,Z1755,Z1755⟩,⟨(R u49 Z2531 49),(R (R Z7156 u44 44) u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z247,Z3563,Z247,Z247⟩,⟨Z1187,Z4842,Z1187,Z1187⟩,⟨Z1951,Z5660,Z1951,Z1951⟩,⟨Z2734,Z7592,Z2734,Z2734⟩⟩,⟨⟨Z402,Z3803,Z402,Z402⟩,⟨Z1370,(R (R Z5110 u14 14) u78 78),Z1370,Z1370⟩,⟨(R u45 Z2084 45),(R (R Z6002 u44 44) u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u128 Z2875 128),(R (R Z7734 u44 44) u108 108),(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4139 u14 14) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1496 93),(R (R Z5183 u14 14) u78 78),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2324 109),Z6874,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3028⟩⟩,⟨⟨⟨Z88,Z3331,Z88,Z88⟩,⟨(R u93 Z1077 93),(R (R Z4756 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1812 u103 103),Z5533,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2578 49),Z7322,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z289,Z3615,Z289,Z289⟩,⟨(R u84 Z1233 84),Z4872,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z1973,Z5720,Z1973,Z1973⟩,⟨Z2770,(R Z7639 u24 24),Z2770,Z2770⟩⟩,⟨⟨(R u76 Z489 76),Z3852,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1408,(R (R Z5128 u14 14) u78 78),Z1408,Z1408⟩,⟨Z2171,(R (R Z6630 u44 44) u108 108),Z2171,Z2171⟩,⟨(R u113 Z2928 113),Z7771,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4160 u14 14) u78 78) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1554 29),Z5235,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2382,(R Z7041 u24 24),Z2382,Z2382⟩,Z3052⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3397,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1124,Z4777,Z1124,Z1124⟩,⟨(R Z1839 u44 44),Z5588,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2617 113),(R (R Z7355 u44 44) u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z329,Z3675,Z329,Z329⟩,⟨(R u93 Z1286 93),(R (R Z5061 u14 14) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2033,(R Z5764 u103 103),Z2033,Z2033⟩,⟨Z2786,(R Z7662 u24 24),Z2786,Z2786⟩⟩,⟨⟨(R u76 Z541 76),Z3878,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1443,(R (R Z5145 u14 14) u78 78),Z1443,Z1443⟩,⟨(R Z2212 u44 44),Z6810,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2975,(R (R Z7819 u44 44) u108 108),Z2975,Z2975⟩⟩,⟨⟨Z934,(R (R Z4180 u14 14) u78 78),Z934,Z934⟩,⟨(R (R Z1627 u16 16) u24 24),Z5263,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7095 u24 24),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u128 (R u127 Z3292 127) 128),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1018 84),Z4410,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5310,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2516 113),Z7139,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z3500,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z1167,Z4827,Z1167,Z1167⟩,⟨Z1930,(R Z5629 u103 103),Z1930,Z1930⟩,⟨(R u84 Z2674 84),(R (R Z7539 u44 44) u108 108),(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R u80 Z381 80),Z3760,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1353,(R (R Z5097 u14 14) u78 78),Z1353,Z1353⟩,⟨Z2069,Z5844,Z2069,Z2069⟩,⟨Z2846,Z7708,Z2846,Z2846⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4038,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1476 29),(R (R (R Z5168 u14 14) u78 78) u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2304 45),Z6853,(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z2999⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u128 Z3310 128),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1037 84),(R Z4636 u103 103),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1759,Z5458,Z1759,Z1759⟩,⟨(R u113 Z2551 113),(R Z7230 u24 24),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z259,Z3574,Z259,Z259⟩,⟨Z1193,Z4849,Z1193,Z1193⟩,⟨Z1960,Z5677,Z1960,Z1960⟩,⟨Z2748,Z7607,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z440 65),Z3818,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1382,(R (R Z5115 u14 14) u78 78),Z1382,Z1382⟩,⟨(R u109 Z2116 109),Z6118,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u128 Z2880 128),Z7743,(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z4144 u14 14) u78 78),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1502 29),(R (R Z5188 u14 14) u78 78),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2330 45),(R Z6971 u24 24),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u127 Z3032 127)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3339,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1091,(R (R (R Z4760 u14 14) u78 78) u103 103),Z1091,Z1091⟩,⟨(R Z1817 u103 103),Z5539,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2589 49),(R Z7332 u24 24),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3619,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u84 Z1239 84),(R Z4879 u103 103),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z1983,(R Z5726 u103 103),Z1983,Z1983⟩,⟨Z2774,(R Z7644 u24 24),Z2774,Z2774⟩⟩,⟨⟨(R u76 Z501 76),Z3857,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1412,(R (R Z5132 u14 14) u78 78),Z1412,Z1412⟩,⟨(R Z2183 u108 108),Z6726,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z2942 u125 125),(R (R Z7777 u44 44) u108 108),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z4166 u14 14) u78 78),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1565 29),Z5242,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2393 45),(R Z7056 u24 24),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3067⟩⟩,⟨⟨⟨Z139,Z3424,Z139,Z139⟩,⟨Z1132,Z4799,Z1132,Z1132⟩,⟨Z1850,Z5598,Z1850,Z1850⟩,⟨Z2645,Z7364,Z2645,Z2645⟩⟩,⟨⟨Z343,Z3684,Z343,Z343⟩,⟨(R u93 Z1299 93),(R (R (R Z5065 u14 14) u78 78) u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2037,(R Z5791 u103 103),Z2037,Z2037⟩,⟨Z2793,(R (R (R Z7667 u24 24) u44 44) u108 108),Z2793,Z2793⟩⟩,⟨⟨(R u76 Z545 76),(R (R Z3978 u14 14) u78 78),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u84 Z1448 84),(R (R Z5150 u14 14) u78 78),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨Z2231,(R Z6821 u24 24),Z2231,Z2231⟩,⟨Z2982,(R (R Z7825 u44 44) u108 108),Z2982,Z2982⟩⟩,⟨⟨(R Z957 u20 20),Z4198,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5280,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u80 Z2476 80),(R (R Z7100 u44 44) u108 108),(R u80 Z2476 80),(R u80 Z2476 80)⟩,(R Z3180 u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35581 ok35581)
