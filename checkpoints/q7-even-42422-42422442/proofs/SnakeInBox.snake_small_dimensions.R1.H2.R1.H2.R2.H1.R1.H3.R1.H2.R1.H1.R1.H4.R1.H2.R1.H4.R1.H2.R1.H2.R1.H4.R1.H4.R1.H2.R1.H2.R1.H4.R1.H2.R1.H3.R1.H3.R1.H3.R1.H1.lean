import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s38794 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326245) (lf 1153012775078117412) (lf 57349)) (node (lf 127005875364007) (lf 1135019269370642508) (lf 127005875364007) (lf 127005875364007)) (node (lf 100344827939109294114897932) (lf 8265096220299510841420) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136904835899593) (lf 1130537662727225452) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 13490004103) (lf 3375457) (lf 882806687940509752) (lf 13490004103)) (node (lf 64325524299797) (lf 9150503880653881835548) (lf 64325524299797) (lf 64325524299797)) (node (lf 102762974726248130400632900) (lf 1098963530625744908) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443662515) (lf 1062924286098456584) (lf 16443662515) (lf 16443662515))) (node (node (lf 7748434236364146507923) (lf 10603749406) (lf 127550328864838) (lf 7748434236364146507923)) (node (lf 1548459) (lf 954875282463555660) (lf 1548459) (lf 1548459)) (node (lf 1728715) (lf 140754333909014) (lf 1728715) (lf 1728715)) (node (lf 140204310323383) (lf 1153055654421626892) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1286299) (lf 1135006070465912884) (lf 1286299) (lf 1286299)) (node (lf 7822338331541218279556) (lf 112162266251316) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 942183) (lf 1071964473856475204) (lf 942183) (lf 942183)) (node (lf 14093884496544902398014) (lf 1098959680724058132) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1204363) (lf 3391803) (lf 1098968476817080356) (lf 1204363)) (node (lf 828755251310133384) (lf 1135024762163740739) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8707854109071898132620) (lf 698140414741495816) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906726091) (lf 630578719320277000) (lf 15906726091) (lf 15906726091))) (node (node (lf 7453250302387237781643) (lf 3162479) (lf 1062950674377670712) (lf 7453250302387237781643)) (node (lf 1499191) (lf 109961766567966) (lf 1499191) (lf 1499191)) (node (lf 48934106587159) (lf 137998239318030) (lf 48934106587159) (lf 48934106587159)) (node (lf 112434528969722038816768052) (lf 140746615881736) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14295474325) (lf 11544101027) (lf 1071971067906162768) (lf 14295474325)) (node (lf 8389107765) (lf 918833291573428276) (lf 8389107765) (lf 8389107765)) (node (lf 8389369885) (lf 1130538757407031332) (lf 8389369885) (lf 8389369885)) (node (lf 66528306077785) (lf 1153011674090078222) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10551960982613777399830) (lf 1144021519950659638) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 48933703852103) (lf 109963377180726) (lf 48933703852103) (lf 48933703852103)) (node (lf 1990851) (lf 129752774836294) (lf 1990851) (lf 1990851)) (node (lf 1157564759124410592) (lf 7231862349700968775702) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 9463472261) (lf 3457353) (lf 9003056033251550101540) (lf 9463472261)) (node (lf 130303739076749) (lf 954855490448949276) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712209) (lf 137997836812296) (lf 1712209) (lf 1712209)) (node (lf 1135037413930598604) (lf 7674512142180183867400) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 918828892453707908) (lf 3449251) (lf 107758045675588) (lf 918828892453707908)) (node (lf 135801968418967) (lf 109962706878536) (lf 135801968418967) (lf 135801968418967)) (node (lf 135254830145686) (lf 1130511268542185492) (lf 135254830145686) (lf 135254830145686)) (node (lf 139104664330421) (lf 738667310608580620) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10256777044239291965458) (lf 13087654060) (lf 1062977062656868440) (lf 10256777044239291965458)) (node (lf 12819226783) (lf 16912842876) (lf 12819226783) (lf 12819226783)) (node (lf 8523604055) (lf 1130537658029604902) (lf 8523604055) (lf 8523604055)) (node (lf 136905641238713) (lf 936826793724870670) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1351843) (lf 15033172035) (lf 1351843) (lf 1351843)) (node (lf 99135754527527676485877828) (lf 117661166649416) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638241477) (lf 1130534362313244752) (lf 15638241477) (lf 15638241477)) (node (lf 3514795) (lf 8560117995003019984918) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1543626759) (lf 3424599) (lf 140748629000230) (lf 1543626759)) (node (lf 1071961176664227982) (lf 6715425576528734748700) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5839167571) (lf 698140415009931276) (lf 5839167571) (lf 5839167571)) (node (lf 1144045712696983726) (lf 1153012773199069192) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 5435940873) (lf 116561319460899) (lf 1098986069003272260) (lf 5435940873)) (node (lf 12416639157) (lf 963870387090407478) (lf 12416639157) (lf 12416639157)) (node (lf 12691900407449987481672) (lf 1130494776001740822) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 69826975031351) (lf 140746884169740) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 118208171532423) (lf 1425443) (lf 1153055660595642472) (lf 118208171532423)) (node (lf 46734412128261) (lf 13423198280) (lf 46734412128261) (lf 46734412128261)) (node (lf 12986944728738600517712) (lf 1107986673805738040) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14020088513050138345532) (lf 8560027921910960783380) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 125906229502117) (lf 963880284506996808) (lf 125906229502117) (lf 125906229502117)) (node (lf 1925323) (lf 123159664394326) (lf 1925323) (lf 1925323)) (node (lf 7986798663) (lf 135250333057112) (lf 7986798663) (lf 7986798663)) (node (lf 3375389) (lf 1044917583902081046) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 548871) (lf 3309863) (lf 828752497295687716) (lf 548871)) (node (lf 8486322021408760414342) (lf 1008922871206674499) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 121510062301381) (lf 9150548947436481200212) (lf 121510062301381) (lf 121510062301381)) (node (lf 1117020816129425608) (lf 1130537662861443182) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 13490266249) (lf 3490145) (lf 101160975908920) (lf 13490266249)) (node (lf 134702322573477) (lf 9150539909450900865052) (lf 134702322573477) (lf 134702322573477)) (node (lf 134704470319301) (lf 140754333827084) (lf 134704470319301) (lf 134704470319301)) (node (lf 9224480056519836713138) (lf 140746615734280) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 29139004465157) (lf 918821190502998046) (lf 135247849783366) (lf 29139004465157)) (node (lf 1564843) (lf 1144026466813460556) (lf 1564843) (lf 1564843)) (node (lf 1663131) (lf 1130511269615927332) (lf 1663131) (lf 1663131)) (node (lf 9372063017957968363702) (lf 6051207674188580175886) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1286173) (lf 12214362166) (lf 1286173) (lf 1286173)) (node (lf 56630687899719) (lf 136351522422836) (lf 56630687899719) (lf 56630687899719)) (node (lf 1892581) (lf 140750642249755) (lf 1892581) (lf 1892581)) (node (lf 141304358953151) (lf 9002947938064399990804) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 7158066364012550996100) (lf 3178821) (lf 8560226089090658467876) (lf 7158066364012550996100)) (node (lf 1044936279962468488) (lf 1135030259721961539) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 14027415695) (lf 1130494775062216712) (lf 14027415695) (lf 14027415695)) (node (lf 1941613) (lf 1152998479547695112) (lf 1941613) (lf 1941613))) (node (node (lf 42333143932933) (lf 3457393) (lf 140749837107256) (lf 42333143932933)) (node (lf 65424767508503) (lf 123155906297886) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426915254295) (lf 1130531059349127182) (lf 65426915254295) (lf 65426915254295)) (node (lf 136905641320629) (lf 1153052355618258952) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 99516339626117) (lf 1597608) (lf 8707908152260916215888) (lf 99516339626117)) (node (lf 16980091061) (lf 1135006073687605300) (lf 16980091061) (lf 16980091061)) (node (lf 15101304989) (lf 882796796832153638) (lf 15101304989) (lf 15101304989)) (node (lf 13872496543863466164312) (lf 7674674275065304383502) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14966579351) (lf 13423370312) (lf 14966579351) (lf 14966579351)) (node (lf 48933166964745) (lf 123157516910646) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315726437) (lf 138005084799046) (lf 7315726437) (lf 7315726437)) (node (lf 3162371) (lf 8560027923010472411158) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000375941) (lf 3342667) (lf 828753595599355942) (lf 10000375941)) (node (lf 1062944631225090188) (lf 819749700650844188) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6510223437) (lf 1130533257969762312) (lf 6510223437) (lf 6510223437)) (node (lf 1135037413527748780) (lf 675614715594063880) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 96217938911371) (lf 3391869) (lf 1107993268392083524) (lf 96217938911371)) (node (lf 9076653869361651925158) (lf 139649520828542) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426882133) (lf 85222083985428) (lf 66526426882133) (lf 66526426882133)) (node (lf 9298276040563618382004) (lf 7231952416195958210572) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 12282159251) (lf 109962706837576) (lf 140753058463832) (lf 12282159251)) (node (lf 1597507) (lf 1117004869317623884) (lf 1597507) (lf 1597507)) (node (lf 1843423) (lf 882806692436803640) (lf 1843423) (lf 1843423)) (node (lf 1153058410315186360) (lf 1071934784022446094) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1351717) (lf 16644595832) (lf 1351717) (lf 1351717)) (node (lf 128107132035209) (lf 139651399532616) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906676901) (lf 1107999867945271376) (lf 15906676901) (lf 15906676901)) (node (lf 3260681) (lf 882787995034877974) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4764917767) (lf 3178841) (lf 1044926379995103270) (lf 4764917767)) (node (lf 12282405043) (lf 100066027552796) (lf 12282405043) (lf 12282405043)) (node (lf 16309215443) (lf 828747552983023628) (lf 16309215443) (lf 16309215443)) (node (lf 909417) (lf 828737104132898824) (lf 909417) (lf 909417))) (node (node (lf 663565) (lf 107213927710748) (lf 1153049061109858372) (lf 663565)) (node (lf 16711622839) (lf 14228455508) (lf 16711622839) (lf 16711622839)) (node (lf 778323) (lf 1130511268676403222) (lf 778323) (lf 778323)) (node (lf 136905775538391) (lf 9002947933666353479692) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 10134659209) (lf 112161863598147) (lf 1153055660864077932) (lf 10134659209)) (node (lf 97926681115941660810297348) (lf 15033811040) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1585320401323098192) (lf 107762541969476) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 141304224719037) (lf 828743699994705940) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 8412526040113556504708) (lf 1144024264971190339) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 59928820162635) (lf 136354475212896) (lf 59928820162635) (lf 59928820162635)) (node (lf 16577798375) (lf 17181925464) (lf 16577798375) (lf 16577798375)) (node (lf 3490077) (lf 140747555405846) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1138821) (lf 3326251) (lf 882795691616272420) (lf 1138821)) (node (lf 128104447402149) (lf 1135023662652096579) (lf 128104447402149) (lf 128104447402149)) (node (lf 121510062301325) (lf 9372062998708729348180) (lf 121510062301325) (lf 121510062301325)) (node (lf 1117020816129196200) (lf 140754334679156) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 5033271307) (lf 3195235) (lf 140749836959800) (lf 5033271307)) (node (lf 134702859460773) (lf 11275583518) (lf 134702859460773) (lf 134702859460773)) (node (lf 134704470204565) (lf 738675560569667598) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727597867093) (lf 9002947931467330224136) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10182981046450943836164) (lf 963857187447791646) (lf 140753058463814) (lf 10182981046450943836164)) (node (lf 1466523) (lf 1144030864859971668) (lf 1466523) (lf 1466523)) (node (lf 6510321741) (lf 1130517866685792292) (lf 6510321741) (lf 6510321741)) (node (lf 9372058511608756486326) (lf 7231862345302922264590) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 85837127663780156267462668) (lf 918841538581725238) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12027736542807803314182) (lf 8265042163909842763828) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1876131) (lf 114354578571291) (lf 1876131) (lf 1876131)) (node (lf 9445881521099197104318) (lf 1062930883168370708) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 2483101701) (lf 3342661) (lf 9076734923155465437220) (lf 2483101701)) (node (lf 11611234443) (lf 1144050653250650179) (lf 11611234443) (lf 11611234443)) (node (lf 16040681615) (lf 1130511267736879112) (lf 16040681615) (lf 16040681615)) (node (lf 8389501005) (lf 6789041405042750504968) (lf 8389501005) (lf 8389501005))) (node (node (lf 95118293049477) (lf 3195253) (lf 9003074058645175894072) (lf 95118293049477)) (node (lf 93696104730988573316399126) (lf 9150503881753393463326) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103367511432038939215151174) (lf 698140415546802196) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139104933028069) (lf 6789041407241773760524) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 7822230220957683957892) (lf 112163273637964) (lf 1153049061915164752) (lf 7822230220957683957892)) (node (lf 1135011022027194524) (lf 963870387358842934) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 16980353229) (lf 936839992360697894) (lf 16980353229) (lf 16980353229)) (node (lf 141303956300021) (lf 882783596988366862) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 1302685) (lf 13691805772) (lf 1302685) (lf 1302685)) (node (lf 44535120437257) (lf 7896107283534492270646) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852630117) (lf 17181925446) (lf 7852630117) (lf 7852630117)) (node (lf 3260675) (lf 747680006213517334) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13221666949) (lf 3490125) (lf 8707691956389057855526) (lf 13221666949)) (node (lf 96218744414351) (lf 963864888726962204) (lf 96218744414351) (lf 96218744414351)) (node (lf 663625) (lf 1130537656016338952) (lf 663625) (lf 663625)) (node (lf 1648386740300103782) (lf 738665110377365512) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 10671480967) (lf 3539325) (lf 8707800059272789360708) (lf 10671480967)) (node (lf 9076653868811560468630) (lf 12080971828) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287332425) (lf 1062934734143586324) (lf 53332287332425) (lf 53332287332425)) (node (lf 2023543) (lf 1153022669072302092) (lf 2023543) (lf 2023543))) (node (node (lf 14429708439) (lf 116559776604244) (lf 140753326932056) (lf 14429708439)) (node (lf 680003) (lf 1135023665873649748) (lf 680003) (lf 680003)) (node (lf 14967038111) (lf 936849887965347896) (lf 14967038111) (lf 14967038111)) (node (lf 1007731) (lf 6051207677487115059220) (lf 1007731) (lf 1007731))) (node (node (lf 10773348927598900822020) (lf 16913031292) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 127557309112456) (lf 136353133035596) (lf 127557309112456) (lf 127557309112456)) (node (lf 9003074085041038983332) (lf 127553751547992) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3195157) (lf 936831191234428950) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11208302727) (lf 3342681) (lf 140748629147686) (lf 11208302727)) (node (lf 16308953267) (lf 116558702215196) (lf 16308953267) (lf 16308953267)) (node (lf 1744981) (lf 85221546967052) (lf 1744981) (lf 1744981)) (node (lf 893009) (lf 882780299661443080) (lf 893009) (lf 893009))) (node (node (lf 1543675923) (lf 13087506460) (lf 1153055658179723332) (lf 1543675923)) (node (lf 16711622825) (lf 16912810108) (lf 16711622825) (lf 16711622825)) (node (lf 1810643) (lf 85222218203158) (lf 1810643) (lf 1810643)) (node (lf 140204444672183) (lf 1062926485121859596) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 12416376969) (lf 12080144436) (lf 12416376969) (lf 12416376969)) (node (lf 112713432342661) (lf 963880283097710664) (lf 112713432342661) (lf 112713432342661)) (node (lf 141302345474257) (lf 107758045659163) (lf 141302345474257) (lf 141302345474257)) (node (lf 9445872513900345131228) (lf 9002839851673342902292) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1324114368157466630) (lf 963882476215304259) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 59928820162629) (lf 139654620758136) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577781927) (lf 1130534363923857512) (lf 16577781927) (lf 16577781927)) (node (lf 3440927) (lf 1153051257046138902) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1138823) (lf 3178809) (lf 936838887815823396) (lf 1138823)) (node (lf 101716168319113) (lf 1008923970718318659) (lf 101716168319113) (lf 101716168319113)) (node (lf 130305886822541) (lf 1130480481410842632) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315742795) (lf 5534653800828964536328) (lf 7315742795) (lf 7315742795))) (node (node (lf 11476770955) (lf 3178857) (lf 9002947957855609290808) (lf 11476770955)) (node (lf 9002857885867424759956) (lf 11678236702) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098995421161226388) (lf 828747553117241358) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 68727329169461) (lf 1062924286098604040) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14295408787) (lf 1134993975838007326) (lf 140753863868486) (lf 14295408787)) (node (lf 2056347) (lf 1425580) (lf 2056347) (lf 2056347)) (node (lf 8389369941) (lf 1130531060825522212) (lf 8389369941) (lf 8389369941)) (node (lf 66528440393785) (lf 8560027918612425900046) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 8117414155484147122316) (lf 1116999922186387510) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 44535120453701) (lf 8265096207105371308084) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892515) (lf 8255111238) (lf 1892515) (lf 1892515)) (node (lf 141304358969569) (lf 9003056024455457079316) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 4630618117) (lf 3293511) (lf 1071946878650351652) (lf 4630618117)) (node (lf 15771984011) (lf 86871887822876) (lf 15771984011) (lf 15771984011)) (node (lf 130855844003982) (lf 1130517864806744072) (lf 130855844003982) (lf 130855844003982)) (node (lf 139104127590605) (lf 639585919782993928) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 774704907278172292) (lf 3277175) (lf 9076897063737167347768) (lf 774704907278172292)) (node (lf 135802102669479) (lf 11678351528) (lf 135802102669479) (lf 135802102669479)) (node (lf 135254830145746) (lf 747682760227078164) (lf 135254830145746) (lf 135254830145746)) (node (lf 136905641205941) (lf 7674512144379207122956) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 47830836371463) (lf 123158389915744) (lf 1153051260938453072) (lf 47830836371463)) (node (lf 8523341855) (lf 14228488276) (lf 8523341855) (lf 8523341855)) (node (lf 1826911) (lf 1130531060959739942) (lf 1826911) (lf 1826911)) (node (lf 141303956299961) (lf 936826793187917838) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 303139) (lf 14362632278) (lf 303139) (lf 303139)) (node (lf 57730333810761) (lf 9150503894947532996662) (lf 57730333810761) (lf 57730333810761)) (node (lf 7852564517) (lf 1130531063778312272) (lf 7852564517) (lf 7852564517)) (node (lf 3350935) (lf 1153012774138593302) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1006706695) (lf 3473749) (lf 882796792335859750) (lf 1006706695)) (node (lf 855780147877691534) (lf 918829991964803100) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15101206729) (lf 140754333794312) (lf 15101206729) (lf 15101206729)) (node (lf 17114718439) (lf 1153011673687425032) (lf 17114718439) (lf 17114718439))) (node (node (lf 1006739465) (lf 3441023) (lf 1153035866970128452) (lf 1006739465)) (node (lf 1405189058262908980) (lf 1116991674909655092) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 12691792317210438565960) (lf 1130538756333289492) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 66528440148023) (lf 8560172032700990390284) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 100615985488019) (lf 138550008840259) (lf 140753998102616) (lf 100615985488019)) (node (lf 1613893) (lf 12215238710) (lf 1613893) (lf 1613893)) (node (lf 1843297) (lf 1062950677531951160) (lf 1843297) (lf 1843297)) (node (lf 2056427) (lf 6789140490831622602772) (lf 2056427) (lf 2056427))) (node (node (lf 125905692598437) (lf 918844288233209928) (lf 125905692598437) (lf 125905692598437)) (node (lf 12175328511995280900106) (lf 123159530176596) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 7047274535) (lf 138004547862616) (lf 7047274535) (lf 7047274535)) (node (lf 3227927) (lf 140747555258390) (lf 3227927) (lf 3227927)))) (node (node (node (lf 747680011046158471) (lf 3473755) (lf 1153051258119880742) (lf 747680011046158471)) (node (lf 64324987412501) (lf 138548935098396) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327403610181) (lf 1044920335097200652) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986913395) (lf 1153029265873731592) (lf 7986913395) (lf 7986913395))) (node (node (lf 14161191059) (lf 1116978477548462108) (lf 1062963868517138502) (lf 14161191059)) (node (lf 1007679) (lf 963880282695057480) (lf 1007679) (lf 1007679)) (node (lf 1827027) (lf 1130534358420930582) (lf 1827027) (lf 1827027)) (node (lf 140204310421719) (lf 1153049057351761932) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1515657) (lf 954870335466537012) (lf 1515657) (lf 1515657)) (node (lf 117111747289221) (lf 7379517383576880857140) (lf 117111747289221) (lf 117111747289221)) (node (lf 1153045214564942032) (lf 1044942876092203076) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 9335178535360133824700) (lf 882786896731209748) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 127005338443943) (lf 1008918479804039244) (lf 127005338443943) (lf 127005338443943)) (node (lf 100344827939109294114947140) (lf 9371900862525073948744) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13282196222757368004680) (lf 140754334580840) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3178789) (lf 747687702794911780) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 155653) (lf 3162407) (lf 7231952429390097743908) (lf 155653)) (node (lf 6715398561535624495238) (lf 1144026463994478659) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 114912724082885) (lf 9150539935839179931724) (lf 114912724082885) (lf 114912724082885)) (node (lf 136904835899561) (lf 1108015261108060268) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11342520453) (lf 3408225) (lf 8707746009480191049784) (lf 11342520453)) (node (lf 64324987297813) (lf 9298077833243826683932) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762089264516544363790356) (lf 1130537656284774412) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577880275) (lf 1071931485487415304) (lf 16577880275) (lf 16577880275))) (node (node (lf 1220629) (lf 13087522846) (lf 129749620555846) (lf 1220629)) (node (lf 1548443) (lf 963882481718313036) (lf 1548443) (lf 1548443)) (node (lf 2056403) (lf 747687708499165220) (lf 2056403) (lf 2056403)) (node (lf 140204310192311) (lf 6051198666989325418510) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1302683) (lf 1135014320561684532) (lf 1302683) (lf 1302683)) (node (lf 8412634141899923931268) (lf 116560312827956) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 843811) (lf 1130534361507938372) (lf 843811) (lf 843811)) (node (lf 14093884496544365527102) (lf 140747421040660) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1335435) (lf 3522875) (lf 1107975676206039076) (lf 1335435)) (node (lf 1044936279962468516) (lf 1135024766928781398) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8707854107422429315212) (lf 738675560167014408) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726059) (lf 7674476113383164837896) (lf 15906726059) (lf 15906726059))) (node (node (lf 1155085) (lf 3244399) (lf 1071957873766629432) (lf 1155085)) (node (lf 34638441930775) (lf 112160789856286) (lf 34638441930775) (lf 34638441930775)) (node (lf 52232775720983) (lf 936833944174329870) (lf 52232775720983) (lf 52232775720983)) (node (lf 112434676557187076642734132) (lf 1153049057083326472) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 12147925125) (lf 13087637672) (lf 1098992666073038928) (lf 12147925125)) (node (lf 8389107741) (lf 954862088592457780) (lf 8389107741) (lf 8389107741)) (node (lf 15101305045) (lf 140754334023716) (lf 15101305045) (lf 15101305045)) (node (lf 66528306077753) (lf 7674593210272011567118) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10551960982613777399822) (lf 13422362659) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 57729796874311) (lf 112162400469046) (lf 57729796874311) (lf 57729796874311)) (node (lf 1990819) (lf 138004547862598) (lf 1990819) (lf 1990819)) (node (lf 141304291885280) (lf 738672806958759958) (lf 141304291885280) (lf 141304291885280)))) (node (node (node (lf 10000343173) (lf 3195211) (lf 9076861023945032040484) (lf 10000343173)) (node (lf 130304812884109) (lf 1116985077034582044) (lf 130304812884109) (lf 130304812884109)) (node (lf 5436448841) (lf 1044920334828765192) (lf 5436448841) (lf 5436448841)) (node (lf 1135037413930598572) (lf 666607517547266056) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1171471) (lf 3187075) (lf 1044942872669372484) (lf 1171471)) (node (lf 135802505322663) (lf 112161730134092) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108007568553951382) (lf 85222083837972) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 134705544077493) (lf 8560027917512914272268) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10256777044238822162438) (lf 1409187) (lf 1071984262045827160) (lf 10256777044238822162438)) (node (lf 17114325167) (lf 17047060606) (lf 17114325167) (lf 17114325167)) (node (lf 6376054815) (lf 1107976778201088038) (lf 6376054815) (lf 6376054815)) (node (lf 141303956185273) (lf 8560226076996030562318) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1368227) (lf 15033983072) (lf 1368227) (lf 1368227)) (node (lf 128107132035269) (lf 123158724870216) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241445) (lf 1098992668690514000) (lf 15638241445) (lf 15638241445)) (node (lf 3383707) (lf 8707691947592964833302) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2617368583) (lf 3473751) (lf 936839987864404006) (lf 2617368583)) (node (lf 8781505959233624260750) (lf 98966515908636) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430150867) (lf 738675560435449868) (lf 14430150867) (lf 14430150867)) (node (lf 7449976937) (lf 7231952413996934955016) (lf 7449976937) (lf 7449976937))) (node (node (lf 663567) (lf 117660831105059) (lf 1107993268392230980) (lf 663567)) (node (lf 136901614297269) (lf 1116992774421282870) (lf 136901614297269) (lf 136901614297269)) (node (lf 778333) (lf 828747553654112278) (lf 778333) (lf 778333)) (node (lf 113039213253971786519593014) (lf 936825694213242892) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 118209782210711) (lf 1425571) (lf 1153056760107286632) (lf 118209782210711)) (node (lf 97926681115943860034904130) (lf 13691633740) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1585320401457348696) (lf 1130538758749208632) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 114852565098911132447113276) (lf 747678906701889556) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 8412526040113757855906) (lf 1117002666804314179) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1663115) (lf 136353804124246) (lf 1663115) (lf 1663115)) (node (lf 7986798631) (lf 138005219033176) (lf 7986798631) (lf 7986798631)) (node (lf 3391773) (lf 1062931982679998486) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 286739) (lf 3326247) (lf 8560118002699601379364) (lf 286739)) (node (lf 8486322024707295297670) (lf 1008922877850550356) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130306155323589) (lf 9298122900026426048596) (lf 130306155323589) (lf 130306155323589)) (node (lf 1117020816129425576) (lf 1130538762373087342) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 900812293645844612) (lf 3514795) (lf 1044936275599605816) (lf 900812293645844612)) (node (lf 134702322573461) (lf 9298113862040845713436) (lf 134702322573461) (lf 134702322573461)) (node (lf 117112149942421) (lf 698139315632504846) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007157) (lf 936823495189987336) (lf 2007157) (lf 2007157))) (node (node (lf 46731190509573) (lf 918841536971112478) (lf 17180590150) (lf 46731190509573)) (node (lf 1564827) (lf 963886879764824148) (lf 1564827) (lf 1564827)) (node (lf 9224371956932425629850) (lf 90170355925028) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9372063017957968232630) (lf 7674521152677973508110) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 10478164980977407000588) (lf 13087719478) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 47833655336967) (lf 138550545711156) (lf 47833655336967) (lf 47833655336967)) (node (lf 1925349) (lf 140750642962500) (lf 1925349) (lf 1925349)) (node (lf 9445881521099734106334) (lf 9076734914359372414996) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1089541) (lf 3195205) (lf 8707800041680603316260) (lf 1089541)) (node (lf 1044936279962452104) (lf 1135030264486920288) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 16040845521) (lf 828747552714588168) (lf 16040845521) (lf 16040845521)) (node (lf 8389501035) (lf 5460875831733246869512) (lf 8389501035) (lf 8389501035))) (node (node (lf 95118293049483) (lf 3482023) (lf 9003056044246666379320) (lf 95118293049483)) (node (lf 65424633159703) (lf 136350046027806) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426781003847) (lf 1062934733740933134) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104664576213) (lf 1153055654153191432) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 117108525670533) (lf 109962438402120) (lf 8781695128555888640080) (lf 117108525670533)) (node (lf 12684992669) (lf 1144013272942362676) (lf 12684992669) (lf 12684992669)) (node (lf 14832804045) (lf 1130511269750145062) (lf 14832804045) (lf 14832804045)) (node (lf 13872496543863466164280) (lf 828740402667782158) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12819095695) (lf 13690830883) (lf 12819095695) (lf 12819095695)) (node (lf 57729259986953) (lf 136351656640566) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852597349) (lf 138005219033158) (lf 7852597349) (lf 7852597349)) (node (lf 3187075) (lf 8707601875600417259542) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074117765) (lf 3375437) (lf 7674674288259443916838) (lf 11074117765)) (node (lf 1062952877763674252) (lf 11544002588) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 663629) (lf 1071941932593037320) (lf 663629) (lf 663629)) (node (lf 1957999) (lf 7674521149379438624776) (lf 1957999) (lf 1957999))) (node (node (lf 10671480971) (lf 3416479) (lf 140750642266180) (lf 10671480971)) (node (lf 9076653869361651925142) (lf 100067236446262) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287348809) (lf 137998642118676) (lf 53332287348809) (lf 53332287348809)) (node (lf 9150688575524852891828) (lf 7674674273965792755724) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 14429642899) (lf 109964250415176) (lf 1071986461069115480) (lf 14429642899)) (node (lf 565315) (lf 1135019267827138636) (lf 565315) (lf 565315)) (node (lf 17114603743) (lf 1130511270958104632) (lf 17114603743) (lf 17114603743)) (node (lf 1153058410180968632) (lf 140747018534926) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1315079680977813508) (lf 16912449571) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 127557309112516) (lf 116561923440716) (lf 127557309112516) (lf 127557309112516)) (node (lf 16443547845) (lf 1107999865797787728) (lf 16443547845) (lf 16443547845)) (node (lf 3293449) (lf 7674728322658879438870) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4765048839) (lf 3211609) (lf 1062940778773020710) (lf 4765048839)) (node (lf 12148170899) (lf 7896026204447548293148) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 1130504670935449612) (lf 14430134419) (lf 14430134419)) (node (lf 909393) (lf 1153022668803866632) (lf 909393) (lf 909393))) (node (node (lf 663561) (lf 878301993364799516) (lf 9076861041537218084932) (lf 663561)) (node (lf 12416622761) (lf 14362673238) (lf 12416622761) (lf 12416622761)) (node (lf 778315) (lf 85222218055702) (lf 778315) (lf 778315)) (node (lf 136905775538359) (lf 9076734909961325903884) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 12416376981) (lf 117660831826006) (lf 1153056760912593012) (lf 12416376981)) (node (lf 97926681115943859833552900) (lf 16644423800) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 141302345490641) (lf 138001863196740) (lf 141302345490641) (lf 141302345490641)) (node (lf 141304224653533) (lf 7674674278363839266836) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1368103) (lf 1144024269602144328) (lf 1368103) (lf 1368103)) (node (lf 59928551710789) (lf 138553498501216) (lf 59928551710789) (lf 59928551710789)) (node (lf 15638257831) (lf 1062977065811017832) (lf 15638257831) (lf 15638257831)) (node (lf 3522845) (lf 9003056025554968707094) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204357) (lf 3424565) (lf 7674728330355460833316) (lf 1204357)) (node (lf 101716168335497) (lf 1135023667417153620) (lf 101716168335497) (lf 101716168335497)) (node (lf 130306155323533) (lf 9150593984532266614870) (lf 130306155323533) (lf 130306155323533)) (node (lf 1117020815994978472) (lf 140754334695542) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 2885804043) (lf 3228003) (lf 936849883469054008) (lf 2885804043)) (node (lf 134702322458773) (lf 918826693564137502) (lf 134702322458773) (lf 134702322458773)) (node (lf 1098999269653364932) (lf 738668412469018638) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 68727597867061) (lf 9076734907762302648328) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10182981059645083369476) (lf 963877533244899358) (lf 1108015258624950342) (lf 10182981059645083369476)) (node (lf 2056371) (lf 1117010366607327318) (lf 2056371) (lf 2056371)) (node (lf 8389402717) (lf 90170356072484) (lf 8389402717) (lf 8389402717)) (node (lf 2039929) (lf 738668408912248846) (lf 2039929) (lf 2039929))) (node (node (lf 10537312397) (lf 954870335600754742) (lf 10537312397) (lf 10537312397)) (node (lf 98531217821732469624815622) (lf 9150485879449511854132) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925351) (lf 114359611818054) (lf 1925351) (lf 1925351)) (node (lf 9408965512754617893054) (lf 1071938082557329428) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4630585349) (lf 3162439) (lf 1153035864822644772) (lf 4630585349)) (node (lf 15772000427) (lf 1144050657881211000) (lf 15772000427) (lf 15772000427)) (node (lf 16040845455) (lf 85221278531592) (lf 16040845455) (lf 16040845455)) (node (lf 139104127639757) (lf 7231763262812585050120) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 112710479093893) (lf 3277173) (lf 9076861034940148318264) (lf 112710479093893)) (node (lf 135802102669491) (lf 9371900839435329765406) (lf 135802102669491) (lf 135802102669491)) (node (lf 103366625961301253300994070) (lf 1130485979774369812) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139104933028053) (lf 639588117598289932) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1237015) (lf 116559507521571) (lf 8781713142954398154832) (lf 1237015)) (node (lf 1564735) (lf 1135007173199233078) (lf 1564735) (lf 1564735)) (node (lf 14832738461) (lf 1130517866820010022) (lf 14832738461) (lf 14832738461)) (node (lf 136905775554793) (lf 7674728318260832927758) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1843359) (lf 14227767363) (lf 1843359) (lf 1843359)) (node (lf 57730333745221) (lf 9150485880549023481910) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315693637) (lf 114359611883600) (lf 7315693637) (lf 7315693637)) (node (lf 3285391) (lf 7674593214670058078230) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221798021) (lf 3375445) (lf 1153022670817132582) (lf 13221798021)) (node (lf 131404458746023) (lf 1116987276057837596) (lf 131404458746023) (lf 131404458746023)) (node (lf 794705) (lf 1107970729612066824) (lf 794705) (lf 794705)) (node (lf 17114718443) (lf 7674584199774221926408) (lf 17114718443) (lf 17114718443))) (node (node (lf 11745222791) (lf 3359103) (lf 8781587035567761784900) (lf 11745222791)) (node (lf 1515577) (lf 900818892795478068) (lf 1515577) (lf 1515577)) (node (lf 66526963769429) (lf 1130533258775068692) (lf 66526963769429) (lf 66526963769429)) (node (lf 69827109511283) (lf 882782497476739084) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 12282159239) (lf 116561320181844) (lf 140753461166168) (lf 12282159239)) (node (lf 1614019) (lf 1144052855360962684) (lf 1614019) (lf 1614019)) (node (lf 2089183) (lf 1130517868027969592) (lf 2089183) (lf 2089183)) (node (lf 2072827) (lf 6124994653782087483412) (lf 2072827) (lf 2072827))) (node (node (lf 10773348927598900822020) (lf 17046986878) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1044949476249731208) (lf 138552156323916) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1892455) (lf 138004279394392) (lf 1892455) (lf 1892455)) (node (lf 3277077) (lf 82469278236694) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10134610055) (lf 3359067) (lf 8781695105466144456742) (lf 10134610055)) (node (lf 16308920467) (lf 117658213859356) (lf 16308920467) (lf 16308920467)) (node (lf 48933972369429) (lf 137998105100300) (lf 48933972369429) (lf 48933972369429)) (node (lf 860241) (lf 8560172030501967134728) (lf 860241) (lf 860241))) (node (node (lf 3422740499) (lf 900827138327379996) (lf 1153056757691367492) (lf 3422740499)) (node (lf 1116994424628740264) (lf 17047027838) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 1810635) (lf 137998776336406) (lf 1810635) (lf 1810635)) (node (lf 136905775440087) (lf 1071933684510818316) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1220745) (lf 13087703092) (lf 1220745) (lf 1220745)) (node (lf 117111478853765) (lf 1117002670428586056) (lf 117111478853765) (lf 117111478853765)) (node (lf 15101305041) (lf 107762542116932) (lf 15101305041) (lf 15101305041)) (node (lf 9445872513900345131196) (lf 1153022669609173012) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10847144912192639614982) (lf 963882483530252364) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535388872717) (lf 139654889193596) (lf 44535388872717) (lf 44535388872717)) (node (lf 1108016365787996326) (lf 1130537662458789992) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3473695) (lf 1153052356557783062) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1204359) (lf 3211577) (lf 90165859631140) (lf 1204359)) (node (lf 128105521160357) (lf 1008923977362178134) (lf 128105521160357) (lf 128105521160357)) (node (lf 8707854109071898132676) (lf 698136016694919176) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449960523) (lf 6124949611188743929864) (lf 7449960523) (lf 7449960523))) (node (node (lf 13624254603) (lf 3211625) (lf 9076734934150581715000) (lf 13624254603)) (node (lf 9002839869819446395028) (lf 98966650126366) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002017000365523092) (lf 1130504671069667342) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 112434676557187077582389332) (lf 1071931485487562760) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 99516339626131) (lf 1135014319085289502) (lf 140753998102598) (lf 99516339626131)) (node (lf 9224227824150015983770) (lf 116559910895700) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6241820701) (lf 1062939682415673380) (lf 6241820701) (lf 6241820701)) (node (lf 66528440295513) (lf 8781388847497343172622) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1302559) (lf 1135007169977540662) (lf 1302559) (lf 1302559)) (node (lf 48933166964805) (lf 9150539922645040398388) (lf 48933166964805) (lf 48933166964805)) (node (lf 1990891) (lf 16845045830) (lf 1990891) (lf 1990891)) (node (lf 141304224751841) (lf 9076861015148939018260) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 2483200005) (lf 3342663) (lf 1098968476817227812) (lf 2483200005)) (node (lf 95119232770189) (lf 94569275555868) (lf 95119232770189) (lf 95119232770189)) (node (lf 1071978771065159822) (lf 74772696489992) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 139104127590573) (lf 9076437670186895654920) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 918820095354028164) (lf 3309943) (lf 1153055657374416952) (lf 918820095354028164)) (node (lf 135802102669463) (lf 98967590600756) (lf 135802102669463) (lf 135802102669463)) (node (lf 122060220809366) (lf 1130494775867523092) (lf 122060220809366) (lf 122060220809366)) (node (lf 136905641074869) (lf 1153002877862707212) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 47832447049751) (lf 136352529449080) (lf 9076897076931306881104) (lf 47832447049751)) (node (lf 12819292335) (lf 14362706006) (lf 12819292335) (lf 12819292335)) (node (lf 6510338135) (lf 1062940781927301158) (lf 6510338135) (lf 6510338135)) (node (lf 136905775456441) (lf 78071231725582) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 319523) (lf 14362001475) (lf 319523) (lf 319523)) (node (lf 48933703852041) (lf 9150548930943806783542) (lf 48933703852041) (lf 48933703852041)) (node (lf 6778560549) (lf 1062963871671484496) (lf 6778560549) (lf 6778560549)) (node (lf 3416479) (lf 828744799506333718) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1543577607) (lf 3539285) (lf 1153029267886997542) (lf 1543577607)) (node (lf 1071961176664260774) (lf 954858788983832604) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 123709085556937) (lf 698136016963354636) (lf 123709085556937) (lf 123709085556937)) (node (lf 140203773452463) (lf 747672309632122888) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 122893) (lf 3506559) (lf 1044942872669519940) (lf 122893)) (node (lf 171531867463734) (lf 12215189558) (lf 171531867463734) (lf 171531867463734)) (node (lf 12691900407449987498068) (lf 140754333892628) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 69826975260759) (lf 1153029266142167052) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 118208171532435) (lf 138551552737404) (lf 8781713156148537688168) (lf 118208171532435)) (node (lf 46734412161093) (lf 963870387493060662) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332690018385) (lf 1130533261190987832) (lf 53332690018385) (lf 53332690018385)) (node (lf 2072701) (lf 738671707447132180) (lf 2072701) (lf 2072701))) (node (node (lf 99517145063557) (lf 954873085252239432) (lf 99517145063557) (lf 99517145063557)) (node (lf 1679563) (lf 136353669906516) (lf 1679563) (lf 1679563)) (node (lf 7986864231) (lf 130852286480472) (lf 7986864231) (lf 7986864231)) (node (lf 3277079) (lf 936831191771381782) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1122313) (lf 3490139) (lf 1153055656166457382) (lf 1122313)) (node (lf 31339638464533) (lf 139648446742556) (lf 31339638464533) (lf 31339638464533)) (node (lf 48933972254741) (lf 1130531059214909452) (lf 48933972254741) (lf 48933972254741)) (node (lf 111830139851395719213236274) (lf 936823494653034504) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 12013723795) (lf 1135014318951071772) (lf 1098992666072973382) (lf 12013723795)) (node (lf 94905178124558540946620442) (lf 1117002670025932872) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827019) (lf 1130537656955863062) (lf 1827019) (lf 1827019)) (node (lf 140204310421687) (lf 9076861010750892507148) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 101165137297544) (lf 1008905279020490804) (lf 101165137297544) (lf 101165137297544)) (node (lf 125907840311429) (lf 7896026217641687826484) (lf 125907840311429) (lf 125907840311429)) (node (lf 843877) (lf 1130531062973005892) (lf 843877) (lf 843877)) (node (lf 2089087) (lf 1153029266679037972) (lf 2089087) (lf 2089087))) (node (node (lf 100616656707719) (lf 1117004865827602499) (lf 100616656707719) (lf 100616656707719)) (node (lf 100344237589254090412032012) (lf 9150548940839411433544) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136904835915977) (lf 1071986464089030764) (lf 136904835915977) (lf 136904835915977)) (node (lf 3195173) (lf 7674593222366639472676) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 90119) (lf 3211559) (lf 828752496087728164) (lf 90119)) (node (lf 8486322024707362447522) (lf 1144026468625399884) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 130305886871749) (lf 9371900864724097204300) (lf 130305886871749) (lf 130305886871749)) (node (lf 128108474212521) (lf 1130538762238869612) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 13490004101) (lf 3440993) (lf 1153029269094957112) (lf 13490004101)) (node (lf 93089501971846011145191444) (lf 9371864809538799108124) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 102762974726248130400632852) (lf 1130538755796418572) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880243) (lf 1098953083654291464) (lf 16577880243) (lf 16577880243))) (node (node (lf 29139004465171) (lf 900806791725080606) (lf 130849266401350) (lf 29139004465171)) (node (lf 2056381) (lf 1117004869049188428) (lf 2056381) (lf 2056381)) (node (lf 1728667) (lf 1130504672546062372) (lf 1728667) (lf 1728667)) (node (lf 135805189939383) (lf 6789068429939049660430) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1269907) (lf 12214255651) (lf 1269907) (lf 1269907)) (node (lf 8412670170696942895236) (lf 117659824472116) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 942187) (lf 1130537660042870852) (lf 942187) (lf 942187)) (node (lf 115457101795695841518534718) (lf 936830092259754004) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1597579) (lf 3350935) (lf 140748494782500) (lf 1597579)) (node (lf 1044928033423917192) (lf 1144031966183538774) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8707854109071898083468) (lf 1130493675550572552) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040943819) (lf 630578720528236552) (lf 16040943819) (lf 16040943819))) (node (node (lf 1946263563) (lf 3285391) (lf 1098979471933505592) (lf 1946263563)) (node (lf 31339772698647) (lf 116558836432926) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426915254343) (lf 85221681332238) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104933028083) (lf 9076861008551869251592) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14295408773) (lf 1376291) (lf 1107999865461997648) (lf 14295408773)) (node (lf 12685058221) (lf 1008905284121002036) (lf 12685058221) (lf 12685058221)) (node (lf 15101305037) (lf 828753601303609382) (lf 15101305037) (lf 15101305037)) (node (lf 66528305946681) (lf 1153012773601722382) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 86441664369572064459407374) (lf 13423108168) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 44535120453641) (lf 116560447045686) (lf 44535120453641) (lf 44535120453641)) (node (lf 8929278100447367282850) (lf 130852286480454) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 141304291852512) (lf 7674584207470803320854) (lf 141304291852512) (lf 141304291852512)))) (node (node (node (lf 11074084997) (lf 3244363) (lf 1153051257985663012) (lf 11074084997)) (node (lf 846771849111306380) (lf 95669055619100) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5436448841) (lf 1130531058946473992) (lf 5436448841) (lf 5436448841)) (node (lf 1067481769849749676) (lf 1153002877594271752) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 2080497675) (lf 3219847) (lf 1062957271447289924) (lf 2080497675)) (node (lf 135801968320663) (lf 116559776645204) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287348821) (lf 137998641971220) (lf 53332287348821) (lf 53332287348821)) (node (lf 9298276040563618513108) (lf 1153011673955860492) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10256777044239291965446) (lf 1409091) (lf 1099005860212703320) (lf 10256777044239291965446)) (node (lf 17114325151) (lf 918844286689706056) (lf 17114325151) (lf 17114325151)) (node (lf 8523603999) (lf 1130538757541249062) (lf 8523603999) (lf 8523603999)) (node (lf 1153058410315284664) (lf 9076734911060837531662) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1400995) (lf 16644333688) (lf 1400995) (lf 1400995)) (node (lf 114912455598217) (lf 136352864600136) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443613413) (lf 1130537660848177232) (lf 16443613413) (lf 16443613413)) (node (lf 3178761) (lf 9002839852772854530070) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4764852231) (lf 3490135) (lf 8560226090190170095654) (lf 4764852231)) (node (lf 1466419) (lf 7822230220953321111580) (lf 1466419) (lf 1466419)) (node (lf 16309199059) (lf 747682759690207244) (lf 16309199059) (lf 16309199059)) (node (lf 7449976913) (lf 828737102924939272) (lf 7449976913) (lf 7449976913))) (node (node (lf 106505) (lf 878288799225069596) (lf 140750642413636) (lf 106505)) (node (lf 12416639145) (lf 13423149128) (lf 12416639145) (lf 12416639145)) (node (lf 761939) (lf 1130504671606538262) (lf 761939) (lf 761939)) (node (lf 113038991888536552793096246) (lf 8560226075896518934540) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 7896026205551422750854) (lf 1425475) (lf 9076870070726705397868) (lf 7896026205551422750854)) (node (lf 97926090784102505085681668) (lf 14228504660) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1585320401457348688) (lf 140754334187576) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304224719085) (lf 747678907909849108) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8412490009117514285188) (lf 1135017065582231619) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15772246155) (lf 138552827412566) (lf 15772246155) (lf 15772246155)) (node (lf 6912794663) (lf 17181139032) (lf 6912794663) (lf 6912794663)) (node (lf 3440925) (lf 1071939182068957206) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244331) (lf 8707691955289546227748) (lf 77978150488493595035746308)) (node (lf 101716168335525) (lf 1117009263874179139) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912724033677) (lf 9371909876321398472788) (lf 114912724033677) (lf 114912724033677)) (node (lf 1049465172316979368) (lf 140754334629998) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1138699) (lf 3539297) (lf 1062950674377523256) (lf 1138699)) (node (lf 101716973625493) (lf 9371900838335818137628) (lf 101716973625493) (lf 101716973625493)) (node (lf 134705007206597) (lf 698140415144149006) (lf 134705007206597) (lf 134705007206597)) (node (lf 68727329415253) (lf 8560226073697495678984) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 46732801187861) (lf 954849988058832926) (lf 1062977062656868422) (lf 46732801187861)) (node (lf 2056383) (lf 1117009267095699540) (lf 2056383) (lf 2056383)) (node (lf 1810525) (lf 137999715713060) (lf 1810525) (lf 1810525)) (node (lf 9150697582724241866934) (lf 6125057700878335901710) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10478164998020038606868) (lf 900819991971561526) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12027736550504451858498) (lf 139650057355316) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1990885) (lf 140750642700356) (lf 1990885) (lf 1990885)) (node (lf 9445881521099734106302) (lf 1153035863748902932) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 872488965) (lf 3260741) (lf 8781587017975575740452) (lf 872488965)) (node (lf 1342130965958639626) (lf 1144037459110920259) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 14966988943) (lf 1130504670667014152) (lf 14966988943) (lf 14966988943)) (node (lf 68726792478797) (lf 5534662808028219293704) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 112710479093899) (lf 3359091) (lf 9076843020541638803512) (lf 112710479093899)) (node (lf 93696104730989123407855654) (lf 138549069316126) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426781003799) (lf 1130534357884059662) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104664576181) (lf 1153056753664835592) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 117110136348821) (lf 109964250382408) (lf 9003056057440805912656) (lf 117110136348821)) (node (lf 16980091053) (lf 12215222326) (lf 16980091053) (lf 16980091053)) (node (lf 16980353237) (lf 91269867552806) (lf 16980353237) (lf 16980353237)) (node (lf 13872496543863466033208) (lf 9002839848374808018958) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14966579343) (lf 13691543628) (lf 14966579343) (lf 14966579343)) (node (lf 48933703852101) (lf 138550679928886) (lf 48933703852101) (lf 48933703852101)) (node (lf 7047258181) (lf 17180442651) (lf 7047258181) (lf 7047258181)) (node (lf 3195139) (lf 9076536757075279380502) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221601413) (lf 3391821) (lf 828753596807315494) (lf 13221601413)) (node (lf 8707709974640019669132) (lf 900814493943660572) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6510223433) (lf 1130534357481406472) (lf 6510223433) (lf 6510223433)) (node (lf 8523735147) (lf 675614716802023432) (lf 8523735147) (lf 8523735147))) (node (node (lf 11745222795) (lf 3441021) (lf 936856480538820676) (lf 11745222795)) (node (lf 9076626847213796245654) (lf 1425576) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526963769431) (lf 1044920335634071572) (lf 66526963769431) (lf 66526963769431)) (node (lf 9298262528114529304756) (lf 828739303156154380) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10671546503) (lf 112161730093132) (lf 1099008059235991640) (lf 10671546503)) (node (lf 581699) (lf 1144026467081896012) (lf 581699) (lf 581699)) (node (lf 1827031) (lf 101165472202808) (lf 1827031) (lf 1827031)) (node (lf 1024123) (lf 9076861011850404134926) (lf 1024123) (lf 1024123))) (node (node (lf 1315106070263537698) (lf 16912769148) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 114362699776136) (lf 117661435084876) (lf 114362699776136) (lf 114362699776136)) (node (lf 16443547813) (lf 1130538760359821392) (lf 16443547813) (lf 16443547813)) (node (lf 3326217) (lf 882787996242837526) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9597689991) (lf 3277145) (lf 1098969576328855590) (lf 9597689991)) (node (lf 16308936883) (lf 109961632350236) (lf 16308936883) (lf 16308936883)) (node (lf 16309182611) (lf 882790748511567884) (lf 16309182611) (lf 16309182611)) (node (lf 7315726417) (lf 882780298453483528) (lf 7315726417) (lf 7315726417))) (node (node (lf 1225023080049508360) (lf 10940022812) (lf 1153051260133146692) (lf 1225023080049508360)) (node (lf 136901614280873) (lf 15033761888) (lf 136901614280873) (lf 136901614280873)) (node (lf 104576584825608356753915930) (lf 137998776188950) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 140204444672231) (lf 1153035863212032012) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1237129) (lf 136351119769667) (lf 1237129) (lf 1237129)) (node (lf 117111747322053) (lf 16912859260) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101321425) (lf 936856485035114564) (lf 15101321425) (lf 15101321425)) (node (lf 141304224653501) (lf 828743701202665492) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1324087979878400006) (lf 954875276826345539) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 42336231399437) (lf 139653010145376) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577847527) (lf 1130533264412213352) (lf 16577847527) (lf 16577847527)) (node (lf 3359007) (lf 1153049058022850582) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335429) (lf 3359031) (lf 882795692824231972) (lf 1335429)) (node (lf 128105521160359) (lf 1144030862041055299) (lf 128105521160359) (lf 128105521160359)) (node (lf 130306960629957) (lf 9372062999808240975958) (lf 130306960629957) (lf 130306960629957)) (node (lf 1925227) (lf 5239505895649074839560) (lf 1925227) (lf 1925227))) (node (node (lf 5033287691) (lf 3309923) (lf 8560226100085774745656) (lf 5033287691)) (node (lf 6936804533563976614036) (lf 1134999475678314526) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 990909030104334484) (lf 747682759824424974) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 66528305913909) (lf 1153035862943596552) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10537312403) (lf 1116979577060089886) (lf 140753326932038) (lf 10537312403)) (node (lf 1400987) (lf 1135043456814514296) (lf 1400987) (lf 1400987)) (node (lf 6510321693) (lf 137999715860516) (lf 6510321693) (lf 6510321693)) (node (lf 66528440393833) (lf 7674584203072756809742) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14832345229) (lf 963877534855512118) (lf 14832345229) (lf 14832345229)) (node (lf 12027736550504384708614) (lf 9371846808334429126708) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1990887) (lf 138002668585030) (lf 1990887) (lf 1990887)) (node (lf 141304359002361) (lf 1098959680724205588) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1409392645) (lf 3211591) (lf 1044925280483475492) (lf 1409392645)) (node (lf 11745452171) (lf 1144052852273938499) (lf 11745452171) (lf 11745452171)) (node (lf 130856783577290) (lf 137997836664840) (lf 130856783577290) (lf 130856783577290)) (node (lf 139104127639725) (lf 639585918575034376) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 112711552835717) (lf 3211639) (lf 1153051259327840312) (lf 112711552835717)) (node (lf 135802505339063) (lf 9371909846634584522782) (lf 135802505339063) (lf 135802505339063)) (node (lf 103367511432038939215151126) (lf 738675560972320788) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104933028021) (lf 7674485122781442850828) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 47830836371475) (lf 116561320149076) (lf 9003074071839315427408) (lf 47830836371475)) (node (lf 4228309023) (lf 13423181896) (lf 4228309023) (lf 4228309023)) (node (lf 16980353181) (lf 91269867700262) (lf 16980353181) (lf 16980353181)) (node (lf 136905775554745) (lf 882783598196326414) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1843357) (lf 14228676692) (lf 1843357) (lf 1843357)) (node (lf 48933166948361) (lf 9371846809433940754486) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315693605) (lf 138002668650576) (lf 7315693605) (lf 7315693605)) (node (lf 3293443) (lf 8560036930209727168534) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7231862348606289805445) (lf 3391829) (lf 882796791127900198) (lf 7231862348606289805445)) (node (lf 131403384938639) (lf 1144008873822109724) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027432137) (lf 1130538755527983112) (lf 14027432137) (lf 14027432137)) (node (lf 140203773485231) (lf 738665111585325064) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 11745353871) (lf 3383707) (lf 9002947964452679057476) (lf 11745353871)) (node (lf 66524279136309) (lf 918833291304992820) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526426865737) (lf 1130534358286712852) (lf 66526426865737) (lf 66526426865737)) (node (lf 69827109511255) (lf 7674728317161321299980) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 14429642887) (lf 117659287601219) (lf 1108019656671527000) (lf 14429642887)) (node (lf 1663171) (lf 12081020980) (lf 1663171) (lf 1663171)) (node (lf 1826975) (lf 138001058037816) (lf 1826975) (lf 1826975)) (node (lf 2089211) (lf 675621313871790100) (lf 2089211) (lf 2089211))) (node (node (lf 99517413531813) (lf 17046683715) (lf 99517413531813) (lf 99517413531813)) (node (lf 1663051) (lf 139651667968076) (lf 1663051) (lf 1663051)) (node (lf 7986815079) (lf 129749620555803) (lf 7986815079) (lf 7986815079)) (node (lf 3162391) (lf 1044917583901933590) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11208351879) (lf 3391835) (lf 9003056034351061729318) (lf 11208351879)) (node (lf 8929043885775664726162) (lf 123155772080156) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327135158341) (lf 936833944040112140) (lf 64327135158341) (lf 64327135158341)) (node (lf 1657385143260479568) (lf 9002893888271801679880) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 10134659219) (lf 918841536836894748) (lf 114355115524166) (lf 10134659219)) (node (lf 516157) (lf 918844286421270600) (lf 516157) (lf 516157)) (node (lf 2056413) (lf 1130531059885998102) (lf 2056413) (lf 2056413)) (node (lf 136905775440055) (lf 1098955282677694476) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1515669) (lf 900818892459933748) (lf 1515669) (lf 1515669)) (node (lf 125907571875973) (lf 1144026467216113740) (lf 125907571875973) (lf 125907571875973)) (node (lf 17248821469) (lf 107760394633284) (lf 17248821469) (lf 17248821469)) (node (lf 9445872513900345000124) (lf 882786895523250196) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 100617059377319) (lf 1008918477656555596) (lf 100617059377319) (lf 100617059377319)) (node (lf 59928820162573) (lf 7896125307828606435400) (lf 59928820162573) (lf 59928820162573)) (node (lf 1908841) (lf 1130538761970434152) (lf 1908841) (lf 1908841)) (node (lf 3490079) (lf 1153055655092715542) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335431) (lf 3277113) (lf 1044925280483328036) (lf 1335431)) (node (lf 128104447385737) (lf 1117010363385823299) (lf 128104447385737) (lf 128104447385737)) (node (lf 8117504253868195217548) (lf 698139315229851656) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449960491) (lf 6789032397843495747592) (lf 7449960491) (lf 7449960491))) (node (node (lf 11476787339) (lf 3260777) (lf 1153035866164822072) (lf 11476787339)) (node (lf 9002857884217955877012) (lf 9150395795362336374814) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098999269653250196) (lf 882790748645785614) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 112434676557187077582389300) (lf 1098953083654438920) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10537312389) (lf 1144001175226966046) (lf 1044949469739286608) (lf 10537312389)) (node (lf 1548349) (lf 12081004596) (lf 1548349) (lf 1548349)) (node (lf 8389369933) (lf 1071946881670430756) (lf 8389369933) (lf 8389369933)) (node (lf 66528440295481) (lf 9002749776382260445198) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10551816850382935736334) (lf 1135014320695902262) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 57729259987013) (lf 8265105214304626065460) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925315) (lf 127553751547974) (lf 1925315) (lf 1925315)) (node (lf 1157564759124410592) (lf 1153055654958497812) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 4630683653) (lf 3408201) (lf 1107975676206186532) (lf 4630683653)) (node (lf 130303739125901) (lf 11275567132) (lf 130303739125901) (lf 130303739125901)) (node (lf 130856783577230) (lf 85221278679048) (lf 130856783577230) (lf 130856783577230)) (node (lf 130307497500845) (lf 1152999579059339272) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 918828891447050372) (lf 3342711) (lf 1153056756886061112) (lf 918828891447050372)) (node (lf 100617327796375) (lf 100067102228534) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108007568553951382) (lf 1130504671472320532) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139104664461525) (lf 1153003977374351372) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10256632915856606773254) (lf 138551552704636) (lf 1153055658985029712) (lf 10256632915856606773254)) (node (lf 12819292319) (lf 15033794656) (lf 12819292319) (lf 12819292319)) (node (lf 8523620447) (lf 1130533259983028262) (lf 8523620447) (lf 8523620447)) (node (lf 141303956283625) (lf 1044913185855422478) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 352291) (lf 14362894422) (lf 352291) (lf 352291)) (node (lf 57729796874249) (lf 112163608428616) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906709733) (lf 1130533262801600592) (lf 15906709733) (lf 15906709733)) (node (lf 3449251) (lf 7674674279463350894614) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2617319431) (lf 3359063) (lf 91265371258918) (lf 2617319431)) (node (lf 1071952929991475342) (lf 1116988375569465372) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 123159329734856) (lf 698139315498287116) (lf 123159329734856) (lf 123159329734856)) (node (lf 16040911023) (lf 7674593206973476683784) (lf 16040911023) (lf 16040911023))) (node (node (lf 5435940877) (lf 3539327) (lf 1062957271447437380) (lf 5435940877)) (node (lf 171531867463732) (lf 900819992307105846) (lf 171531867463732) (lf 171531867463732)) (node (lf 12691900403601495457864) (lf 1130493676490096662) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 69826975260727) (lf 936825693676290060) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 118209782145171) (lf 139649520484419) (lf 9076861061328427384936) (lf 118209782145171)) (node (lf 42336097181701) (lf 1116992774823936054) (lf 42336097181701) (lf 42336097181701)) (node (lf 53332555800657) (lf 1130534360702631992) (lf 53332555800657) (lf 53332555800657)) (node (lf 14020088513050675347548) (lf 7674584206371291693076) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 125906229469349) (lf 963880277192015907) (lf 125906229469349) (lf 125906229469349)) (node (lf 15772262603) (lf 138552693194836) (lf 15772262603) (lf 15772262603)) (node (lf 7449927751) (lf 138004682096728) (lf 7449927751) (lf 7449927751)) (node (lf 3293463) (lf 9076734915458884042774) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1188989884648439812) (lf 3539291) (lf 882806686732550200) (lf 1188989884648439812)) (node (lf 64325255864357) (lf 9371846795140289593372) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327403610133) (lf 1062934733606715404) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577896691) (lf 74772696842248) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161207443) (lf 1144021518205829148) (lf 1107999865461932102) (lf 14161207443)) (node (lf 1564861) (lf 1135017068535447624) (lf 1564861) (lf 1564861)) (node (lf 2056415) (lf 1107970730551590934) (lf 2056415) (lf 2056415)) (node (lf 135805995245751) (lf 1153051256375050252) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 237595) (lf 1008913530995081268) (lf 237595) (lf 237595)) (node (lf 125908377182341) (lf 8264961099116549947444) (lf 125908377182341) (lf 125908377182341)) (node (lf 942181) (lf 1062957274601717828) (lf 942181) (lf 942181)) (node (lf 14093884496544902529118) (lf 81369766608916) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 127005875314855) (lf 1117004870861127756) (lf 127005875314855) (lf 127005875314855)) (node (lf 100344827885064449117683724) (lf 9372062992111659581512) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 136904835915945) (lf 1130534364192292972) (lf 136904835915945) (lf 136904835915945)) (node (lf 3260709) (lf 747687704002871332) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 155655) (lf 3260711) (lf 7674674287159932289060) (lf 155655)) (node (lf 8486285992611741450374) (lf 963886881576763476) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 112713566560397) (lf 9372081008709192351820) (lf 112713566560397) (lf 112713566560397)) (node (lf 136904835670185) (lf 140754334613612) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 110512261111941) (lf 3473761) (lf 936849882932101176) (lf 110512261111941)) (node (lf 93091568025198314593337364) (lf 8265096193911231774748) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726246480931749908) (lf 140747891376140) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16309182643) (lf 1107960283043250184) (lf 16309182643) (lf 16309182643))) (node (node (lf 46731190509587) (lf 900827138461597726) (lf 134148203937862) (lf 46731190509587)) (node (lf 1564851) (lf 1135019267558703180) (lf 1564851) (lf 1564851)) (node (lf 2056395) (lf 882795697320525860) (lf 2056395) (lf 2056395)) (node (lf 9372063017957968363734) (lf 7674512145478718750734) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1269899) (lf 12215148598) (lf 1269899) (lf 1269899)) (node (lf 8412670172895966150788) (lf 123157382692916) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 106994141370981130044981282) (lf 1130538759554515012) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304358953199) (lf 8560226080294565445652) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1597587) (lf 3547567) (lf 936838888352776228) (lf 1597587)) (node (lf 8560118005452542083208) (lf 1117015865977405536) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 16040730827) (lf 747682759421771784) (lf 16040730827) (lf 16040730827)) (node (lf 9224444023324234301610) (lf 9002641686692668473352) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5167620109) (lf 3408241) (lf 1107986671322464312) (lf 5167620109)) (node (lf 65424767508519) (lf 117658348077086) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106488855) (lf 1044920335231418382) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905641320661) (lf 1153051256106614792) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14295670933) (lf 1376419) (lf 140751447720016) (lf 14295670933)) (node (lf 12685058205) (lf 1116991675178090548) (lf 12685058205) (lf 12685058205)) (node (lf 16980386013) (lf 1130504672680280102) (lf 16980386013) (lf 16980386013)) (node (lf 66527500640313) (lf 7231952417295469838350) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10671546511) (lf 13422362691) (lf 10671546511) (lf 10671546511)) (node (lf 57730333745223) (lf 117659958689846) (lf 57730333745223) (lf 57730333745223)) (node (lf 1876069) (lf 138004682096710) (lf 1876069) (lf 1876069)) (node (lf 141304157634784) (lf 738672808166719510) (lf 141304157634784) (lf 141304157634784)))) (node (node (node (lf 13221568645) (lf 3293515) (lf 1153052357497307172) (lf 13221568645)) (node (lf 1062952877763674276) (lf 810742501396086812) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 6510223437) (lf 1062934733338279944) (lf 6510223437) (lf 6510223437)) (node (lf 1135037413930401964) (lf 6124994647185017716744) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 2080497671) (lf 3375485) (lf 1098986069003124804) (lf 2080497671)) (node (lf 7010591510958326464662) (lf 117659288272982) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106603593) (lf 1130517865612050452) (lf 48934106603593) (lf 48934106603593)) (node (lf 9298276040563618513076) (lf 1153012773467504652) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10671546515) (lf 1597612) (lf 1108013059601662040) (lf 10671546515)) (node (lf 1144019320927797406) (lf 954875282731991116) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15101321431) (lf 140754334040102) (lf 15101321431) (lf 15101321431)) (node (lf 1121531563521933496) (lf 1044913185855569934) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1466531) (lf 16643981379) (lf 1466531) (lf 1466531)) (node (lf 128106595131529) (lf 138551887888456) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906676933) (lf 1107999865461932059) (lf 15906676933) (lf 15906676933)) (node (lf 3211529) (lf 1153022669743390742) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617434119) (lf 3539287) (lf 1153035864956862502) (lf 2617434119)) (node (lf 3691421747) (lf 9371756723147742019612) (lf 3691421747) (lf 3691421747)) (node (lf 14295916691) (lf 1130494775330652172) (lf 14295916691) (lf 14295916691)) (node (lf 909421) (lf 7674674271766769500168) (lf 909421) (lf 909421))) (node (node (lf 5435924489) (lf 94568940011548) (lf 8707908145663846449220) (lf 5435924489)) (node (lf 136901614297257) (lf 13691584588) (lf 136901614297257) (lf 136901614297257)) (node (lf 761931) (lf 882790749182656534) (lf 761931) (lf 761931)) (node (lf 140204444672243) (lf 8707800028486463782924) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1237141) (lf 109964250431560) (lf 9076897092324469669996) (lf 1237141)) (node (lf 97926681079912863791333380) (lf 14362722390) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457315920) (lf 107756837699611) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 141304224719069) (lf 8560036929110215540756) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8412526037914533249156) (lf 1135017070347386952) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1679437) (lf 139652339056726) (lf 1679437) (lf 1679437)) (node (lf 16040927463) (lf 17180876888) (lf 16040927463) (lf 16040927463)) (node (lf 3473693) (lf 1098960780235833366) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1106053) (lf 3309867) (lf 1153022670682914852) (lf 1106053)) (node (lf 92919941079177) (lf 1117009268907638868) (lf 92919941079177) (lf 92919941079177)) (node (lf 130306960662733) (lf 9298276022413756923988) (lf 130306960662733) (lf 130306960662733)) (node (lf 9150634525732254580904) (lf 1130538762775740532) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1006739467) (lf 3162467) (lf 1098979471933358136) (lf 1006739467)) (node (lf 134702591025317) (lf 9372080982320913285148) (lf 134702591025317) (lf 134702591025317)) (node (lf 121510330671253) (lf 738668406630473742) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727329415221) (lf 8707800026287440527368) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 46732801122309) (lf 954870333990141982) (lf 1099005860212703302) (lf 46732801122309)) (node (lf 1466539) (lf 1135023665605214292) (lf 1466539) (lf 1466539)) (node (lf 6510321749) (lf 936838892849070116) (lf 6510321749) (lf 6510321749)) (node (lf 9372063017957162926262) (lf 6789140487533087719438) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 10478164998020038606860) (lf 900827140072210486) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12027664485213765386246) (lf 7896107282434980642868) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1876163) (lf 140754334285892) (lf 1876163) (lf 1876163)) (node (lf 9445881521099733975230) (lf 1044916484390453268) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1409359877) (lf 3293509) (lf 9002947946860493013028) (lf 1409359877)) (node (lf 11745468587) (lf 1135043453861691459) (lf 11745468587) (lf 11745468587)) (node (lf 16040730767) (lf 882790748243132424) (lf 16040730767) (lf 16040730767)) (node (lf 8389501029) (lf 6124958618387998687240) (lf 8389501029) (lf 8389501029))) (node (node (lf 112711552835723) (lf 3178869) (lf 1153049060304551992) (lf 112711552835723)) (node (lf 93696104730989123407855638) (lf 139648580960286) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426780905495) (lf 140754333843470) (lf 65426780905495) (lf 65426780905495)) (node (lf 134706483601589) (lf 6051171644292049518604) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 117110136283269) (lf 112161460944931) (lf 9076843033735778336848) (lf 117110136283269)) (node (lf 16980091037) (lf 954863188104085558) (lf 16980091037) (lf 16980091037)) (node (lf 14832803997) (lf 137999849930790) (lf 14832803997) (lf 14832803997)) (node (lf 13872496543862660726840) (lf 1153022669206519822) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 8191210140077751713934) (lf 13690830915) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 57729796874309) (lf 139650191573046) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258149) (lf 17181139014) (lf 7047258149) (lf 7047258149)) (node (lf 3219847) (lf 1153011674626949142) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074183301) (lf 3457357) (lf 8560118003799113007142) (lf 11074183301)) (node (lf 1062952877763625100) (lf 918828892453175324) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6510223433) (lf 1098963530357309448) (lf 6510223433) (lf 6510223433)) (node (lf 8523735143) (lf 1153003977105915912) (lf 8523735143) (lf 8523735143))) (node (node (lf 96217938911367) (lf 3506557) (lf 8560226106682844512324) (lf 96217938911367)) (node (lf 9076653869361651826838) (lf 109962841096264) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426882121) (lf 1130531059751780372) (lf 66526426882121) (lf 66526426882121)) (node (lf 9298276040562678857908) (lf 8707691942095406694412) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 12282224791) (lf 112163273670732) (lf 1108015258624950360) (lf 12282224791)) (node (lf 614467) (lf 963886880033259604) (lf 614467) (lf 614467)) (node (lf 17114587351) (lf 138001057890360) (lf 17114587351) (lf 17114587351)) (node (lf 1040507) (lf 1153056754067488782) (lf 1040507) (lf 1040507))) (node (node (lf 1315106069256880132) (lf 16912449603) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 127556839309448) (lf 123158993305676) (lf 127556839309448) (lf 127556839309448)) (node (lf 15369543845) (lf 140754334384208) (lf 15369543845) (lf 15369543845)) (node (lf 3457297) (lf 1153029266813255702) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10134560903) (lf 3293529) (lf 1107976775717814310) (lf 10134560903)) (node (lf 12282388627) (lf 112160655638556) (lf 12282388627) (lf 12282388627)) (node (lf 8929188018558074372242) (lf 1130511268005314572) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 893033) (lf 7674728314962298044424) (lf 893033) (lf 893033))) (node (node (lf 1204243) (lf 10469531676) (lf 1153052359644790852) (lf 1204243)) (node (lf 16711622837) (lf 16644374648) (lf 16711622837) (lf 16711622837)) (node (lf 1827037) (lf 936833944711200790) (lf 1827037) (lf 1827037)) (node (lf 140204444672215) (lf 1044912086343942156) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1515671) (lf 138550143057987) (lf 1515671) (lf 1515671)) (node (lf 125907840344261) (lf 17047076990) (lf 125907840344261) (lf 125907840344261)) (node (lf 17248821471) (lf 1130517868833275972) (lf 17248821471) (lf 17248821471)) (node (lf 139104664527069) (lf 8560117993903508357140) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1324114369164140578) (lf 954875284275494988) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 59928551710733) (lf 138555109113976) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040911015) (lf 1071984265065775208) (lf 16040911015) (lf 16040911015)) (node (lf 3408159) (lf 9076861016248450646038) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1597573) (lf 3424567) (lf 1153029267752779812) (lf 1597573)) (node (lf 128104447402121) (lf 1144030866671910996) (lf 128104447402121) (lf 128104447402121)) (node (lf 121509793800333) (lf 698134917183275016) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449976939) (lf 5460866824533992112136) (lf 7449976939) (lf 7449976939))) (node (node (lf 9597722763) (lf 3342691) (lf 8707800052675719594040) (lf 9597722763)) (node (lf 9002857885867424759972) (lf 11544018974) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098999269653364884) (lf 1130494775464869902) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 68727329300533) (lf 1044909887320686600) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 12147925139) (lf 1116999920575774750) (lf 140753461166150) (lf 12147925139)) (node (lf 2056363) (lf 1144050656069271672) (lf 2056363) (lf 2056363)) (node (lf 6241820749) (lf 1044925283906158628) (lf 6241820749) (lf 6241820749)) (node (lf 66528440393817) (lf 738668410120208398) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 121506572181645) (lf 1116992771199623222) (lf 121506572181645) (lf 121506572181645)) (node (lf 1646665) (lf 8265060178308352278580) (lf 1646665) (lf 1646665)) (node (lf 1892547) (lf 10402594886) (lf 1892547) (lf 1892547)) (node (lf 141304359002337) (lf 140747421188116) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 2483134469) (lf 3260743) (lf 1062939679261392932) (lf 2483134469)) (node (lf 15772016811) (lf 1144052856904466556) (lf 15772016811) (lf 15772016811)) (node (lf 122059750981774) (lf 936833943771676680) (lf 122059750981774) (lf 122059750981774)) (node (lf 130307900154029) (lf 7674485120582419595272) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 112711552966797) (lf 3252619) (lf 1153052358839484472) (lf 112711552966797)) (node (lf 101717107859607) (lf 9372062969021915398174) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116164759) (lf 1130493676355878932) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905641205973) (lf 639588118806249484) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 30238650327047) (lf 117660831776854) (lf 9076861048134287851600) (lf 30238650327047)) (node (lf 8523341879) (lf 13691617356) (lf 8523341879) (lf 8523341879)) (node (lf 9298167940976408625308) (lf 137999850078246) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 141303956300009) (lf 1153029266276384782) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 15033680028) (lf 14362001443) (lf 15033680028) (lf 15033680028)) (node (lf 57729259970569) (lf 7896125297933001785398) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564549) (lf 1044949473161969744) (lf 7852564549) (lf 7852564549)) (node (lf 3326211) (lf 8707610882799672016918) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1105927) (lf 3424597) (lf 7674728331454972461094) (lf 1105927)) (node (lf 131404458745999) (lf 11678220316) (lf 131404458745999) (lf 131404458745999)) (node (lf 15101206733) (lf 140747891343368) (lf 15101206733) (lf 15101206733)) (node (lf 16040943791) (lf 8707601867903835865096) (lf 16040943791) (lf 16040943791))) (node (node (lf 783713206178758790) (lf 3408255) (lf 9076734940747651481668) (lf 783713206178758790)) (node (lf 171527639580724) (lf 954862088324022324) (lf 171527639580724) (lf 171527639580724)) (node (lf 66526963769417) (lf 1130537656821645332) (lf 66526963769417) (lf 66526963769417)) (node (lf 69827109511223) (lf 882782498684698636) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 14429905047) (lf 136350985551939) (lf 140753863868504) (lf 14429905047)) (node (lf 1728707) (lf 954862088726675508) (lf 1728707) (lf 1728707)) (node (lf 17114587295) (lf 1130531062167699512) (lf 17114587295) (lf 17114587295)) (node (lf 2056435) (lf 9002686729286012026900) (lf 2056435) (lf 2056435))) (node (node (lf 95119098552453) (lf 17047249022) (lf 95119098552453) (lf 95119098552453)) (node (lf 7181279307) (lf 117661971955796) (lf 7181279307) (lf 7181279307)) (node (lf 7047274567) (lf 129752774836312) (lf 7047274567) (lf 7047274567)) (node (lf 3211543) (lf 1062931982679851030) (lf 3211543) (lf 3211543)))) (node (node (node (lf 11208417415) (lf 3440987) (lf 9076861025044543668262) (lf 11208417415)) (node (lf 1482805) (lf 136349911810076) (lf 1482805) (lf 1482805)) (node (lf 64327135158293) (lf 85221547114508) (lf 64327135158293) (lf 64327135158293)) (node (lf 1990771) (lf 9076680864566774104072) (lf 1990771) (lf 1990771))) (node (node (lf 12013707411) (lf 963877533110681628) (lf 1044949469739221062) (lf 12013707411)) (node (lf 1007677) (lf 954873083440300104) (lf 1007677) (lf 1007677)) (node (lf 1810587) (lf 1062934734277804054) (lf 1810587) (lf 1810587)) (node (lf 136905775308983) (lf 140746884317196) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 12416360585) (lf 900827139937992756) (lf 12416360585) (lf 12416360585)) (node (lf 125908377247941) (lf 100067638165556) (lf 125908377247941) (lf 125908377247941)) (node (lf 17248821457) (lf 138001863344196) (lf 17248821457) (lf 17248821457)) (node (lf 9445872513899808129212) (lf 7674728321559367811092) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 96218610196615) (lf 1008918473160097859) (lf 96218610196615) (lf 96218610196615)) (node (lf 59928551661581) (lf 7896161336625625464904) (lf 59928551661581) (lf 59928551661581)) (node (lf 8121032777) (lf 140753058881640) (lf 8121032777) (lf 8121032777)) (node (lf 3522847) (lf 6789149506826970382372) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1597575) (lf 3359035) (lf 1062939679261245476) (lf 1597575)) (node (lf 128105521160329) (lf 1117010368419266646) (lf 128105521160329) (lf 128105521160329)) (node (lf 8707800064226900869260) (lf 1130484879457419272) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040960235) (lf 7231754255613330292744) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624270987) (lf 3309929) (lf 1044936275599753272) (lf 13624270987)) (node (lf 9002857885867424645268) (lf 100066161770526) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1761367) (lf 85221681184782) (lf 1761367) (lf 1761367)) (node (lf 112434676557187077582258228) (lf 1107960283043397640) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 12147990677) (lf 1144021518340046878) (lf 1062963868517204048) (lf 12147990677)) (node (lf 4094074909) (lf 900818893063913524) (lf 4094074909) (lf 4094074909)) (node (lf 6241755165) (lf 1130537657895387172) (lf 6241755165) (lf 6241755165)) (node (lf 66528440164409) (lf 9076536752677232869390) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 10551960965571011592206) (lf 1144014369366499382) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 40136939708425) (lf 9372062981116543303732) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925283) (lf 138004279394374) (lf 1925283) (lf 1925283)) (node (lf 141304291885304) (lf 6125057705276382412822) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 4630814725) (lf 3424585) (lf 140748494929956) (lf 4630814725)) (node (lf 103915460010125) (lf 918826693429919772) (lf 103915460010125) (lf 103915460010125)) (node (lf 130856783528078) (lf 74775045799944) (lf 130856783528078) (lf 130856783528078)) (node (lf 139104127393965) (lf 666607516339306504) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 918828892453707914) (lf 3424633) (lf 936856480001867844) (lf 918828892453707914)) (node (lf 135801968418983) (lf 1409192) (lf 135801968418983) (lf 135801968418983)) (node (lf 135254360342678) (lf 882790749048438804) (lf 135254360342678) (lf 135254360342678)) (node (lf 139104664461493) (lf 7674584201973245181964) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10256777031044682629126) (lf 11678351523) (lf 1153056758496673872) (lf 10256777031044682629126)) (node (lf 17114325175) (lf 16644407416) (lf 17114325175) (lf 17114325175)) (node (lf 6510338079) (lf 1130534359494672422) (lf 6510338079) (lf 6510338079)) (node (lf 141303956283577) (lf 140747018387470) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 417827) (lf 15033720928) (lf 417827) (lf 417827)) (node (lf 57730333745161) (lf 116561655005256) (lf 57730333745161) (lf 57730333745161)) (node (lf 16443580645) (lf 1071971070926241872) (lf 16443580645) (lf 16443580645)) (node (lf 3482023) (lf 828744800714293270) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4764803079) (lf 3408215) (lf 1044926379994955814) (lf 4764803079)) (node (lf 1071961176664260750) (lf 1135002774078980124) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1728595) (lf 1130484879725854732) (lf 1728595) (lf 1728595)) (node (lf 17114718383) (lf 747672310840082440) (lf 17114718383) (lf 17114718383))) (node (node (lf 122889) (lf 112163272884259) (lf 1071964470836396100) (lf 122889)) (node (lf 101717107974313) (lf 918834390816620598) (lf 101717107974313) (lf 101717107974313)) (node (lf 12691900407449987498056) (lf 747682760361295894) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 69826975162455) (lf 76971720097804) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 100615985488007) (lf 107214464729140) (lf 9076897090125446414440) (lf 100615985488007)) (node (lf 55531042086981) (lf 1144014372588208182) (lf 55531042086981) (lf 55531042086981)) (node (lf 12986944728738600517712) (lf 1130537659237564472) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14020088513050675216444) (lf 738671708655091732) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 99517413499013) (lf 963880282359513160) (lf 99517413499013) (lf 99517413499013)) (node (lf 13758980235) (lf 139652204838996) (lf 13758980235) (lf 13758980235)) (node (lf 7449927719) (lf 138005084799064) (lf 7449927719) (lf 7449927719)) (node (lf 3326231) (lf 1153035863883120662) (lf 3326231) (lf 3326231)))) (node (node (node (lf 11342520455) (lf 3318163) (lf 7674728341350577111096) (lf 11342520455)) (node (lf 64325255864341) (lf 7822338307344378200092) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327135043605) (lf 1071941932861472780) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662547) (lf 1044909887320539144) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161436819) (lf 10940039198) (lf 140751447654470) (lf 14161436819)) (node (lf 1548467) (lf 1144024267790205000) (lf 1548467) (lf 1548467)) (node (lf 1826971) (lf 1130538756467507222) (lf 1826971) (lf 1826971)) (node (lf 140204310323415) (lf 1153052355886694412) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 253979) (lf 1116991671687995444) (lf 253979) (lf 253979)) (node (lf 8412670172896167502018) (lf 109963242962996) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 827427) (lf 1130533261996294212) (lf 827427) (lf 827427)) (node (lf 14093884496544902529086) (lf 1044916484390305812) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 100617059360903) (lf 1135019264605519939) (lf 100617059360903) (lf 100617059360903)) (node (lf 100344827939109294114947084) (lf 9372081006510169096264) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 128108608430249) (lf 1099008061853302892) (lf 128108608430249) (lf 128108608430249)) (node (lf 3309861) (lf 8560036937906308562980) (lf 3309861) (lf 3309861)))))))
set_option maxRecDepth 524288 in
private def p38794 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c54968819b034e4aec7d252dfa032017c2538fa525be01f4015802f257a037c7ae81931e2a069c96852df8bba017c96ec7cd25b7209441d90b8a5b3394c12a92d781be3c5296ac34d071d4b4e38486550b494b4606f8f1524d6095420384350a9206da260c34d106e0e3a25fc4bf09f21302967c46309794b3633e85cb0b494b2e0b98f5ca59311ec1b452c7a56e4b1695c8142a2f70d4c8bd52c3806601f2960c049257f064c93552bd806200b475f52bb869a0e4c09f92b9a54620da95bc5e1095e0e4a95ad29700be227c3e5c07d059f21fc3e542cd859a0c1c16752b38b7e1d043075237837248da958c6c504da1922957c1bb255b176403381f2a55719f439a870ca55306ec07882a503e64a9e0a192a5900e4a8e45287da853f076c097829b853e0bfc14d52a182fe1d3c29e83390f0245bc0d0529f8a9a12e294ec1510aa212f294dc1210a5e125a8e7c343239d48261e185c10c111b3e37892088d930f6c21b46498d9e163436446478c92162c32352998d261a545ee409f887a10d404f80d6a52f175c2fc52958916142a949c09701710ad633e86c685670ad4159831aa51f09f4919528b86760b1a2d1c5a300514a0e941928f25164472948c5890b161982947d28321294a362e384190c914a2e392912ca513448488e8663223d4a1e2e391aaa50b230c41990b8839f06e401b81cea5074a0c891872321254a0e393872121314a0633e9270a4ff04b414c527d812e035a93dc097017949e63aa87530f411c3e33e86ca8e171c2c2ca870ea4ef070c93ac5f10415208e17d8827104549ce46c88179182205a938c5ed0f0e1c22937c247049e08c405d526d8e121c1c16284baa4d7025c05d5269830e060405d526788ca1a22932c835116323144585263838a08c401452618f0e198292fc2a703e5497600e85a4a2ab179485cc34d0721429e85c87230e42429a85cd0b90e4e455292dc34d00d60e4a92cc7fd11672294459525784d20c6a92ac7190e2e427a929c1c30bde1692928c549086d1fee3fd924f918a1f1a926c88f1131492e41988c30f89234e46988d510a549266af827b19ad491e24088cd10af230442b48c98cbe035c21b48bf8bce182a0e9c1b92376074a3ddc8c90f76220c2b147bd8f7a22fa922c5130eb90d9e1a58366a4870d341c65241918620ca91fc4f70a12107291ec2a715b948ee0dc81ce8ebb1d343ae52398eae19fc285523784f616bc01d81d0a46b16b41d985f8a46706ec03382a503e248c616c88039006230c40c522f845e027406b522d8d821dd2915c1510aa206ba060c557068a1e4205fc0bf00220302914c52b06da10723bec7550a9e1c0c3c744e78d7a1aac2d244018e9e1b543be43fd87fa139c20052278a1e13442af52258ea614b43598778a44712d4910d1bd0fe1487e0be856308fa06323bbc5310eed48761f087590aa6194c3c883090c4d486e3a987750eee19f42e285a4a433070402285cd051e08640f347af80a20e023d6c00d0f5e1eb290bc5650f0648565a48880a4270d0c3c952118b820dfa907c5c304221832906c1c3056e0854104520b8b5e073a904c33f0f19481e38187a4891b1224246850aa40b15640db51f38bd60822004c009000247ca901c2710635480613482c8a137480484990950e36426a900d201223a1c7c89752018e4e1c74892486d9002206a3d9c7b310da13728dfc181237d15a62b48a528f271d543c9481d914a20728fec35323f947fe1a981c100a600a28fec38708aa0e128fdc52b0a1546d6003800123691f4646287d09143230c45051f99002226a8fbc5cf00a60e0a417c87f105d46d608991b509b947d64358801918a1fea3dcc7b9100102860c380a0a3e716b42fc91af06d147c644e91ef914a21b28f6c27f173546fe285830503311fb68df87eca3d714941ed8457083947a614485cd0d021b328f3c1d70051476e8ed87eca3cb192c12f47c38fda1f0c4408564a3c71d5410585ef0be21e4a8f0c5f10411477e0e1820aa3bb06cc0da8a38a3b7235444051d98232049401451d781aa4756117825ea3a714ac24a51d1a38215928e7c7550aa6197c3c847d3914a1f4a8e6c67d0d89472e292841ca36b46d43e851c98ea61dda8e3c8c510554716440885d91aa21728e1c7e3110547068b98882a37f23544634865911621928dec7bd10c146ee417887f0ffd46e62988422a36f137441591b5918a21aa8d9c81311821f923c6c7550f1946c600480010b5a0d9c2fc91af9056231444d51ad8d260c843af51ab8c3e190a8d4c22f04b5469e2f48608a34b08bc31e81d9048d184e2c487088c2318442c48612a3471f0446751a1814618a48cb48a98bda1c223dfc7bf1151467e5a488c6a3230c7c8c8519d85a2466e1878262a33307140e3831aa32f08bc125519587be142a8c9c753065a18fc3bc517d8e9a45f28c8c74d0a421a4c3af47e391961f8a8c7c1d5064a09128c6c35506ae142a8c5c4c908c212128c4c4610969461e05a81df04994616081868b092d460e1349181845e0c9418d517f82fa14840c6517d8a421d7a8bdc5cb070945e63fc888f9186200a3d5c7ab111e161a07ac0f5005145de2318496a2eb076c1135173919623228b8c8d50fd945be46d87f591161fd25a4c8d511a51fa619282468f831f043f44569814e2d222b3c56909c6159a8b6c3e10869) (ReplayFast.packedGroup 6 0xca418d53558f0e1c1a93ac07703860b1493a53538bae42e29a8c5ab0e424a5a9a7c0cd00514d16253839290c312c42768861118221da98ac5d903e14c16241930510a90e461c89018a057175c9724e538be24c521c8ce5300be04f41d585d7069a40ac1c8532f8c42142a97ec65f242540ae09e83ab1066230c3e2807d265e19bc81552d7843e184244bc80b0b0e209444b52cb80ce4aa290bc52b092d22ee02e85e30e3222ea819c53d242d40a613f871925c104f680c813d2052409c1d49344a0534b5c80c9029027a409c1d48e53200e40cc2f592cb1ff540ce09e90270736404c81483970752394c803871325de3fec03585e525fa40c425282a7035a202c41288bd0dca19e481952fda5fa40a2988c3db0a154bbe2e0843d842e183221cc43909f610f2970c2a7246206b296bd019069a04f481492ef204e0ea41cd92d71ca6404c7fd821f25c201ac2f285e902e205dc8188fa51eba129407882ab02861f6c45288370729228e45b88a2a54f0aac25792a7260d4bbe80c813d204e401c9778ffb0752394c965d3110bca01ac25392a925954d362a9918ca5df409c96bc13d20520ea41cd8e5325de404a40fc8d5103e0bea3e4c7db114a1f22688c6030b4904f609e8d1102f24b5a9a5c0f108f600f4089534988fa137296bd2d7027907c60dd81f0a68315242bc53338cfa1c1a96bcd1102de4b5c7fd8d1100ae3e9472990190bca0d3481384a7072620cc46187c526654c7e017807c9a23406498f807100de015c7fd85e5200e3e941a68d10a61f129c987533f84fe11fc089531f9ca6406402b931f00ee3fec0b38f5d005e4bc298fd0072032015c7d29027094e4c3c96b8ffaa61f0d3498752d7a5ae394a963c4af05524b1a987c5e5268247ca96bc07525ad47ce152930690570d2c415449d80ce178c954413d827a394c814817902da40648f983c72026409c04490071f4a01a4253849d261e1c4c9a6530fa00e40648f980891f4a127481384a700d20f1c809834d261e4b2a24ec2a1054a1272987d34b0faa169c99f51f3a622401c03491f301160054023804320263d7498787132692409c7fd84a70bd60824150934aa61f47cc04580431eba011c809801500d20d3481384a7261e3fec2f292a8a61f17ac104860f0542169c3ea51f380d24c3a45dc1ad0cf21b9498f880a90df1bdc166449d9ff6070c8f94499893213c424e482b88f600f426e886b10de231443f882b11760da42be86e49e2b01ac78a534da5964d2e078847b028613743efc7df104a21c29a4d007054a1794034834d204e129c1c98837114a1f6c0a180f125954d1e37b84bea68b05e4729534386a60e129a0cd0f07254cfe38f9031266f17a4305531b8a0213ec25c4d11854a409c2538d1107254c3e1a682171ff606ec2f282a5261e07ca98cc82b118a01ac98c531182da3e92987c80b104a20ec1c984a7204d4bbe2f5821725c30f1c98d47d5807a11ec0788369028620a446187d4827b04f4814457f8afe15ec968c2a503e54ade28084b8a4bf0d4c02693369e2b4bfc68781ad8376497a09ec13d261e06b480c44e1905611ec462886b09c106b609e92fd2062401c02f81ad26763fec98888389d7f127c385441781e2050a09ec13d20310e3e2cb8599005104f602f813d20620e3c7fd8ebf1f4a4b8420b4ebf869a0aac95b8d11a60e343e9778838882f04f4818805f257e4cea1c7c13d206206b60e1805f1a22343c06f80e51e2a3afc04b933b1066230c3e2933d005600cc01790131eba0d4c1c781930052105c20380f90a1606b4968927ca67b017c03e533b8bc242e299cc05d00f94cde20c8382a66b016c03e532f81ca3afc019802f20263d7420c838ea603105c203850a827b406409e8ffb00ba409c980805d265e401c999c17500fa00bc7ae532f80ba4cba998c54d0a154cbe03e8003265e4b847d2532f80ba0a94253814309831f6c45284c0a5ef0174978d155257f4bdc419413d827a4062816c5dd21710e3e02480df257e3c5209ec0df01ca3c5409e8ebe8417064c02480ba827b409c02f85e900f604f480983cd0066182403e85bf0f8e40bc462882b257504f68138097069a070c2f483530b8201343048029205a03bc105927d05420b140cd8fa5027a129c3ef92f1071d4b6e96d880aa65b17ac305532b80be42e2994c6e70b494c9e02f92fea64b1a0418d53238eca1e7a990c2bf05860c6a98fc8251179224646288910b0d4c760e18208a63717043075319906a4552819d02f0e7a40ca98bc1bb00ba497e2f1925ea62b0ae41045313869600cc1b45311854e21fc4049306a5bf4b7c3b2822f231e192295ed2bd0c814c3e3a19032a61b1f8c3f7530b846e0c6a927d24f10554c2601992baa60f06ec2f281f2a41b17ac90653059196220c2b053038542127c38653018f9a209441d9154a5ff0d342f084a507254bf639b9032a5f719e437252af854a1c8c13f9231255d4be62ec82a50e4e4abc92692eaa5bb4b7403e52f791864bd63e2807ca5e7471c41a52f1904a20ea977c87f10114bb62cd8660a5d716a42fc52e9a5c617e2973c5f925cb42e4971d24111314b8601781671eb94b7e3b292d98c864af62cd86c4a5770d2c2db847906d140b61e68e53072e409c96c902d2032177402f834d25be0e4c41988c30f8a01f40158003005e4af406f8f5d0326)) (q (ReplayFast.packedGroup 6 0x4bac7d54eaf854a4d6a647c09b017510f609e922d0546010409e817302f247cc2e09343087a0e0a5fac217254912762f48733266510f6295813d23e64db40b6936b08724b342f3849725de4dd45fa83a1087a3d6c7fc849d20452fd67af903d26e6406a151c2a302da04f491693831d5e3c447848f1707e63c4c2538bf502e63c0c23d8c8f17ed324e9798392991f14ac4eec4950a0210722adc3db083910f625384a920450a8e0b693831d5e3b040238353027a3c5c1518f190b824d0c21e838288e7179496542a39e12323c64980471e260d3403484a70bae27741c98835106e4a8c8f792c70ab615740b981791e063c3c0788035082e1c9c09f87ad0546137404881a308e61fdc27652c789be13643908471258d4dbe17482cc887b05cc21c85e7087a4dba9c2c3830702172c24b538381c604f292fc2a5094e497a9c0c08f0f594dfe2e38f5ca6fb12448bd537b8bce18329bcc173092d3b0676093790bd64bba9bccec1008e17041c1934306a605cc9b753778aae06ba9bac5e70b821ccc30453739ffa4dc607888b8a6df14ac21c92cd07b61b242f384970842154c30f86090cc21a9c35985a50c86071412282fd04b14db680283a120114dae7d383a11f450f7e1ef80a09a1b342c686850aa33b0cec8ce4ec1827a3b040748eae9d830374760501f8b7a1832761d027203d3b0676183b91d814da60319314a6b745549a8cd0f260d4c3e3a5867d0e914b7e9369154a5a7171c1c152cd89f2140421b52c7a686172c78e52b585421c428f9d1f320360e8c81a52a789f2125a032c065252b45542f2926d9076202c0f852558bde081a916d22d20360e6480a522d875a0e8480851ad89de46b290fc5490d91482e3e9800ca3e70ee41d0901ca3c71c9c80c51ad89e610da818c5c525bd40a628a921e91ab46349ad48cb8bda4b4a462c5f124d9230e1d592b4918317b494a48bb80ba4b8245cc06b254d22de035930e915b070c8f148ab86a64b1a452c3a726a1225615388ba91270174814457f80ce15fa445c3532599222603591f290ff1c5492a487d8372482a43dc753245910062a08400831b05f40c6419d82fe06720d1c17f03451d8e3a68762839b06e40e641cb8372072a0e8c1b903a1063e0be818e832305f40c8418b82fa062a1b1c34b06c50d961a5836486d70d2c1b541a582fe06920d0c17f0341067e0bf819e83db06ec0f64393869a0e4a0f7c1bb03dd1dfe3a7877e8f0b1d3c3c247818e9e1e0243cc74d23591d7e3a6875e872b0d341ca47618e9a1d823c1c74f0f05209e1d990308fef209c3fb47eb904e1faa422c88b108921464458888904b222c42847b1904a1ec23dbc8250f6d1f3641287cc901f21fc40747b590fe1ed241cc87f10711f7643f87dc909f22ac4274841915621023e7c8ab0f9d20fe460883e9027230440948439196210a17dc8cb05f52136465884c8cf7235433d484791aa211a40ac8d5102921de45288b8904322dc410480d916e2032408c8c510211ea646187a88cf722b433d4587912a161a43ac8930b0d13b643e84ec90e721dc276484990f213b2423c87309d9211643d84ec908721d427643d990920f62410c84507b1204642183d8901f211c1ec42fb90420bea116c80f04592036406822c8f632044116400d8f6200323d4c7a900191ed63da800c8f6f1edc00652d98eca171496c53558b36190a816c06520594c1e0359306a64f0ea499352678eae499a97ec5b5039d45560359154a457060c91547778ea61dda3d7c3530f5d48461a99210a41f17ac9074101830a0402344c7570d111e2e3aa878a8f1f1d543c747918eaa1e42103c1c3040d08160e18204833306040cc41e9838207a20f3c1c103cd078e0e081e283cb07040f242038386080a1c0c35307010e1e1a983868c4f1d6431347758ea61dd23b9c7530ee51dc63a9877084eb071c13a446f86ae11ba0d7c183035d1de63a98778a2fb0c8c8be438386a60e0a1bfc35306fd478603b91e0a5d3154c97e520d80ee48323bec33f0ef903063aa80c0a3ef0d4c8fb51938a62464a96dcff92022176480c52c980ca01ac78652c7881a0e0a956c30f06120b221c6c5d7069a4ba41c652a988c612e28d7c147005140661d991ae9f4b1e9435987a2827b0e440b6813c83e717640dd936903e504f67d2813d00d24062127c3e30a1509261248301049d4a96038808aa4bf019c0dd8417254a4ab28c1c3b3259140c601e92c8a05f187c32050278b8e497a809c33b2305202e412880aa00f1e1c385413d872205cc09e4ffb87be10827aec3db084120ce2f693548fb7187c8b643858bae4b6a09ec13d02f20e42104c54f242504f67ae813d2032175c803902704123fec9b592a88413406409e9007204e1c9c1d38f5d0bae0d341c881c300e24dac7d280f1094e4b1c1c99031106620dc2f888c3114a21a43ed84dd082e11c423e847b054240bc80982090b960d4c023808907094dae0b68390a5533e9425392a8a35f00f491a91af25914da692685f8a3c3070c16291e0a58f0d3496353678a02130a3efc7df02854d961ed84349ca7070c729536389024d86441885591962152964c34b0b5a4b229a2c34d26894d7e2f882b925554d761f08640a6b748e428580fd08dd4bb607c850aa52b4bb4383448f891e4a521b4c34b06d14d660dd81f2a5a306ec2ec92d0a6af) (q (ReplayFast.packedGroup 6 0x9429eac27b039543ae2e790eaa7a71fec0e853bf809e4efa9e8c68104e94f3e2e7805327394f36103901326390ade03b82b726394f2e02785cd0526079a9e4c85f09614b460268380a2cf16bc0e751658b9e014c1c351138b36162c36550eb80a64d0a789cf1303a13bee96880ef1d4a03ac89b80e51df64f1487580332226459c8b285dd25bb017c96e53c7a50a1fe29e2c5c1078622aa9bec05126f922ae02688aa9093213c424539f84224e7a9e1c5df03e14f060c992929e9b03bc75280df1e994efe10d85c3277b0a340f353b784fa4eda9ddc5bf0e7a18229dcc5bb06cd4ede2dc81d0a76b17749d9c39f21714ec60938298a75f0f7431353ad84d20b2a9d5c86d05b13c4e7898112a75311ec9d2500da01a1f128b3c0ef1d4a459c1cf804d21d54e9e03b939ea2cf03bc7528397074a0e7c8b353a384f60a94936880390060b5a9d0c03d04f60742971c49f072949b603382a526b149362e681e6a3f300fc1ce81d123f24a5a8c1c26906760b2a8aec4ef0979453e1929196a167049c8bb507782960402821c21d008a01c49cf4fef83e2493491a4f1b88c64cc2649c03f0b76094413d81d2884b01ac2f281f084a311ec1b4421387664e92077c16d01dd07ce43682dc81df444c7f780ef1e9a01840f98efb0082453c253842504a241dc0388bf501164574109820f0bae0e9c859904307261c9c2d78c9284a3129c03080410bca3c6c8ae91831076202c1285183894e0e4c7cd839b22cf44dc87585c111553c6e2f283a71c0910961cb8fef094e3d34030842522ba175c1c98835238e459c89b83c521d6209c78d5167884a19cc8ae44259e9a0f24071913684a3222421240ef83e63bec0208fef229e01b4077808b072e094483b80672226129c2f28e05a4da0e4a128d11300da03bc784916503e63bec020808b072e025c7f7914f1c0a380c03484a70bba0e4c41a91c7230645741e3939f0bd643ac82182070b7600fc1b3825107ce02f4935832b048d03be04480ee99274b8c94b40efa29e07cc77d842500da010404b8fef19261c4c393872522ba459c10b85bf20ee019c15281ed100e4a8c07786089f37129c1d0839281df165c2cc80ef00513c462f38608992701047f78c931e22206c40c8801111e4e847cd915d042e41dc03381ec9f373e6c82153a180da0a84152907717ea3c34968d18322b93c468218f1105424b44152915d042e41da968c2d300da17d41118f0d23053e6e91b8f1a9e230b6413d8f1a9927025c0368219041e0874859907722ba019c2ec92d1054a1c9c403888f2546226491a90eb23fe03be0778143094e444a0f9cfef229e036c7a68c93274607cc875804702f205cc8598f9b01e200d4788904304f6072c3fe87d3022611c423e93430b96459a788c20f20ee3c4488941f3a74600e49d0817902e642cc7cd847b274a410c107821d20ee07cc8ae53a58b7648ec8dd8368a74701b4051808b008e0114875824915824e861cd91129927453c7f780db1e9a01b40448c92a30719a48b24c93872e03a489b9255079205cc88990eb22ba3e6c03484a70072175c6499182a73f17ac2e1939da63a081c0f3901303c94e6e2e781e6a7070c241255255808e0f140454fa18b9e07927acd345094e1ece3d988369e3f00f41a580f124164d2a78dc1731f353c4e3e987fc9e2317940bc816d02e642cc7f78ec31f3507ce03382a503e510960bc90b2883f107c27984249057129c2f082a910553c3e2f2806b25bd3c3612a85ef23bd3c2612a92549e073d642538fa085474e0c78993831e1a0a8c1cb80891e2e3c4478d85dd02da3c2403484a7268a20dc951807102e605e47818f0f082e0a84154931d0be23c7a78cd2db24853c4678b8089069a01c41cb85ef263a0a840b9816d1e063c2403484a7082e4a8c41b93450af6175c3ea8f19078e3c429a2c06926894e6635285a490571c7c41553979102158a9cac5632727210c441539184d20a529c7c5f1040d4e361389266a71708dc2d253898ce604f29c3c4f90a0210ea9bac4ff0a1210da9b9c491070d4b9e2eb85ad25cd4b262c98640a57315540d74f0da7063c5c9c1816d1e123c341518f130bca4b241cb84a7072620ec405888925714db62f3936b8b7a182a9afc47b09b94be62df85e90e66182a979c3db08354bbe19f831aa5b747bc41b52c78a4e1dc295cc1791e1d4a9603392d0a4bf211c3f044e189c2209a8f9c5230929401e39c9006a04719f43988832a01b49048aa50038a4a106a0f9c5ad0e4e07ca7ffc5ab0e4617e27fbc5b706d13eb63a186109f474d6468783929e3b155419e81ae9d83011c21ec5c107050a8e21e82a3008205b476093831e123c5c78984a700d205cc0bc8f0317ea3c3c78682a50bca105c95c83929d8310f4151804102da04f476093831e123c6478b8f130bae129c0348393106e47bc22992c709b2137c78884790e361c9c78e8f1f26be3c3a7d0c4af20793d667d384a51f593b060bc843d054605b40b98ec11e123c0c7878f191e1a3c5c92f8f129d87129c9654ec1827a3b048028f59201640247fb9155106a471c4139003204e19b48064ec19d8201847618ff91ffe3ff4253872725aa20dc8f7845309bd3e7e41b92a3082d3b0e152935b203a406c7ad872725f23b0c96d4ec19f4e3e8c7a88fa91f3e1c9c2ec9155203249047d08899204e) (ReplayFast.packedGroup 6 0x536e21792df81b6306a640c671186d2b0e28484f7182e011c0228043084619bc63c8ac319024b7c62e8c6d09ee141463b849508f62d1a640c5e707924eec6434ac398ba318c636830309ee0c442828c81053a126c56154d981ca23a4a6bd4d701be316aa6bc0eb085e31d26c0cd811b260eec6cb4d81874a0ea46d94ac388fe0a0c59148e991ce23a456186671896011c6c04ac386060c54125850909ee0d64211866718fe312c1fb808315855336a668053008e308aa66cc2f008a341a474c66711d152be29f94ae929b0fdc56148e981ca31fa473c8e706060c5412581850616061ca6b894d127e096c0e1802911d253640c094cc91d3060447480a718f953663338c7ea9af239c1818315049614240c2830b09ee061c21183530052070c12d893ea7bf061c0c180d691cf0c2c181831504964f7c4738259127d4a160c2818729ad239e4738303062a092c9ef850909ee10bc210842f030a061ca6c894d25be0fd41a991ff1a62364c014813d0bca01ac2c892fd07061fe41cb9284a9b310bc3388c74a9af07940e0858f005125360c28187129a253c01452dfa5be0fd41f88c6ca5bf31d41fb8d6c91cf0c0c18a824b030a061c96f802918fa060447394d7014e2532a6bcc7d0a1213dc210842f01b632aaa6ac4251b414b7e181831504964f7c69d8c7d06a635f46d080390bca01ac96f8d1b0b7648eca67c7f9111e07c296fc58f03ca4b7c6f5821d29a54b7e69d8da100d617941a98d7d073a4b7a9efc509030a13dc0c381c300520d4c21193df299e31f2a69c0e5188d533e0c0894f299b029c47453df89ee14241a98423299e253ca6994cd09ee14241a98423129e534c636803f18e216d42c785ef060618c4643895b0ef24f7c9dd8217072e48ec60b87ff00be1f2aa69c58f06a60c0c27b83f70cde35e43188d8b12b61de49ef821701ca30baa67c58f06a6533c4a783f71a0e079410894d18cde35e2a67cc6303ca0844a66c66f18f124fe0c28187128224fc01454cb80fa017c638487b8a5a0ca443d47b3894a1ecc97f41e3851e078aa64c1f505ca08a2a63c12705d605eaa62c3570975530e2e385c5092517ce0fc85f2a9831d64312c6250a1505860e281c304b1056e0ad8161005152fe29e874f02fa145442154bd88c61252a5dc35306aa106aa5cc6ad0d7e16929f9c53d27e648542b154b78a7614f45f354b58b2a162436553f3866e4fcaa59d1c30ac952c62e5937d268602cc0cc44fb8a0213ec25e54af834652b68ed8562a9572d248b8833928ea068c32594a9818610fa9b3c54d26ce10faa53c4632543153494f84bb0da204cc95054a58a7a14fc55754a3868a1e92a50c3db084507ee0fd82cca93f0cbc3ba54678a6a519aa4ec11f0535526e2e681e8a93307dc110549785ca07ec11054958a9a10faa49c34304c31bbc2a7878e84bb0984184825ca92315340a584bca91f1bbc974548d83ea0b32a3bc70328ed522e0908494a91307d4956825aa8c31b54a3054878a961e64a42c3430f21520e36b8ba0840b17c410254818a2621e2a3fc46b020151f6021808aa8f713c425e41a58a8a0ce437081a4a8f301d41015459a8b22332a3bc157059551d619c85450f0551ce1f180a0a83b040ca0e53d98b8a4f6432254718a3a1d82a37c68308dd069609d878522de06928f2c0c323c951b618082fd05fe07d412d8787059151ae28784d30abd51a62e685c90ef14fce29e93f2a8cf0cbc8e4546583ee00a2a31c1030905518623084c90969517e3cd945d8d6a1dd2a2dc54b0f25516642b8484a8af07fc94554278a82509aa2ac61f0b8a1902a29c8d12805514619086990ebd513e0ea826b0529234e23084c90daa12144698780a7df150c19c86d527de500aa26c22f0686097aa25cf09059951260ea8294a88f09a414c54398d6650e2a22c4fb0841510e2e39342a8831b4409982cca87f15149fa543d892e50ee2808420a8730cb43cd94378a4e1dd2412c82507f149ce9398780a86b049c24b5433866a150c09d86d9034a0abca18c8170fe150be2e58382a7ff17bc102472b8dae1e049ff872aa85b2d243c1542b88ce040242dc7eb10b550a68b9875ea84f1b543c05425823e0a62a11c765048d50860ea8296a83f118c25d541d8d160a62a0dc075005150660aa84bea7c716349f15417919e21442af5415899a159aa09c3390f0245bc0d154118bda1c1aa07d2390d95503605186290495502e46b917310f150261878246a80f118c24954058a321a443af54038d2245f2a00d19f0ebd4ffe3de88d8a7fb211446d53fb90ae12029fcc35b098e438a9fbc6e10f014fd619b93f38dae1e029f6d3ed07f54fc60868190a7df467c3c053ed909e1f9a432c86511b5209641288cea7d708cc32053e9892e124c9f3c05125a54f962e286c727c7166c32053e182661b441654fb183ea0962724c5c303c51fce3e787f29c8f3ec4724806b00d2391a724cfb11cb6019c7244fb180b6017402f8fb0a49701741d485e500fa492c1c953578b76073a8dbc47b007a46dc1b45137a76e09f49d54f4d8b7e4f7a77dc03f276e46ec95d40f580e603d2752c6cb0d8a09a49ab40ef81de3a947a68efb085e03ac89b4f0d80ea3c329efc5e70e7a182a9eec54b0f1d3fde23f8ff69f47127c1508fa29e1301d478453db8bb21c9c91a53d98b361b2a9ebc02f076a)))) (q (q (ReplayFast.packedGroup 6 0x163c2c880288427021c097868d1246248418a81850606061c4a680290b3a084c10e8c528427061c0c2894d0052167404386451476061c0c2894d0052021c097868d124624842848315060613fc1858245041e32d456282131246537a65acccd0a120c5427f830b04252b1618a830b158a096c4b3839d29b92b162178ac5073a31e606d8c9e958b060447980a713b128ee0c38185129a00a42ce8087025e1a344918921062a0c0c6368c710c8a0914107821d0432319463c8c690bb201ac63b87271fdd25360438315060607042cf8c529247171c02383c51299248618a830312460704122892092470c0c18a812f206201141228923196a010c0158181158a317465f8cc922ce0ecc51d87ff014e20bc9dc4ac58a0a13dc0218495008a0c0c0c08311158a28ec08694e5157532d6021804500f613dc28294cd196a344c24a847b158940c60c28187125200a2520c4a7140d248e097892325be2902491c3150606070400a8245124539261cd8dd0999b10bc8184a419c9235e463c868d025e060427b85051b3a05cc6e88495199a0e6c23d8a4115ee029c22a8b00a063036c6534e498d1a04bc0438509062a13fc18585bd079218342f385eb04251a36346903118ea53849ab8f091c914d5e097868d03864b7c04394e10c3e142427b841d062a06141818187041e091404180290b1e1912818c12f0d1a070c96f903126ae085c107936ca827020c014536d8ce635e468b8d9d07e600e42dd923b073246ec1b353578d1a53847849374a0631a34a70850909fe40c47848436a06304bc346821726d931fe17481570dee0b2a346c68d206231fa96fc185030e0d4c0238028a47f1e543ba468d8d1a0c0c18a9357048a31fc097808701d206140c38c6525be48fc02380290ce631e41e38949074231da96fc185030e4b7c63685c7008e00a42cf8644a6db19cc63c468d8b3a0c0c18a9357048a021c2c7850909ee0d4c346535798fe061c0c291ff206203a46368c6525bf0e64787528585de4db2818c0e918e1394e0e08045005131fe63f8d929c93036c6514c7f9a6231d409780870a120c5418184ff030e060c03585e501b6328c06b84350cba187c63f8245027a07c44028809100220e48b39357039e45546db8d6d0b4e16e41cb8609008e510c32186b31b8531fe2f2806b030a061c8ff80451ada07c4404883922aa0e5c1ce808b043a36da491c185030e2484491802898a709143224c4f84fa2aea58dc2eb0441291618184f70c121834a7782208c2b070c10a8614927f15e40db48e98a8a504a0f1c15702f504be0f18c17025e03a461b468d883a191230ac5bd0622141430f936d0b4a1d0439d868883c75364097d4d729da04bca6d82b6825f061c1818315025e0914a6d81810616060c06b825b241e11640db412f810e536c0f1812f01ca31b463f803318e2017c1cf85dd217220ec3e694ca856f142427f843e8427096c9ef843e83c716f427b850508160f0c9f3837f0c8a191c2c98213241104bea6d8c17062a0c2c49f94db010e16f460b81e30c8e190c30a85930d1a0adc22a860d030e061404385bd0c86167c2ce80290b36084402a8c570e7a40c409786c68d1b30bc6258a4507ce30cc2ee868d042a23a2346c68d0422314a346cc2b189e16dc01c834b06060c446118297037209f40e78b290ff21ffc3d5882f0d1a0daa522c315061624fe12d82b7a7be4b7a0f1cc2f0b7a0c5418584f70a0a0adc522825b127e086c0f193bf189e307424d847f163524fe62b8765185630bc27b8505189e314c49f804f03b6307424d847f04fe2d5a629c30306223924942804f0531291618183110bd608443058e49250a4c7435a804f05c60a6215bcc4b184653ac52285bd1846533ca7583e70c8a18542dd81b906964d5c3fc82b718ae53c43d585dd18650ade27f8505042a394c15b8c53184212f461e84a9158d53c66158c2306060c443b28c4f052e19e413e8c530e6e2c9c3928c3c948b0c540c0830b04b6029c52254cf9846174c2f58c27186601aca679356a9d753ac9ab54ef8e861d043ba54eb8b7600e43ff882f06ce53ac61954ed98f2039462154e3862a0c2c330842f04b1536ea6d842f29c5536ea6d8c16a9d70e6c61e54e9a9d20e7c1da8d96a9d335a41d48d72a9cf539c1db83ab1ad1539e619839d185d53763348da4a9af537433494e729ae31faa73c0e529b9538e06f80e518b5538628484ff08695376a6e86691895537660b94db0ce630daa6cc0e501d631d2a69c05f0725534614981309903187c9294b45894e27824efc185030e277c4f08028949b171c4a645d58baa1c6c2fc45a3830a061c2d085a2929b102c1c1438f830a061c1c748e988aa1832473c4a52495084e3598496810f239c0158303062a092c28484f7010e31f447484231afa253462380450086346c6688a4d01d236ec1e48deb1bae11ec1094a4d9b4206045618a4d014e2d12561c39b1bad253604380e518f923a663e804729a5021e4738303062a092c28484f711d253645618c81008e108ca6e8087129a53841e494d0a9bb141427b8047008612542848423008a2b0ca7183f7168e539c66494dd1985539e0c08a4f06060c440868b2129cb05e414a54e3808e537ca70c0e91ad9537e21780db1939537628484f706b20e6c2118b449903239c47494d906060c541258ac31902) (q (ReplayFast.packedGroup 6 0x175c3348dbf148200ac0258d1d278e21f2632d26918c7104c20c8d6c98c3318462d921a98c313fc18583110a0a1a243b2878e98bb16b41b34c5b8c3e4982625d1d10ec1311e20591f69587012c5614bb78e86182a561c5c904820792535c00f008204ba520c41324d1039e0c281870b3a167c014408794d6039c6dd8a41188e36841e48deb0bae375c5618d7d010e346c2dd8397176e20a48e3924111364d1494b8cf70e4e05c46ac4bb794d6039c6dd8a41188e36841e48deb1bae2b0c6be80871a3616ec01f8397030a06041b4825108e23344021813102ee09dc6ac872723f129066eb8da100be2b0c6be80871a3600fc535839709fe14145208cf7097601f4535807b15860f3c6d08d7d010e346c2dd803f072e0c0c27b87c70f8a471c920930906d24c9c9a28dff08e2380c2ee85bf0cfa1ccc24e8dfb0d8a1e1c8e44a419b42017c5618d7d010e346c2dd803f14d60e5c0b38cd104a2493c98f40879482003c025808694832b0c6be8a6b072e039c6dd8a411bd60f246238da10066017c5db8c4b2796084462d807c9897039c6dd8a6b148237ac1e48c471b42017c1cb8cd11896084498f8c5ba01a34ea625ca6b072e29046f580e71b76375c6d083c9188e017c5db8cd1158635f423d8c4b0b86079c1478d590f664cdc70147b38e3e1eca625c7130e661ecc0774bb7948237ac53580e71b76375c6d083c9188e0e5c5618d7d1bfe4c2441887cd00be4b0a520c1c1158635f4535818509fe13dc2828187176e311c6eb8da1189637fc249847918b602040b4802919ee53145204c5b9bae312c6ff8721158635f46d085d718b5312e5358bb7188e36842eb8dd7158635f490c8d590e4e312c62dd01919a1312e04493ca976f36842eb805f158635f40198a6b072e4bd402f8ac3176e35f25b8c49129a12d162dc82831e2529ae5358d7d1587039c6dd8b2f00ad29ae5358ac300ea01c465580df188d2b0e5358ac3188e00cc69d8c471b42375c4908cf700e6037c6554ac3958629ac18a84ff06161414036806f04b2368467b8dd70976129c5b84ac395863682535c08714d63682597c04d081a49a2535ca6b1bd6039c6dd8c53081a35f41ce80e71b76314c2068d7d07ce29ac6f583150606060427f8505030e312c62380410172375c0b6824719ee12ec5a28b2e989716b42eb803318960d9a629c315060606040c380bb017e012c1234c4b80be20a45dbd241276529ae0438a6b188e2edc60b4a6b81ce36ec04393c51afa29ac69d805d1b420e7c94a4a6b94d6070c0738dbb010e4f146be8da1073e0c540c28303030e24b4014804b1857091c5604a6b81ce36ec04393c51afa30ac6688c4b1a3616ec5358d3b042a35649d087f92482037c655842f1b4237ec02f93b494d7021c6158cd11896346c5358829111e5352535c0e71b764f146be85bb14d5312e0738dbb278a35f40198c4a9857039c6dd93c51afa00cc18a8303009230ac1238c4b842234ec02e8da1073e4bc2615c181030e02e2610d3192771305e020808a976f0c541818181030e08740978247008202e2535d3d71bad039e53580e718fa110418a83031663091c284818109ee061c05f80b9009a106a535c0e718fa1104284818509ee061c0258a6b0882142427f843700da03ac6234a6ba3fe106c93440e794d6039c6234a6b81ba32ac0518a6a965f06140c38e5295970a3424b4ac58a8a068a535c06d010d294629083230ec1038652880e101b2037461b40e1982e038463a4a519836316c0738ca2947706040c181b693bf12bc1558b5a92ef0b1c1528aca8d1b482c08942138dde12e202bc21300ae036c06f8c1680af084c0978057182e316c03a807318e23194630868d18d231dc4a4c3a9116d1a363468c771243129c925468d805e05d462e40578426039402b8c1a88e717941ca40578426039461e80e5042604bc6198075184e17940dd834d00e630840748c3700ae003c18a8303030213fc28284a7097611cc0ba8c1d01e200d4346880510121f443d68839014a0e4c0888a51072e0e6c238824b288630ba346d3c3085e312a2d1c73b266d11ce07282131842129c61385e501d230dc0978057062a0c0c0c0830b062230ac16382a5111229ac40480a710722cc45db839304960e6c2058c2e842704bc037807100da168c109868d094e05e40b9892101b6326464a8473191524866348c6508e63172346cc7918e1168e63080db1919084e63b80db194904be346812f0426021c49180891241084e043812f0d1a248c4908303062a252412281d7071e07640e085a3042618dc2d28219043a083c0ea818109fe0c2c1888505030605b40b991d3129a0b1c25d89db11e6241c4bb898f13be043409d8cb09293021c097868d124624840c2818712920704022821d005225344a54949810e04bc3468923124206140c38a3b1292252ca094a3b9476036c097868d010e248c4908b2f194a32740bc816d02e62b12597c31506164f7c217825b042e2532562c087025e1a3449185050426474c1cd8cc308f62534043812f0d1a248c490830b0622085c1638ceb1a9a34b41528b2e9477021c097868d124631b46318c7714760e6c6384a3b98ee31b40bc817318d2324c62e42138d1a021c09782131246020c490494d947625341ce83b31b2d28ee6b48d79074e35ca4a6ce491b39084e0c281870426) (ReplayFast.packedGroup 6 0x35f619c87809af30c8c29087e322e60634a0e917c9ad30ca409386c1053135860fa928a9ab315049fb4d518a960cfc3c74d4d87b6115c21d4d4986fe14cca584d438a8a45c45a481a105521e02648c51f192134ee1a080d5035d34d635d84969a634dfc20e4d2d8b4a1d5c13691809a5309ac6614d25a91e34763d391ce9a3714ec28a85629a2f058c78e4d138a4a115c2bc4d0ba4460682683c3091a070bf4123468d8aae0d143c982e9029e512c638408f811e00d43464cfd87b614c48c9863f2372108412485cb00a647f436081e699ef158c678d2150f0133be262918899d70cec7d84ce78aae0d143c74ce389de13e466fc6bb286933460a7833d058d333635a877299930c3c17f81d5048d330e12d825f012e506a65fc32528120a5a65cc32505da0754a049420996b14840c74cb18cb21bb43c54cab87b6115c2104ca794da029c5de4ca5831e1fac468876099471bbc3a24c9f80ea49da247c051091e510a64ec63f0eed32661a18b60992b194c2d247c38f86068a648c0a7031d31e6376932898e30d149bb4415809609040f44405880a10542854c658b8a3202631c0330b5a175c03e88c30f8e1f148e3924106d21324a694c61806216bc46140f781ee4f42613c05d2629308e0289372984314ac1ed8f1a983b01c42f893ce983706140c38c78965f171495e4a6b85060742526c36d07a5290622a86c892cf259c32f89ea90571c842fc45098d661dd21c8c40b0c810e3e039816485470e44151838f186e14240718c1a8a130e441518c3d071e30dc2848c2718660e8478745098a120e3e1c882a3187a015c0438a41165e00ac024804b186630bc60e8c2307364ea215bc2b71b2e364c1d68d68856f0adc6b983a11ad90ade1cd83991b650a8e535808705460e5c15b812f148249a461083e7083220ac284838e905729ac15b812f010e49a420c83e718420a8c1cb8c91127e32521c7cc65127e318a15bc0810547015c535808709fe14145208c21204e20ac1c7807100da01bc25d82a3149a25342f382b6949b49a41f3893f193920ae0438a6b204e29044159269010e0f9c610894d1932345c6bc893f8b763182415ca6b010e29044158a4d29c120ae0438a6b148249a40c38181017218f4304860d043e2fd40c2882b005224fc39e87370306061428284ff09720c2c18882c902ca1c4c0438c2113521144638493f830213fc27b8183127d20ae0c084ff09ee060c49f8087030e060405c92690c7a182438990271842061418184ff061613dc188850503061cf439b8493052e12e4164813102ca31c4651882b19d6339c66f8cfd19e2338c1cd8f149057327c4154ca388a2263264fc2a505563582415cd2d1a6a34a46928d4319720e844154c7d82da12f263bc5bb007e31da284c50909fe31f421a4c9d9ad234a40328c9c993306040c380bb07ce32642d68c61271132663398d6c992b35a47878d289923142427f84f70a0a34347878d0298c300fc6304c779fee0a0c0e94c719a6204f46e48d5119de364c6e185e1251d31966b680e31939318e09e80e31921185601f85bb24750e46043861507223194a748a451b010e4630a839100ae29040434391872203ac6c9439180ae021c30a8391006200cc6318c771a0d318e0438615184306040c3824101710e4630a808700ae2904a708057010e31942de84ff0c3e31c4320864307ce104c12083910d9231f40758d311842318a63ec1870306095403a80d6872301ec075839098e3185402b80870302061c05d863f017131b600f925c98d311543204a4d803a007c2de83150616187c2f385a50c1a18246348661149a10bc0fb825898d313fc18583110a0a1b9c3c793bb0d11293628484ff149a1982630c367237648ea526c0d3086d29161e18a4c8f97322c3e587fe8c2b1854522800f025e012c024804d0056318402f807d0f8e1f144009241217215ec2ee923b1a3931866b48cc31a164ea46cb4a45801e04bc02694e88c2b003c097804d29d2021c6328a450bd6003c097801718e218540258049009a00ac65187c71002318465f8d0727aa3522630c08718ca29142f5800f025e318412a804b009200ac06f8c6d18d12916522808718ca325464f8c7c992b003c64c80df19292916007812f009a319404381eb00ba53a45228c9f19461f1444793c303e217946d24ca3805601f264fc00f025e187c2f394e30cbe3182522c00f025e0134a7481eb0096021c63285bd00f6327c1e6861f0bce29146464c9f83d6003c64c80df1e1e327a64cc3150616096c9ef4c61802a005c2de830309ee187c2d2866118c2323632080b50c85322e2dd93a098fb03ac6984c6580f6021c02b8c65072e409ca738c6500ae021c1cb90271af20ed46e84c798382012c0144c6598ca015c0438d9d18f2345c0258c7c98f3017c63c8d79006616ec07580df1b6e329c2178def0bba4f1c91d4c7d81d629046db4c79810e013463bc41924d131b664893a9194931a606f8c8a98cb015c6348c6d005600cc3398c6498eb4b947ff4c6598ca021a636c07b010e06040c38c750ce602ec52080b918ee09044188c6d072131de1f38c5d18c531d6025800f00f631d4400887d01be03ac648842f072131d6638883501be03ac9a98c9f085e364a638c1870306017c02e80591a5a327c12a80d698db1ee443e4c6980ae021c07594dd00be))) (q (ReplayFast.packedGroup 6 0x2f3c28e86310eba1a2ca12812902364d3a696d54f16d234b40fa8aec9a5b2fb45d4833716d208bc5f5957504be192c6968be90dae1dfc46b914f29c934b65b4822f2aea34b412f55778412153c3d39484aa9f2da48d4954f1552197cabb54f9864a53e2abbd16f17d9542619c85452a1251d2696c9bf1386060c20a86570cba059ca778d2ca843508492954b1830608bc3aa94b120264f349fb807718e155d606a8b68a2df0ce48b7514f8646453aab9c269058d553e5b4822f2a9d3ab67a780df1d5955c61ad90cca9af0c3c13594d6aaa7028caa94ca58646148465254dba9b632d23b1c8d10ec555be5a48d58aadb49d495c556b89de13cc21f556987b610faa7dc1d5064a0c8ca7d8f13052a1a2c081917d234645faa7dc52106460c3c664918f0c5253ea9aec4370d924d72ab3c8bf0c1655962f48792a84b0c9414d829903be5092ab1c6d711d155862a68434aabf0c3c122541b8a9a506aaaec5bd0b7e4f1aaadc5f100ea081aaacc5e90e11514e191917f0fd6514a64ac553196232543c855578a860ce46ac813b2a1155562c6860aaaa71f0465a540d86465032aa8c0410489553e06a8258aa9b404ca7181870546015c0148629016a314a8b7c22f04b246a4061864b22de2b12aa5c1e1197d5526038938eaa8f097c12c85ef2a8b01c498e554382e60a52a10c7572841535e8c780ab29ad550601480af0c8154fe1cb85f8aa7b1d5c2d2553b8456088ca9cc07124ed45be8b79474aa6f11e4842553586824602a99c0b104894e8629793a0aa6314741fa8760aa574b3425d4203840a080c03b84bea9eb09a4a7a90130eae54aaa1ec52b287954be92c86a0915b155c1a288acaa5b059c20a552b84d2404c19d8759249d54a635d9527824e0a6a911c32524460a52a92c65b2425548e35c81dd053554861ed8423262a43aaa8fc65d269e10e2a8ec2372869506ea0d84baaa370f843298626a9970cfc19482e104d2060c0a78cd10aae466418d82cb0be208cca658f130ece4634a5c5519a31a486aa8bd2e9282617c412d551583b60a6aa89c6390ef152c61a1865b04b617c49d248ad915a52c49d2551182460a52a87d501036d5436303874a9a530c1c1878d28aa1735f4a84d16f03414f866be93e10341541e2788501084554160b68c71036d540e0e39424a3cb51d48f28ac4aa03054420a54ffa99a06daa7ec3f720fd53ee0518ca4a29f45cc3f18521196a1d840518629229d51162779444a3af197c8eb540da2e61f8c19285211af232d43b0830f281953e608f937ea9ef1d64119831aa9eb0c940f086b9052d53ce0a691aea9e301b4045537f816e4dfaa77c1e10d720a6a93ac0d124e953b6231929aa9d714843b054e784ca207a9abd3571a3953960d88a74a69f034c9a754e3830a09ac8c054e19e260a543458103023e29d4a6fc5210646536c0c65491819e5242a6ec1df02460a6aa65ccd1029e532c10354dba34645f2a6cc1df24d5535e0588028a9ab1a2c3af54bd86da52f2a68c077040d533e08d8129005153360a78414a74f14ac9d3527f864e49fa93ac0cb005122b693a88ad299701d463854b19e1a22b403b81aea93f028c65a5497861e0c0414b5491819200a2a3bc355087d51c60448226a8a309b4344544b852e0a6402781e4a3af0d0c8eb42098dde0822a1ac3e10c4d50961358028a8430c948c0919904da169294ac52b06da4a54249541d82de10529bfc53303311c06380937ea837140421a541384b64fdc12f5409846a098a9c5d19927160c6a9fbc07526394f7e0ea8224a7af05d414e53d584da0c6a600c13b03392a1e5438c9118014f3e2c685890e194f1e911829ca7730c6c8cc82330b494ed61aa8434a76701341c346838d0616929d4c5530f154e9e1b6841aa74b155c1a28792a74304b40cc53898cb616929bfc6fb0b494dde2328492a6e708cc9d7536d88aa107a9abc6f125d14cf68be81030d161262994c7e319214c6622a9228a62b11547ae53098a660cac05b817503314bd619580b7232d4bc619e831aa5cf08cc31352df82764af62a181a0a52b140420d528f8c6251c2934c127093149863688746a4bb0db424c524f8b4a482c10082c8a4470c3c126520b8dd61bd42d251f98a9a10ea8e8c22f048d1cae19b872aa3130e6481550338e9e40ca631c39d18c530761078c1ca2cf0ea499e50a78b7647e2852c211274d13861d984e0a0630e749734d498b963522698c3db1a6133be29d8cee94d716e4535500d80be4eca7fbc33f28ed3fbe23594909f6301fca4b4fa188c6522a7cdc32728493c4e19294209d8300ec9ea4e5380d23e6a724c03f2749094601e82508ea3018c0f8467b8ea219ea116c1bd04591ec60de87b0901b06f44064821869e2082408c34f10210f661a783d8901f0d3c4074d7d8a8a35f26acc3371ab135362a48d4c9a2715246894ccd8652333265ac323196932c62a98cb0995714946554e03807e4ee262dc5ed18b537fe28c94509bf70ed49844def807a3fda69dd0a70e2a1c7438d90a4882b155469d428b8b92105207bc28b01ed308e2e58c229bd7014c7d04dd78a6a527a6e1c3c71d8136fe3a98181065e1de431c86330a1611a42d24dbb867245c45a485451afa06843688133097936961a1865b03f246a26d0c5111b3b111c2b24d93a3ee409c1224d818aee1172095c12b0331) (q (ReplayFast.packedGroup 6 0x7e4b04863f0c6a18ec14585a50d4a1a1c3428415283a05b4915816704561d14303876b204e126c0a28b7d17322e5c5ce8b910dc24fe20a2ca75028a1f845a48ba91ab22f82b04c22f068209640c18753063647440eb8211041a083cb0491930176008413a86850e8d58269e880f701f605eaa32c9c32c122cf45b4822f048a075c0ec81c1232e0d040c1957523aa0964640827384e65192b04c9bf13861e8c5b48341167a08bcb0480d523aa096420a8657283a05b4b0591d10456180c320560b83b208449879598ac132da459e822f016a02bc8d742738eae09cc18d51af8682105406a825903ee46bab03c5a1004e09d2b02c021002602ea8f2d17116924792aefd1d10ee647240ec86812bbd2a1e22e84368f0b02241e64145863e565454341418a821e12003c145000e0502b01c6b323255806190928eabff56548d18dfeabfb053c95c55fb8382070c11155f9885e4ae2284c52d0a110a1e0868286abef010405d55f58b121982af9c26f059545fe46387e1063e45fc13c917cabcf45c45a48ac528ea030caf355f1811205eaaf7d39918f14bde1d492f6abdb012409853998a624e62af5c049008205eaaf4c6b30e89467609986d10c964672af3c64b04c5579633e8708a73318e435887708eef14c43bb87750c6618e49cc55e38d661dc2af0c67d296a1c22aefc52d0d955776675830f1ac156fe19195beabb709bc6b047b7820a04243db468d8de21a32ae8c5c92ba157660ff8258857b0af412c55d7845e465c123804b2bab170c0f355d384e21a9c933544d8cbe5132ae8c04503cd573e8b88b4927c20c3c8f255cd8dee572e0ab84beab93170c12455c7ab46140491455c58d6e1a9c9c455c38b7e1b32ae0c5eb27ed565618f851b021a06328d0c3230a421f8c8b991a0a3cb0ce48f2540ba962468c94752df866a4b7a8d0ccb523421d829cdc521281650fa409c3412b291f96029939a850b1f944098284ab7f1f8c8b9917f04fe45f2a18c13b0a860abca1881a0ab7b03ec20a51b38b7e1b1a143d1b3050d56ee35b85a48ec71484191876319694936125824700964932609c35706a6124a351c04b00920a5234fc6d70dc2304a2bec6a30afa1a7aadcc55528e6463401453898caa4e22694d5991a5156de310843ea8970ca4a258778ab6b0ca400b94b92b670a640278296aa23076ca8855b18a8a0ce40d04ac586722b12ad7c52b0846140424d41e583ca011414a4e03872e380aa04c5970bda502401455ad8aae035432f9568ab57170c2df829aab531b4425f552b8a9a54aaad3c64b01860972ad2c59b0b261c32ad1c36d23a556862f8870cab3f08d4a39559d838a070c12d559b87c23c6a0f2c2952b0e0792a32d34f04b251cca3247858dc21e12985c7592615566632b865d0b49565e231852b06da124a0afc5930c8505660af81590051565606a84152b2201dc12c411b82362cf29eac75727a9564e024804b0535564612f82590bde4c7291fc3290d6a48faa8cc5350302519ca8c861f0181563e35a87951bad563643284b0ab1711ac285558998422f3aa6ad4d5053527d64fa89f9005149fe35d927eab0b1aec2979584a7c3151419c917116924f82ac3c2950b9a0a620d4c1a911a94bc613492f0ab0b04b48bb544b852e1724a255583844608ac03891deaa2b048ca8a5293809a4a4aac0c6f1059555fe93e800f252555f6295841a896b1b6423084c9027612d2abdc5f10e111d8e3f58762a4df140c27a849482372bb4175926f02362bb489fc1d52939046e57682eb02360c9457681d516d247443b2863f0c6a1d4c937818120261afc35686b5138626fc5f48bcf175216942258da503f22fb411186d70bfe17a422e913eaaef155c8c655658bce5592937caed03aa046c17589c3137e29d493791931e26537414d8bcf04da040c093844b0a3e029c0948bd90fce213cabb86290c7618d41fe83870b4a0d6c5e180890bfe0f3aabbd26f15da07541758cbeaa9b1b64a65c4611a17150c685526f95da075408d832524de18fc8e8811b24de18fc1928c9d036e55dc57682eb0ea61e94a65954ca4df06dc08d89bf13862bb417581d524de18d4a5c8b6903f20d048d485e7044549be57682eb03aa0c94abd8295024649baabdccc915d9539632994e4aaef2bb417581d502361ad478994dd05360c1c13589bf138655dc0db5579a4fa003c935557782ce55b2aaac06d00e20962aa7c5552319515e0a9945685130c3c1448246aa331d4c67380c10aae17b4a8c554d83aa0c946648247197e0a5411986ad0d7e05cc110822b0bd631b48ef5533870e45940268244aa170c940ef9532a9f7154c3c8878f0ca61c02a72c6592971538636881332a15535e2f495550e1104a6053818a823704a408d830717d60c9457681d529c152c61918c90a84b192ca3a54218daa23a28c0c32322fd453e23486e90d525142696d4350b49319639e879c8237046c094c2eb15d9046eaa789bf13862da40948755023607fcaa6411b96d204a432f8beb16d2553c094822f04be31945548ba9066a55dc5f08543023531963aa89bf1386060ca58918103ee535ca7d8a7482532fb46968aa90a8a0ce4aa789c316d208bc5f583251476046c12f864b0bde195ca3a942111ae16340f0914f048e29d4632949c82372aa44df89c3018601d406681a30fde45cc8a78a7529f2) (ReplayFast.packedGroup 6 0x478478e8204acdb0c1c17e8296a56f4adc21f566b8042004c05e565b8382596aa6cc325048e536412556698a6a1de29c7c075271d599e27e8507086959961918b40a7430c9c9d0526784da499ab31c3b721994bc60c192f0acc30904a4e565f809a4d0ab2ec32503be53741448294acab595486d839f2201596e0e28246acb359547389657873a39f2b2ac3ab076e4302a3cc5110a1e2f2a83bc46b20ed1f263e4813ea71f51e49c793acaca747dc1bf87af0b960a6ab28c5bf0b860a5ab27c5c126855936289850f17b949ce36b86e117c50ac693982b0ac5b29ec0538bd49c3b47043af4a7f8a2a14442878a7e982b014cb164c119c3a03a47334289864a0a22606cc11099a134c6064c11982a1314608564b865252e43bc4cf78a7a33dab1dc1c12c7501560ed8054ac932f0426b8be2a0ef09ac83b5647a3c20972b21d1f72c852a0e28985150a222a0ab22cb631922295a933c6af24cd590e24a829309255906008800f01ad4ee619293b8ac7f21542404a8b8a2614542878a8aa9fb53f484b563d975a4b7c5f2563b83860882b1cd0f5223a0eac74556378b8e0dfa9d9c5c727651bee19f86fb0ed5476e8ed81a0a95b14fca5681a0ac6b0a9489b5633808a53c2977c75504d24bbab18c1a702f558be091811724e958b6192804d00a24f1a9ebc32503c216fc1238cbf061e4f5ab0ed61d17c6134c5eb562b82a212eab14c07300ea55cab13c0a714955896289851117a5588e06f80e31d155886039806d02f52c6e0ea8b1aac3f587c5ed84d11789587e26b84d3177d587626684c517b5586e280843eac3321442b356178a7612c2b0ad5952b774c3496f46a78d4e56eab09c43b0a161194acc55e38a5a578aa75ccb10aa653ac319921ca9d71ddcaf782fd0f1d2e7619187e322e632d4a7580a317390a1e34a8286a33f467c3b0561182a607fc1664145828a473c5b4560f82420662b06c5bd2355576e32d870c9f4317343634c6d8a5e3e823e5c0330f951fee03e87fb2475007600e8c6d0b49560e22e8438871f560c1c7552385da548aa8cc52f09290b061a281810eaa0cbc8cc951881f70b0407d55cf808249aaac1c0210036035a341d18d0d06142a636cc6d004a035aa18c63b0d621dca07dc0fb28171a1413a53f1866a50c29bfc31f0a364fc2756c52d0925350e2e286cc97d30524aed4b7d86564dfa576c167033105160a28aec825714bc19580b10255050619b8140950f0cecae748d98a9a36ea465c1811841225e0dd889703dd205e374846909711cae230835b09010ab62c485c92b0505160a2811b16fa375ca33868b0b8a350c5f68b87138626fc5548545067258345f48b69167a1a7c5d48a8704ce1b5c39588e91afa502c06188d91786205c04482ad1d5a07ac33e88cb04b958364df89c328ce375c2e2832f0a6a046c35282f116d22cf431a85a50bfa07e41148223051605cc0cc560b879e11726a1c1b102892df60a28181023606c45f68b8717d62aa42a2833916d22cf434f8ba92aae2f84b0588c71692350c9fa8be905e22df2b05c32b06424a3c6ff8bcf17b204849bf4b7d96d2046c5c38d6516fa231c8b88b49158a35f4a3a80c301be1b44325825d1cd6538610b874896fb0c849478dff16f94676061919c9ac30cec0fa83390a8a3584a7082c8ac1348e43664c9d865a32720a2c1b7167a05148eb8b68ac0f0cb43528774abbf0cb418d55b9885e3d72ac4c37b083d55d62e586caaa83091430f953d8b921902143c31f050d51962e58ea4850f0a1caca540b8bee2fa200ec023003a035a9fcc6d909921cb29aec6350c761c028eac6ef259d46be43b86e2991b197c3404b9d8c5209225ccc5530b4a1c0432c8792972f0c8ca054145828a2fb25c8c68708d609d20a2c14515d92df6ac48bd8828b05140db4a87970e2fa416a8ba88ed709c4164469f83ea0cec8b7468183ea09ce19d91a882c31a0434f4145828a2da459e8273065a03540b0468181d203ac7144161845e33ac3d18341082a05b49158ba90e162e420a2cb69167a0584139832d068208bc0a2868103ae5334178957504b207e4108876b0b4251cc8d74681967a2da4139814502c20cb41828341030608bc124957523aa096430f81f70aaa10540b7816d028e059c115860326ba1904205840f00aa56e20a2c161060a0bfc11f8681028905861a080d502c1051606a81448ed71e8c91587110e910516117834104b207dc0c18555082a05bc0b6922b028e059c11586070ed6051405d80290d9210448c64145823602d4026845d259a46b424a8145170d1dae057809b150d1a060fa82e719a109ce59e8b6904e61e941178681048a0704a6681d90682270c3b5469f9dda039474a468183062da41a08b3d045e2e5c3a9831b04e6046c3d28c9d2bbe18eca66960701aa475412c8c810d0a1a0420a877502da14b49158ead028a1a7c5be4b9796d20d0459e822f137e270c5cb91d101aa475412c861f03ee1054a0e816d028e08ac2de8c8d2a812e5e59e8b6904e61e841a089bf299a270c11781d90ed755d48ea825903f2083c3b583412b321a149158ba917231a7c756476b8682060c985953d063509ce5b4834103062cf4117811b28ca1d4c18d91990ed6465c12286350c76075ca66960701aa475412c827324a51dae08d8183068208bc3a9831b299a581c8cc80d504b2))))) (q (q (q (ReplayFast.packedGroup 6 0x7cc97e403788065b8c10e80dd0e6e1c4c72c80371d55396620187130e6e1ccc06e8f9d22a6446472c816d1fe9454e389827d2d5d3e76b71821d01ba1cdc3898eaba04a39640b68fae8807100c39b93c52dc939867a58c57885e454a204c7e10319100e39b87331d561c4cb5c80dd2dc6291439d85e91d12398462b8c59072e1c4c110963b188e43ac8fb84090806396472781671c8a485c8bb827f09f211943418f0d05424874388438f834e0e3a786d231260d396644482a505b7201c40e82da948b4f141cb8217241e39647558f9d00a2291478696e5adca0ea4b744f0d9c523a9c01b91370542036c71e8f0d0cce3aa27cecf9d2dd65b9c72281f314d55b9e01896e7276d5bae75096e981ca3bdab73c7ff059e459cb72c0e51dc13aae8ab8eab07524462b71c3972d725ade2f4860cad575aacb5b910b074a449ab5bc3a9077643fab55cea11d2a0e847444e599cb240fc1d490248f731ee487f90cb075a442a7cec27b04fa3e72a9bd0cb076a442a7b9c031226d39267248ea1073e4392724c39b075239e23dcc7b921ca0e6489347b987425b520e7d6ab207d0376b5c85e9039e0e5c30681cf01ba1cec39b90a90f7239ac1d490908f73087410b9091201e414c1d0806b0bca427449193c5216a3b4497e87f9111e1d449e18f2f085e42da0e7c73b0e6e1ee473581cf02da3f1a0e7c7370e7603743dc8e6b21225ae4854873321760f1c0e785e90e26183410b90530bca3d623dcc7370e761ee40728ed08f731cdc39d80dd278a03ac84e41cf88e211f49a180511ee5037639d87330e6e42ec8548713210a54dcb7180dd1cd637ec416883123de1f34848805f0f72073c7e347b9894e13720e7c167263e3dca06ed6e30e761ccc39b90bb210a16dc85495371c924274b5b8ed107e60d8c414883124821ee40e796e5212219ac85b925b20a63c2406e8f2ea4b7179492d56e5a122129c7e391e122aa414a0e7c21d039e403ab5bc7370e765b8c399908521525b9485a90bb2dce403c01f92bb10621ee42db81d121765b9cb5b900eadcf087456156e58e6e1cec724867121393926b5c85e907921834b7187370e661cec8549537210a0874724900eadc71cec39b908521520e6c84856e1900a5b7e4008614adbb421c1cd907eadab43641cd90fead731cdc399873b0b4e170c2e096cd2daa5ae440d88012d565b741cd803f21224edc88c56dda10a43c4b6cc27d03995ae6b6a96cd0b8216f439b96b921da0e6c88a56b9adaa5b342e085c30b4e1cec39987370e265aacb6c839b007e424488c93b70afa11e43ff86312d715b6684296d921e15b6e350858124d958d609e91231fb658d483156d58e261cdc399873b0b865b543fe881d22ae42a481f96d984fa0b72b6ac7370b861704b6a90e4adaf40dc850914d007e4edab6ac615207d5b4e2e087372da6439439b96d31d421cdcb6696d3073e442ab69d6cd0b8216f42e185a70e761ccc39b87132da65b54b6b8eab1cb239ac2bec03f08f209f42be93b6adaf1cdc2e096cd2daa39e292cd25903a15b4eb698ea7076a43b2436c86d03a15b4eb6996d587520ed486556d38c6239647558e7908f246ee30a803f23755b4613e90e0ad9f11fc7cb4e65a11241f41da8e64ad9b180c3008ae4aa6f54dc85d56cb8a46124ab64d0610736416a731ce6307363992b63c10309315b1629f8565242a35f2b61c39f20295b0628084f309255afe2a3941ead7b13e42bc56bba23e44d423c90d0982f02e460b56b9905e0daab5bc28302e63dca678c53d19e15ad6295849283a7074c1b556b3827a44f413e909c840f01c410351bba3760daab58c27d007e5abe0f993b68afb49642be56ada3861582b55d0250736405a97dd03d1e064beab54c52322ed4f1e19281d5278d4cbea6186410eb24cba986d181261a0682b53c26905c24ec2694c26d1a515a9635a9670abdf1e54af18ce70c6657baa75c79529d51e361a1878cad4719642a98434ad4317ec1e553af8c664ebab4fc6390d7a1de2b4ec339284d5a6e29d84cd0ac551666ff869928b1556e18f818c9e3b556c78e44b58a8612d2094c51f02515436178950ca91714bca454c6380be318a8b3c03122cd50c6196943098030cd46004be985ca2fa2940c73125015456175951494d700ec535559f819a567aa8ec6572a39567618a82a30c520c0c1254dbf8a6a36fa661d59d198552ae2a294aa91a7150446947d586961f52625c51318955a6619b8b58aa9716fcaa556978dee12e2a16c53d285a158ab4acaf315b6555c54856939ce20ebc74b5691852e5a3e9be8294ad1b0bf4165568b953e3564557568983be0a52a94c2ef2a515a1e26584d1140d59ceb398434ad0b2d0c9f98b2ca0ef045c83b565f8b82597a55ac53d0a7e14ec55a56838b960e1ab40cb5916de555c5b3567fac76183a711c0df01b6038c711567d91061592b3dc54d0975385607580e91c29586e27c961a8173006400780b8a3b7476c2b2567997ba13145f25677965a555c59d4d2d838e34b2b3ac497092a1b0c9d9c04d07053adeb3a8e3901ca3ada20cc419276534b6187826d1a59189e11c8626ac47588cb3b80eb1c71305660a8380acef588c7a05657acaa39c4b2b8e96aceb036c06f8e24ace714042798496ace30ca43bc4cf199e21592a16d42d110159be5e484d117bd57f619e95fc9e3b) (q (ReplayFast.packedGroup 6 0x34ac2f28fa31b0e4b8c3838709093e0a845dd93071a1e534a971c7371b1d3e8e6959317101220e49938d7696b75b9cb598065188a30d45ad8c9b1f4630c25adcc290bca01ac18b830d0eaa0c4c2fe85e90bce0b2462a825b035a0a9c4048b5b10724b8a7d1c359186a30a4b748c551776179403587570eaa5bb43838fa30e115bb639b8c58add330d461482a726b60d645dd502b8756017c8154b7180a62dc2b59cd4f2dd2352c64d8065185a5b9c6ab85e90bce358cb59880910724c9c6aa56e980ca30b46a7839f1e1e349ab73c0650bea08a2961c3b725855b8e1d583b71ad52d7e38988c293bf374c1d58c4084330c4c18682c700ca13f428181c10452170c10c96e30bfa179c26189df18aa358c6a28cff1b5625246f149df861a0c4c1638b5f13bd2d7618b830d04b61d545ae8d2e96bf0c5c186825b0eaa2d7c67082a916b52d7e3aa8b5d854e2d6e5ae8b5b0daa2d7a4efc317061a096c18982c71a4e33944ef8d4eadcb363c1cf8c58adc70704189830d058e019411485c304321d643ab8c9b2dc616924cac9a1132a1b544cc56e386260c341638bbb2dc6181cb738c2d1a4e33946aa8d4f2dca352ab73c4fd0a06130cb738ce11a5e34dc6a284a505522652b73cbbb09fa140c26196e719fe33cc78a8cecadcf1d5415289a1132a266436a8c551b56361c6f196e580662482b71c4fd0a06130c189830d058e1d544c789e113d633e63708d631a8a0a9467f4bbb977631046cd839f1aed2eee5dd8c31075235aa5ddc39b076a30d210cc7590eae13f43aa85e90e2253142d24065841e08640328cf902da2eec189830d058e1d5c27e87550a0612ec38885ed28be0e9cb7156c99aaa0e9c6a756b39a4e3574b5993c2977705b467c80650432083c10e84fd0a06130cb578313061a0b1c1cb96b72d92366c8758d4f1a5e33b46d596db054a12a49658bbb198a12443a356e38cd23772b70cd650e3a384ab6dc71b0e4e358ab66c6691b815b261d383a30cde48c2b5bd6b7073a0e9c6bb56b79b360ecc6b54cf982da08741078d390432355c67a8d9f0bca05cc6e98ec3199d019610e820f043233e4032888f1aae34e4b5b816d19e95ade03382a503d933e60329241111e0864107830d062605b416396b70bb233e49368d55268a353a67cc75709fa1d542818ce52d9233fc67684bb00d61c449e185ed19f15b2615381eead6f083c0b6806524823384b578d2f00d242e2b59cd4f00d6349ab55cd3300d636529b4c71d0e363552032c21d041e086444c80651a7f34e47878d9e99371d643ab81c106a6173c2d248978c2e225a032c317061a34fc9b4806504b2326cb558673085e34cab55cf0f1ad64f6c6cd4c9b8ea61d546a78d4b1cc21c4c3398d531aca15dc3ce4065ad56353c69386731aa610bc0328c9aad5f175c2ec8d2ead571d643aa96ab0bda1982b55d6ab2d5e361c9ed8de2ad5f1c741538e490b5a4d6c6b556ab9a5e34ac6a2871d1cc14da63ac875703820d4c2e785a50bda4da43378d3d124654de3398d32a6d354dc9b4866f0ce65aac78a8da312463652b55c0ef124637329b4cd630baa16a43399368aa6f19bc3399230a8bf19a46d34d3f8cd2357469f866f1bfa517c6c189230ce63702a2fd3db1bb94da66ad89231aa548c66ec89231b6932b69188669195948c6920888f26d234fc8168d2ea3f7367c6bd839f1889454e2d685ab1b0940a6875845b22c93e762f296e10ea13b1e0388045041e022a75ec5cb2d513aae2238631189539862d6839d252d396623c85b70d411b9625285e10dc939262ec85f8856b1ccc15a42bd861e0af2450c53f189521ae30896cd2d6d206e194852728bd19de3f1917310a240a48be458587b647ea2bfc0330b660da20e9c5bb03a5073e35088b110d500de39b96e3006e073c2bf82172d9241c22bfc737006e0b6e72495371d11073e38987370e660374b71803705b643c48658e49043a073c13e816d1e1a0a947e742db8e261cdc39980dd2dc600dc2bf881b072e17a41da839b05b61ee46d88e891b5e446410e85b708f2073c01f827d276e1fe43fe87ff111e2284459882f0d420dac2c285810cee0f9c3a88f3f08ba10bc2168429222e19440f7877b05421c4425b85730a150b6e38987370e660374b7180370afe206c1da8e611cb2087416d8e4e9cc31c4c39b873301ba3fd416dc2a500ce0b6c0f64e598e261cdc39980dd2dc600dc2bf881b073611e40e78fd9148b09f4201481ba1ca455c893881b1c92442a40dc21d207e00fc9db87f9111e442c2f2806b0ea24f0c730457f88821ee201bd6e30e6e00dc2bf881b148a41c410b80eb1d41291640d83a12d56085c830481ba0ce085cb55457f806e5b8c1cb80dd2d721cec39987372d56011c10e93430afe5acc89e84710e26100c0b68fde8aff1cdc01b96ab2dc6087406e87330afe455c885903f04fa16e40e687f9111e22240b68fe88aff00dc39b96ab2d725b8c10e80dd0e661c4c1d08397204a446413e85b9039a1fe444796ab008e4d0c23887fd11661a842c0926d02da3f62201c2a505b22064201888f0afd100e40d88191162223cb6d41f380a2011c0bd4037a78a5b8c06e87330e6e1c4c5228403043a00dc7808ee11d8a3b1c13e85b9039a1fe4447888902da3af201bc40312465b8c10e87130e6e1ccc06e8a45006e41ec800907904fa) (ReplayFast.packedGroup 6 0x2ec25adcacf0b8600b43ac875703822d6c5d8c5fb125216925adc9770b8600b45ad933701de2b0c0728c8496b7170c01693370c52170c4bb802d0c16179c3338b5a93d7140c27a849309fa12e47008d7f1bb227ac0774b5f805a1d5c3a993cb24de1b125adc62d005a360c6ee8dfd1c1600cc2d99327106a471c95d82511c124f2c66a49778b8625dc4558455159f170c316802d062e0c349bd920f1597096c5674977959625dc6244acb8b862656016850709fa0f249bd9633087d25de2e1802d09fa13d42818c310b6625dc62889950c1617a42498c41097231544f5c4790e2e12946044995932a5bb462a499598a230c42e1862d0eb21d5c27e84f50a0607043688493188212e423c84a517ee281c2fd85a492ef30c42e1862d005a1d5c3a993cb183e49bc62086c50e261ccc62a84a5236d22ae3ac87530c8118b63168397115643ac5dd441b805a141c27a841d1586106a455c977115600b402781272ba925de4558397005a1844316802d12ee1f945dd497789ea140c69a48ab915618b450f48ab8c5a086e10d83ab1f45086e10d8c3490075b8c61a839d186118b601680450c5a57543f288032d6e367a401c02d0c5a1f9402295d510065adc6bd4803873a20aa316c62d00da13f400f87590a0e1d5c0e088031156367c2e189950b4922ae316806f19da01c469782772d5e25dc2fb9232900718b413b806f00e222ac1d389771a6e33cc44482a5100525de1cb84f50a065adcb6490eb24322b2a455c62d00da13f40378071005a141c4558977132b179c21f4977861a0c5c12c817919ea34e4186831312ee355a455c62d003e1d643ab81c1193616942e18d7b10570e6c6e9462d805a01141c8c39701150e3e6cd8dd3074648c2149c293071e366c1cc8db4871f0eb41cd8d94852735ac6b783a11aed07be1538ae280cb22ac125402d852600b46ca81ef0422367c03287590ea60394639866f1b4617242098640870b19bc6de42938ce600b40f782111b3d01960168065186908362529242805b019401681ef04223114149820d185a31043938385113249042eb87590ea619bc62485c90c822d741f38c3123624d4a1c2d2971cc2169c5ae8c30852707bc1088065005a311410dc3a7188100b60f78211043627ac0f78211043608346ab805f0526326c2f88df5070a20ec3e6807d005a31ec6e987b308e203ac8b2840d1b710e161498c9b0ba64caa149c05f043607bc1088d7b006601f43e292410f8e471c1498dd31bf64c9c6f98df50e6237e2149c05f0f8a4904149933b1be90a4e02f8219093e4b5210dc1ef0eb21d5c2eb83ab04360d4c2e78c9b24a617c4149902b070a1c9c38e8de2870b1d643a992eb0ce619a46e083911bf90a4e0f7821b0eb21d5c2e7835324a608343348d5c8437086c149838518c616b401988c30ce61c4c4ca8e10870b16b4019805f0eae1d4c2e692c311861f1c38991c70d8a11c45d84293843636141d585d700be42e441d87cd00fa0394337802f18de35fc6608293051509063ab87550be20b14388421b8756175c02f81ef041a086c63a8d4a843707bc10683ab0bae017c63192e5043508663ab87550431086e2eb8fff1aa908662f8870683df01945ad81ef185208646958d2f18c634da10cc1ef1a5e07bc5ad953703de08645ad8065185234dc1d58c9b0ba60c5c186821b005a00bc6338cbb081a308c6a088a511324904a699327268a127c6a28ce10bda0aec12d838f1959086e0f7821916b60194614805304361d5c27a87530a06039406f8c67192e103493d92c122ca4f7c12084971a7a3e842d48b5e83df0864178806516b617641c2882b1132223c0f782a1248231045da8c3486c718b41b14bb58eaa01ac1d392ff24b63afc62a482b80ca0e145ad882b1862173c5aec7590ea619cc3378c3907223122415c065070a2d6c4158e61186920ae38989e118b10e165ad8b5d10560eac02e838490572d74447889910120b3c40291c716b608645da882b1a7e454c02e931325864ce66c287211aed4c4e7248fa3877e366a69fc7570ea60a3c2e686cd1f4211c439f8d8f176316b41db931290571d5c3a9882b1a7e2ec2415c7570ea620ac69fc28f1f421cfc6d8482b8bb2309c6238da91b360e5c4154c278cde368a5dac6731b292ec62d58da896bb309c5adcb5b0432086c69f4b5b8432086c0328a1f988a367c4f5c3a91ba508660328219045126663ab87550e0e1c2424f82a125c508665ad96b309fa0c341898503043217f42f485ff0bce0b244cc84b90eaa27844f58a1f176a2ec4519c6d51c25287e3aa8bc924e6384a4f5c75517662ff45fd86e11c2527863a989a18eaa1e7a4ccc313061a0b2427e8503133236ac25c8b5c93330ea41d28de9132b1d4c3aa879d131f15dc6da42198382170c5ad96b3043201943ac8757193616944c78d6b00662eec3ab8755132a4d4439b8db0932b34bc6d5931710120b3c99c498f89fa0c343aa83130a063e8c1cf96e705925ba44ca860713d6263c37084b913c12656189830d05921d544cc8755132a2684519871f1a6d268627e85030dc21b5c25c8a1e932b0c4c18682c909fa1d5428184b91329266615389a113321b5497156e99e1e3512b73cfa3073e13d428196e70e6e1ccc303849313b637a423c8e10adcf1d5c3aa93518e0e055c38452e3a6a2496a7d1c7570eaa))) (q (ReplayFast.packedGroup 6 0x179c2f48b050cca18ac70586d30f550a3612885c3041a079c0818009083618b401681c1051a49bc3ab87530d8a1b3438987330e8209dc6da8dcd1aa611ec3d9428d82061d643ab84f50ea6140c24d8dc50f8a11fc40e8631161d094610681e70206002420d802d09ea1d4c28182510b9a126c146866d1b8a11fc347428d9b7237cc1f8847f1601094610685b303ce00f4004841b069a18b401687590eae1d4c3aa81c104a236e41f88b07126224bc58483670c56169441486650ba6223c6f887ab24a617b469c8df50dba4c1a128c66f041b002420d87590ea60834a9e8dbc841b079c0818009083618b401687590eae070493782510b9a2d7c146847b15ee24d4106428d8eb21d4c3208dd884a3079c081926f001218b401682510bea0f2c57b847b08fe377a128c1e7020649bc004841b0c5a00b4128882708fe2bdc1e5836305190946081802d060a13d405183f303322c0451f847f021a3804b338df315aa4a142bf41e7805a13d428181e72796124c12848398ce637b2413c02d1c022b0c641481d960e24c458085a50d2217ec58247c595ee11e46da425184a2079c004841b06c636f401693cb1b8a1d4c6da84790d1f2c3c3188b0086c71d643a9953c84a300b40f393cb0012106c3ac875306c60fc412885c30c820a362e1862d005a1d643ab81c11c020a342d285eb1e1e34f2146c93508f23762128c3f307e200b49e5862d04a20a3457b835f06c205cc3478c6b190631ec60c872300be4624730468f805a4f2c5618d5b1bda3804624872311850a3600483ca84a300b49e580090c5a1d4c4f5828d0b920944700436383ce002420d802d06c62c022bfcd5f005a24c43ac8757061a0c4c0e085c30b4a17ac2f482c91a82383c1538ade86c700b4004841b0ea62c1c28c8755161224c43168af50eb21d5c27e830d0626140c0e083cb0b864efc2d285eb0bf617a41648b0509722b7c3488b03066e234a0f3c009083618b40168cc706c62bd493781e71602332c1e684792432335a1b1c02d07e20fcc6698ac318bd0b663378cd283cf332c65e80090c5a00b418287530626070493781e70b9a170cac38cd704a30f2c5ad41e78eb21d5c27e850303ce12e466c84a50e3e24dc57c8b13041b5a842d241e7841a129c0f38cb30bca478465d420da4de1d643ab84fd0a06083425d91e11976094492d8ccf1072227c9ed42518eb21d5c2f485a5133224d4399847919ad083649b8af90b4a17a41e541e78eae1d5424f84a71966478465d806b21724d6c41c82a1113e1c449ed85e9199d0026316802d12ee09442eb800927962d7c38981e7246a406444c9241268a32cc1068cd923c2455465d420d8bae08320f3c0090b9a1d5c3a98977005a4f2c93786cd051e09442eb862d0eb213f428181c11982352c0f384bb19d201a42539345116e24dc41b8d2b0b4a4a8c2f884170552361a0f3c0090b9a25dc01693cb038218b42bf8cc102da0f3c618805f263e1f149208bb1264e361a004c2510bae25dc2bf862d005a1d5c27a87530eaa140c0e0849322a6002499c8d850bf2226444e9241103a4d1467481e708fa33040b483cf18622d6c99394d304ee0a346c3849f1a962ec416c85892569079e6c2850309ea124c316802d060a0c4c57b83cf02d233040b88c091a9500264bb850309ea124c12885d70afe18b40168c630012079c57b83cf02ee0d8c452872111324064920934502e232ca1b1c5d719ae209c4149241268a05c467d41e788f211ec628817719ad0026128897718c6175c316800908f211ec6af8c5119ae1c9c0b4923519f622649209344801309448a989770a0613d424985d70afe18b401683050ea60c4c57b8933161e0f3c022800902d20a640f38ad70b920d8c6af91e319ad0d8e2eb834d114a1c84347889b113240643d591c706c6334a004c5d709fa140c25d8b0b094e33943938009206109464bb857f0c5a00b427e84f50a0635ec5da84931be611e457b83cf04a2302c0b484bb19ea129c5854c0b9aae37cc1828313199e302614c827f15ad2ed62bf8d7b12ee18b401693cb16be49bc667847b15ee2ed41e74b5f8b9a2d7a5fbc5cd27960a3c93786cc976b1c4c6bd8ccf08f605b467a84a71eb215ec8db47b3894a46d43d9482d82e6333a128c4790b6e18b427e87530a0605dc6678251105a1f4c8f78171097633d4253935f26961a4c6054bb1a4821d643ab892d0b4a17c48aa8d2a85731d5c3aa85f105721c225adcafd15ee1a645694b119aae1b4427e830d0626140c67a84c3059612bc1548ae092ef25dc586c7530eaa15dc3d14a13859248f24bbc9770afe37e47068a130cde381a567c17118b1284e0168ac31912036c2178cae93d7013c9de49778afe19a46e9493b93de18c4509457f959e25dc2e1862d005a1d643ab84fd061a13d43aa83130a0607045ad86d109722ec45af84930afe35dc6ef89eb19964efc6aa8719162e2c4c49d86e10b4a2b8c2f582c893d7178402f875508fe37bc414924107262c4436a8b0c8aff2b3c5ad8977176213f428186d1097218b401684a5264e20d441b91c723de27ac2bf87171bf64d246a593bf198115fe016897716b613f456785030da212e45d885c316be12944f59327106a471c3168d851abe15fc9df847b19ad27ae38f8b128aff00cc2bf836513d60f9c4554bb18b8600b43ac87570382) (q (ReplayFast.packedGroup 6 0x26a43e28455126e2bd424d852103121d6c1a98ad711061f8c8b9893d230245f429b89ef08fa13aa56bc3570aca14ec29e89f30426281249bc027003e005c0128b9713e9247e05393ec922714ac60948d386a620463038089079d13ae6bb8d73231911de1aa83530a7228fc29084ef08ee1594441917314a218a43f18cb50146108c49e8af513dd11de51f87c506a60d5c4be95ff1416234c6094091893628fc3e289a906a60d5c86c90bf012243341e5873721ae12941f7d29f1435024651f8353217e35b46b7849b0f8a26a4290818902fa1d6c3a684eb0aca2204441917116921f8c8b99181196a45f452880a30c52107c49e8537231a154c2a684770aaa244c42383ef01221864408890b140a20d4562902d28e9244e23084ab121e35f450b447793e6281c1f78477108d13ae1ab85390a7e14ec29e84eb1226084c48f44eb86aa10dc0d38353079653143038936893728fc24d87c506a643643ad87a68937126c51f87c5144e26a42908cb50fce1f8c42788830aca13ac1fd845513fb159429c8ad713f92bd619185211d564a3c31884eb1049126e0518af5014e126a57ac9a90eb616742c78c68893726a422a8a3f0f8a289c24d84ef0a4206243ad83530a6e27f456b893d11052b5e1ab8565282a14fc4f9962b1215126e1aa8353084627f424d810328a646044f787eb11a245f43458c1289370d4c1ab849b119e21442b384d3092a27ba24dc32306a60d5c8be94050d16126c4f747c595ae15dc2b987c495af0d4c86c8d6f1ada27aa513ca270a421d6c2c785a106a625f408d95ff10f21b1c50588cf09321f04081918095ab213c1fc489d88b6227251fca3f13512b0e505876313f128fe220835307960f342cb858f147e265244ec525113928fe22083530796181c2298a3f113a14944be95ff0ec6282a51fcb97126125f608d897c93d715bc2ba918c932b0224305497786461f8c8b99531196924f63f19173267a4602499c3f307e23292497d1a314a124b63f19173230211fc8be48a586a60d5c29188a511a71254461c68b0206537a452c35306ae5b2a44ec35506a652ec20e8629104f028c65247fb88f211eca6f47c586a6362c6c7856d23191d8e1aa835306ae14ac249957d083a1a2c31480a30ec51b761a983bb075242fa369c47f06d518b62da87fa8b5b16242c986448b570e5c2de85e9006e18222bfc5b9007e496472c43638832308c0cc428f8d825a9a128c495285e125a106c72315b107be391913683235ab40c840658c3e57d4320402d807e0da2004c7570eb218b400483530b9e326c0f780651b6a00b46a9820d1b72094492996cc84a334cc6ca8f150cd237342f68dc0805b0d8c0f780651b6a00b400487e504ee326c2e7862d051e27ac6e28cc708fa08346dc85ab2d9a17bc2f68d952d5609446e6420d80ca0834004436383de01946da8009193600b43f2857f1aa60a3c6e287210e2e0d8a2bfc71f0e4e0d8e6e685e91b71019601680090b9e37ac18b830500ca1d4c00485cf0afe1d5c41387130d8a1b4c01687e5051e326c1e1836d0dba0d8c2d646dd80120f0c41387130f8a1b4c3a987550f3a1b72413c02d00121f942bf85cf00a6209c8fe48298de612e2413c6bb15dd20762538d0080cb311c03247c5805a00243f2857f20521aec22b83630f8a1d4c58a8b050c6215dc70347c5805a00243f2857f051e1b4c22b91f706c60f0c64d85ad0aee1b722d6cd5b1aae16b4b6d47419aca1b763938df88da700b40048deb0da600b42bf93cb1996002464d85d30c5a47dc1e28c411b3600bc96e46d3862e0c14206840b049515fe01680090afe173c4f584f50a06125c02991fc8aff00242bf80530b9e47f2347d34519c916b62f686631ab915fe01680090fca0c1418993b088374da4b6d8de286cf368c25280ee83df19cc0f742518cf24bfc93286a083df09443388009005a0d9c1e381ee86cf002464d802d0fca18b4875841b06ce049c2388277060a0c4c14c86bb0c22355c6678dd31e1e34e42f88df50e3e1eca20dc00921d647dc128802d0b9e140c90c89eb242d0d9e6cf85e70cd6369a128c0091936173c0758b5d0cd631142f38c4c841b094464d403989761c2a004c0090072110420d867106c6368a0f7cded158603a463d40398afe083401c80090c5a00b46b58d9f069616cc2e181ef277e0d9c6628da91bde20a42d68bb71b6116b62e985e70bd217ac6d38dab1a5e185c33c81bb0f5507be004802d061a0c4c6a78d9b0b5a1a3c2f485eb0bf636ac69782c90e3e07ba347c0090b5a170c01c802d0eb21d5c3a981c10b4a24f43188455126116b62e1862d005a1d643ab81c10b5a24b42d245ad9a9e0c3418985e90bd636ac5098d2e8aff0834337803886cf00b43ab875317ed0a360b98cc4807300246b58da3051a367ca2f802d06ce30d45618c7300720a346cf85ad0c5a1d4c3aa836307ce31748e3889b01b632847848d2f2c66392422d87130f3a36c21b3c02d15860394639428d805a2b0c63985c9132a039461a420d801236520f3c6711bd9002610681e700120a32106c1e70012106c3ac87530b8608343208d7e851b35bc3398d7a84a3179cb33420d8012079c3388d6e83cf002420d834d0c5a00b43ac87570ea61d540e081e7007a08342d982510b860a341f88af5160e24c44978b0906ce169441485d30bf6) (ReplayFast.packedGroup 6 0xd4cb2c8e970c12001439b8e7d1d3e12bc0b38e4c800b0fbc1a98bbb12621b9474e88a51266281c1ad89f3000a154c8c685310a66288c01a88f6800b0fbc23a835b0f8a286c28788e30b1e165c1cb83532cb23a5c30485b70f72110473e8c3b187e0d24512853d006e489c74f8881110e178433c88470f7e001430d86190ce900164488587106a203c0028394926724c41a996591d2e163c2cb83970c120d5c2a68932914b163c2cb839712620d4cb2c8e970c1216741ab8913092613bc29686411d3224cc452493187de1f142ce858f06a60d5c1cd8931125e244c249852d0c82229474049318b1e165c1cb83ef07360ecc73f86091d0a0d4c1ab8931092613bc499c037097124c61f78479136924beb438a1b098e282a496d3bb05b5243e1ab929e914b27cc3188a228ff7244c22e43ef8b1e165c1cb83531ce239b41d38e730c121f1416d8037277639dc25283ef09a226f44da84bf02ce12621f7c35707dd084e2a982128f8b0d4c5dd87c508ee1fec1cd83a9185e15b244ec3b31cfd1fee3e2847706a62eec3fd8c330ad91fee3e2847706a62eeca74856c8f8b0d4c5dd86e50f7215b61aa83570ad91ee61a987b91ce239f41cc8e8a8f730d4c3fd8353219a0e7c87a46e586a653a461e46dd8c6203ba307c3570a7a0cdc2b28881169235643c088f70da24a722b8c53f066a476a2b5c3572d2d14de2a493b4806b22941498034856f0d541ab856b0ae2142a149c53706a60a4c30782b7088215dc49b839b1b5d0a4e29b8353052611042bb890f073636c2307c35506a60d5c4f587b90adb15cc2b6850a8a6f0d541a983570f8a11043dc85750ade0a4c15b850a89d70d4c275441fa2f24eda01ac8a5072e165c1a980350c1e107c3dc84770a6e15fc1d683b92186087c10e907d245a4eec863827d089a25f22bfc47706a642fc1d990f7043e0874843813d06a642fc1d990f70f720e5c2cb858f0c124eec389803721f643f413e86790afd14de452847706a61ee41cb85970b1e0e841cd83a7219e087c10e821720fe04f482b806b0a6e434c78893bb0e2600dc86a90d70cf206b4153880710ee1b9229bd3c3100a20043338a51119e1f04760918088ef1b741a98930883f229420f844f125e107c4998035113a2b0a20fc92f006a183c20f88a521ea0e7c745839d223a087409e803f043e424c10b83530f72289c389873d02da58d220fc3530ace220c3f19173125a14dc65a8a51014618a420f8476925f0d4c01a90cd06a643043078035114a0e8c1d283970b2e163c1a987b91ce2436c10f821d042e420491690590c121d8e1a987130e7a00dc87090e304fa0a9c786460f806a22941cb85970b1e0d4c3078763219a43041d1860d21b51d8e1cb85970b1e1d8c1cc83af0c1a44023b1c3970b2e163c87a839d0c1a4472307c035114a1d8c1cb816d02e6165c2c7860f075a0ecc1cd860d21ed183e1a987b9072e165c2c7892f217e3f2c1d384a7219e183c39e8037093212fcb438a1a925f0e5c2cb858f06a60e841dc860d21851d8e01a88a506a61d8c4978931926239b41d08e6e92630eb41cd8e7a925f3a2c49783991cf924be1a98e708ec700d4452835312721d8c44186dd0ace1fee1d883a521811b761da86dc8ec70d4c3f191730ec632d452880a30c52107c4984763914a0d4c4bb85370dba4332369c92f230116c61348325289100d62d891810fd623443fd803514160c8c013801f002e00943b1928f13e916c63fd803514160c8c013801f002e00942d8868b22fa233c3e08763192227d22d8c10306a6126201ac7fb08822294290835506a624f41f3894711061f8c8b99181196a45f45288103006a028c34585b10c52108cad784ef014a254c49a93c712f221e413f8a0f05e21b4c072895f86a6398c73446d384fe23841a4835302da5314b438a07210242241c586d30f6e20c24a3c8a50a42159c2b284d7099614e429e8763141e281c1098a16927b22941cb845c923f247ca58490b9106159a17dc1bd037e0bea3fdc8a5072e1174220889d09a2159c441917314a245f43f18cb523021fecaff81890eb606dc49e895f0eb60e5c22e81b7127a0d4c485817905de1e9c16d493d86a61054ad6816d0f460b6a485c62906a60e5c22e80a3294213bc345810312160a64192894692171d6c2cb801f06a60c1c13491df21ca06dc1a987a70f464164840890b085e1e1ca8290e3112639c2485c35328ee1e4c0d380371f9a4abc86d48df8a42209452847fbabfe110449687fb1106159c4be48a5893622940488a0b113b57fc4be4091935222744528091147e242c49e87fb11bd24f62b98575224d242e0488a3f12161fec48789370a92463249bcdb30aee3792487c98f1bd1242e4d4889d114a237e5cb89ee914b22943b1849b126d1d8e1a9835723a6230c489421386ae084a24dc091147e26a42908b970936237c2b385650ff614e429f853b121611543b1490b86ae243cb158a0691bf2e5c24d89a906a6220c3f19173196a2944051862926d914de3f19173196a0fdc528449b947e148424d89fd0aca14e456b449b81220d4c441892d08ef24f44f74091947e26a4191852102fa1d341a487c50122115449b8af511be126c29c85530a9a155423b8565189628144f9890b110218bc31596c50672131423086db0dbe52bc4238875018a208224dca3f0122)))) (q (q (ReplayFast.packedGroup 6 0x165c1cb86090e6e12ac013821d27760e2c2f2841100d607c4402880106a6107c1a485b30c2a3c5c804903b207a19e4153842f112e40e220fd0dd206e03bc850914d007e107c0d6441189560e440138005056e087410b821f0b2e0e5c9dd858f0c121cdc1c585e506a61d44402880108225b5c86e441189560e440138005056e087410b821f0b2e0e5c9dd858f0c121cdc1c585e50ea220144008353082216d40e68f9d2da24202208c4ab0722009c00282b7043a085c10f8597072e4eec2c786090e6e0e2c2f28751100e21dc3899009207640f4153816d25f50e2e389834906a641648268ffd20d641b483781b90b7600fc91d827d0cf217843fc87fd0f5622cc315869c856f0adc255802706a60e7433790dc856f0e2c7a3842d06a6009c8a083970c3225343339143229210ac15b918d08221172216c0db1ddd0e2e1c5842d085e450a216c38b004e199c8a0440f8e6203021c5c4ab073a0d4c1c5842f21bd0e2e013835309560e7433190dc804f0e5c31482a3004e104c2b640278d42103c31482a306aa0d5c371850b004e10ac77980db085a3d22013c3550d42103c1ab862905461b94371850b09d615242a6842d0aaa009c77780db1e8d0dae0b68004804f005c1cb80050c962fd412e80270c7e2502013c391000a087c00b839717ea087400f83e7095616742c780270b420d4c1ab86430f7216ac122830f255a05940b991d3052a1b344b58f03071600fc2dd86150ff21ffc447882f27860dac7b2847f20d91ee619581b68dc716742c78753060a0c5c00482450c8513ae1a98ed709d6036c37146e58d42103c255839d09d60d4c334842b21bd1b8e2168f348d4318a415183970ad918661a996b71ba515b62c788ab0ad912ae00283910c32417410b910106a643041d790f5072e12aa30cc619072200141cb81792112406c0f582230d42442a2b6c56d08b91a862c785970c121c4c1a990c1007e4eec39b910722120a9c89b4619872e00141a990c10722087488083af21ea12ae6cd8d970ada1174334866f220a440c215840f23190fbe1a9922d02790e4600b801f072200120c8c191219a0e7488e419187460e6486d4005872e165c2c78353000a1a6c306819106a6001434d83970b2e163c30487130d421b8c30c93bb0e6e12ac3bd86e504220fbc3dc827d220e0e7c87047b9832200141a996c320350fbe1a980050d36163c2cb83970c121864255879507de274223ad619119d0fbe23a8353000a1a6c2c78597072e182438986a10dc618649dd873709561dec37283ef088206443ca82110f7200d44b9811f11e11ee61a984990536159c4419173136a25cc6ff89d08dcb064400283530f724424883905d0cf24c5c15385e30dc91ee61cf90e321c241642f08679262e0a9c372d1af100d12ae1a980050d36165c1cb861927760fbc3e287fb06a6001434d858f0b2e0e5c30486190e6e4eec35086e308ea1c4c0c894e90f8a2eec00f80170f461d6c3dc84ab073e442488386790f7e406c9cf905d054e262a255c19106a6001434d94e907de11045dd801f002e430487190e10cf21efc80a939f0dca416413f82a7112a264c29d84ab0a1e489c9b084828f7f00c49db85b904fa1ff4459869c8f730d4c002869b0b1e165c1cb86090c321cdc9dd86a10dc61c4c0c894e917760a843dc90e10f7e3dcc80a47bf86a643842c785970c121c4c00f8017273e0b34372827f02ce3de23dcc2a106a6001434d858f0b2e0e5c30486190e6e4eec35086e30e260644a748bbb003e005c019839f2212441c89b901b273e0b3482e889302ce3df2372d0e311764162371c191000a0d4c844839f210111d63e289c283230d4c002869b0f8a0e5c2ce85970b1e0ea41da86090c1a1c4c3508e6505b600dc9dd90c9218e1b8c487892f08ea244c320819121891b8e33c83b507520d4c26584d1112a41541089011006216e49db827d2a5d1a861a980050d360e5c2c785970c121d0c16d469bacaa0ea41df83b5218518661a982da8b6f153c285447787360e9c73944758d6618621f7c4770f71074e01f81d2800b0e5c2cb8353000a0fbcb2c892d1d2d0fbe1a980050b2e0e5c1f7839b076624b473f419193f218c4515400587de1f142ce858f000a127c0c8839b099624bc489861913f2190451586311d01064600283970b2e163c00f83532cb23a5c30484750b6e0a840c8891305b600dc3a1895f1d3e1b841538a171cbe4ba48ef41918b6e11d41cb858f0b2e0d4cb2c8e970c1a18243dc8441000a0fbc3e281910c320b6c39b87951d3e1b8450b41918b3a163c3208e99127616742c7864106ae0d4c249852f0a1a12640818e990d36280451588fb07ee14ec4ad8cb913060c7c0c8469b9d3218c401a88f48b6f11d42ce858f0b6e264c4898619132219044ce86311d3116de2c78597072e0d4cb2c8e970c1200dc2c78597072e0d4cb2c8e970c1218341738e6908ea1c4c1f78e9d0b6e001473e838b07123a7c33c869b0ef61b8c45a88bd1162202c35081ad04fa397c1088e548d37163c2cb839706a6596474b86090c1a0b9c3a28e7d000a3a7c74e867908ea1c4c1f785b707121ee437287c517761efc48988e1142e1e8c1a4835506ae1d6c298869b0a1622bc21587ab0c9a3a6a3dfc3970f721f1422e461986a60d5c756447586a60b6c74e83ef08fe390c1cb858f0b2e) (q (ReplayFast.packedGroup 6 0x306c0974357800a1bec9c4435386a60d5c77183f11dad0d5e1fa83f721990d4e88f8ef107e6437216bc11f289107c61709182832b1ad4a4e409185d22a1a00fc33d029e005e17093ac800b0b5c00b81b112060d4c1ab89c9003e275c002948b1369007e00b8181003e14bc2b6401f8122270c00b81b1003e1d544e481810b1e16841a989b50a1e1d8c44191730aa60fbc30c918d13a21b143d389b1032a1a4492290f107ee3c02002c3390122270c287800509a652bca568cf7018604cc36886d50e45005e0f88753012206dc0c180172a9d1c8e9b389bc8e3b1e9443d471988a6159a38ac54b0f150ac613382b08c1f14f46ce45e1a26619a489445b38012345468484791a3d095618b82548b3b043475c4597866e40ca1aace7906aa3a2229bd19f28e910ae215853722c61c6485745378e2a1c8c85e442ba17645ac38e916086ab0e7475142b78a7e158212ac009048d0646194945c806b200c8fd40058c9616742cb800501220d540c885370cc210ac01a8753012206dc0c185b2806b11044e18255056e11540db85e1006a183ca6688ea8a6f02440c88537036d00d601a85e108820954500853d2066159417a8767a652220a3b1c5670aca134c29f891684ab095451b419183020d5421585b301220d543b1842b07de00142ce87670b1e1904182831700121e8c70389d1048e06423c2c009062e0c14123476788aa186418283170012252c05b82448ec71d540c08355085616ce00b918c86ab16742cb83550ece198429bc0170b650d5616b83530ec6192c04889c3000a241c29f835511022d24a3a896686ab001404889c306aa0d4c6d089d9034a143428a850f083a23cc4ed81930a6d1d9e1aa855501aa10da3b1c3cd0b2e163c1a9899507951b96173948c803f110400f4025ad5a565200fc553003e0d5401288c9086911fe174847e8dc71584350c84f110d1a7619691c88b67060c2d94663868a098230cc1810a6646322f0c5150a2223d22dac009273916ce3aa95768b571a548c5457fab2a216c242456d8eaa4d322b5c12116f914de1a983572a3113ae1978198895714c491f449b8d6a0ca414c447f84d20cfcac0442d8f4a051220fc26705aa1b649f844118aa258aa1f7c753030214d48c6438b99923c4a1b5c2ed03aa0a6a0cfc0c3033d0b5e00289a911a624a2109c88322e637fa0d2c4530ac9065e35d9268802f005c4e4819713a214d40d288f0802f0b5c04889c3032e274429889b1088e14d4478852d136a143400b8353004a084c4de853b0abe220c3f1836b0ece02ec09480a71dae11fc77a436b8a1a02444e182d7032e274429889b1088e14ec2af88810a5a26d4230853511e205f400b8353004a379c872884707da02ec77b421385ae02444e1819713a214c44d884470a1a13bc1ab8213097215ac4eb86d1131614f419b8781242a157a16bc0911386065c4e885311362111c29689b50a1a13bc1ab84d3098a27244de962b097615ac48181330ae2262a0cbc09113860d4c1ab836b032e0e2c4de84c505ad0e2e04884ef13860dac0cb838b139226c4318859d0b1e1d6c320835306ae084c25c856b0f46275c368898b21da14f419b878111ae45cc9228a5108f223c429789b48717270c1a9835709a60b5e4da948b05ad065e1c5809113861d6c3a6850d0b3a163c1a989b10c8218c486e8dd522a21e8c3d38213137a14ec2af8881110645cc9228a5111e214bc4da846108fe211c7c883ed032e3bc21c5c0911386111c4d8836b8a660b5e01a88f0834b02444e180050936274429689b509a614c44d88189002e0d4c01280bb0892029c2b38ef71dae220c3b387e31dea11fc094409185ae11642a481a50af214a429380050122274212ac03511f9024604888f0834b0b5c22c8353079a0dac2cb858f034a1e6c4ca41a585ae116429b854906aa10dc2cb859d0716198412a80d50c96030c1a983cd06d6163c0da89950e6e1d0c0b6890f059a0fbc01a891b146e288c0d2899c87df23f447288f7034a23aa1c8c5270a961e5c2bc438b86d6165c2c783530f3218243c2860a86d70d4c16b834988b20f2a16bc00513510ade4f3803511e50a4e366874a832318c44a740278a8e12ea002c293004e0adc4978191000a0e5c1a9835702e6474c22e42b786ae0dacb3d41f191e200d44e84191804e07c40c8839b07660eb487b41f1804e07c41c883ad073615fa0f8c39106a607c4002821d042e087c1f7905520fa0adc1a9816d02e63f249d18f74856f0d4c0f88005043e085c82a821d07de0d4c2bd907d02da05cc7e48f75054a00ec13d886d05ad07c6013800506a60e841c8821720ae17940138353074200141c8821f2dba085c82b816d02e63f2c7618f7683230d4c0c890c3077242fa0c8c3a70742433a013c4ab06a6009c0c883970b2e163c3048353000a0e4425580270322085c15b9059043e07c410e83ef0ec6439215bc4ab004e00141c883530322085c1cc9063043e07c410e83ef0c2a1fe4447888902da3f6a0f8d0810732424a013c0270722001415b821d207e12ac0f8806b004e0d4c87286151f3a1fe47a5888f2786315a0f8c027000a0e4415b821720e1009e15b858f0b2e0e5c304873727760e44002821f042e087401384ab06a60e2c2f2806b083e07c440288010692405484090e10b6a5b621a4c391000a0adc10b821f0b1e) (ReplayFast.packedGroup 6 0xaaa162c753134205aa15dcd551a960ed46164177800a00243ac8757060a0c4c14b96510e7a05dc2d285eb044218420bbc5992cfd044e01a817102d600243ab8305061a1d4c189816d02e60a5415d804117ea0b1c0bb811309860aa639e91b28227140c27e84bd00120c4c1828295058a0aa40898d9b19e634dc9b88de2855333946938d6326e2353a089c30d06260b1c1548ced19c233fc035811285530aa46a28dab0bca3b0a154c2a909522dea162ccbd199632ec6598cd900ce044a15dc009062605c4182829502d61d6418b850709ea1d4c3aa8503048a0e1415d82c51b8612541b385bf09862c7c591835b1aee361423e8cc08987002426143678ea61d641c283668987130c6828d1f04fe32da1b3c7530eae00241898305052a140c27a84950d9a0d9c2d984c3163e2ca41ad86311afd130e924827d050632f21b3c0050eb21d5c27e87530a0625445a885a50c6217a425d8dd906ce2d3a1c2c5bd0c850b1627a850309fa141c8df8317060a0024122831302e20a540b587530eaa0aec6e18b4b1642293c24a95ff168d0aee21184210b82011c9a1857718ca125a15ccbff14fa2e54aff8bf8855717f468841e78012348413d8cd882ef1cdc3dc41138e3e4b8201ac17102d6002418283131aae00d40f395fb044601c415582b9052a00140048d19199e00ec18b83050626140c0b6808319ea04046e980f1005205dc63d82451d822c7c3fe80e90fa636e4089857709a22c920bbc08d1ba6333c0048d190372025c65480611e3e35ec0bb840d01c636e215cc17300690aae01a80091a320ae46ab41e7806a002468c8d57055635ec15d81e705722b4a0f3c1e700690aae0048d57060a0c4c162969105550b160048d1904fa09ec6f9937d199d0aee4158d9e857309ec41641e780120c141899542806b002468c8d57060a0c4c11581e7052e37cc13e8ad3006a0aae1538aba83cf002468c8c450456355c6cf8a1f00be24ac15581e71af61f2c66782b91bea059c58842b9800a002468c80310eb21d5c2f885a50b8a18b46f642ab9aae0c5c1868d390df637d439889990bda2b2a0f3c0050386002468c8d570eb21d5c182875306264df42e58295199e169436386cd04f617c438984711bea1ecc6e9417182d62c340b8417789ea140c9c2417182e205dc15582b903ce36e215cc2ab0ce60e12155c2a70eb21d4c2e38642854f002418b8305048a409c12a417782e205dc6dc817901d631120bbc1770ce635bc0bc8c39076e002409e803f0eb21d4c49f887d07ce1ffc320882f0b8a37146fd8db482ef05c40bb866f0ce236e20bbc8391b7905c60b5874313c105ae0b58df91b620a9c27e850302e20aac39d82b9097237a40bb83a9159d0aae0b8816b1bf236c41538de907524b5c62c41779a02384c186831307521eac62c8d4705a2087c1558ae082e305ac6fc8db1054e1d540b8849f057205dc6a3821504322bfc5198afa85731cec70984a51bd105de7878db082e305ac6fc8db1054e0aec0b88e0d0bba05dc41d880b057210946a342b989fa140c90684ba82ef496c1c98d4700d248346804171800a0aec0b58df91b620a9c0048d230eb21d5c27e87530a06179c0b8892b15fa4acc2d28e110b4e17046c78c7719b60b1441a925b1a8e48340bb84c32da60ae2162c03f238e2004016869903a10aee0b58df91b620a9c57c8171842a351c2f2806b1c0905ae6d880091a4616bc6f483a702d6384c252871b071905ae6d88de9074e0a9c3aa816b0572351c0b8870b05420aec40e92e282e336c46f483a70012348c15384fd0a06127c25d925b02e20b140188c5882d70e9c2eb80091a4616bc38987350bf2384444d889910024904535934519b605ac68042c58012348c41a880110f90a9e1538df9058a1d043b18c590012348c6308db0854f0b143a08d650012348c3b18c59060a0c4c6f487bf054e384414b874504fa2e4c1d48db0854f00143df8e130ec631646f480091a4600c43ac87570b7e0a9c2d285eb1b62239c6a342a78f7e384c3b18c591aca37a416287410012348c0e18d47054e22ec4c6827b076a336c9be8d8e8f7f00141628d650012348c3ac8757060a0c4c2f487b92d721ccc01b85a51c220a5c13e89748e83359438987410f72384c38f8de88e831d046f442c59b6200143df81c30ec635940048d230eb20c5c3ab830506260b146fc85eb0b4a16fc2e085bd2ca23844b72824704fa2c7a162c7bf0012348c3b18c590eae13f418687550626140c16282cb18c21c4c46242c58012348c3b18c590f7e0b14b708c608f7f0a840048d230ec631646a38db1260e202416791671bd11ee63ab87552ab11d8e3b18d47000a070c6f48009060a1d6418b875709fa1d542818db10f561ee43df84b90be2478446285a5042e1d2c2e2824716691efe6f48db10f561ee46b282411c261c7c2528bfb29c22be23dccdb11bd235940048d23060a13f418985031a0212ec253817319b60a5413d8b8e8f5700140e187590eae0e9c1cd8df91b1e17ac2e085a48ec737a46b2816d1a0236c444488b7100a20040048d2307420e9c1cd8dcf1bf2363c9e2892319124bf470347238b121c1a37dc30d06261b445094619800a092c123809723cd1686002833b045e09a480994e3030e567435180292c5257622c7c30f06020a522b6c6110bd25b4c30643ef800a))) (q (ReplayFast.packedGroup 6 0x1bfc37c81e6916f155436448b587b60cbc29a863f232602dc98a8d49237122ce31f92f4916314f428787bb1bfd227e37786a5112a227a457c4c508c215849b08484915708bc05580cd28e5229635083f8913f153c3c5489b88b24d0244cc7e322e646048c2875e912f152c293878f03d61e422bfc51b021a15fa44ac6590ca6079a449c5e90d0a079a43ec085010200a227bc77509de13dc3c79199058921de966929e90db168c39d93ce800b025c02480049073164c17182690b2a1624158482f865a581ca1891c90c6a079a0f5c5ed2392187c0f5482d8de23542415c22f1a0646a240ec5e7203d203e2878562811f46040478cb4900f15143e548038fc2231c3e947fb86e202cc20e47d3996a2944051862919551f2e19c917116922b143c187c98186192c6a6470d8e1a4bbc38347c5809a10641c380f58b961de2002c00501e91efe0028d288f670014af747ab800a4ee23cec0052c951dde0028d2c8ec70014a814743800a58ba3a0c005299d1c6e00294ea8e030014b0946a7800a1a9a37dc00526b9056600281588d1f0014a7945f9800a2e622eac0050eed16ce00295988b5f00149c445a5800a5712283c00529c913f60028c9489cf0014ab644dd800a53ea20dc005269d0e3e0029274871b0014a8f4385800a52421b3c00527150c3600294f485b3001438042cf800a330a162c00518f10aee0028c808563001492742a9800a36fa153c0052415056e002815a851b00148ec4255800a52e2120c00524c5086e00284e683d7001490d41e7800a1692014c005005100d602d80f10f9200d20bbc5130a7a33dc2b182f51c3905c602493c082d7118428c94588073011c1c0403580624cd2016c00502d600b410d8039038600d42fa817100121d64283875709fa13d428182bb02ee34342eb81e703d609dc12085f10b4a222c2d384c3252e2264920934529a633740b48c248483140c283800909fa13d468681e70eae1d4c25c8bfb0e8e172c36684711e3213720f5c03902d605dc2818507001213f427a8d0d03ce05c401a82bb005a086c2fa8305062607ac36884b917f62e3cb47874683d7001401c816b02ee140c283800909fa13d468681e7006a05c415d821b03861d643ab8d210be216942d3838c83cf002424f84a5094e34841208cdc82ef00140b8803500720aec016821b038600243ac8757060a13f43aa83130a0616bc0bb85cb26fa169414a85d30be217e425c889b1002079c5698b95171e07440fe803b16f21b8466c41e7800a00d42d7817100720aec10d87570eb2070c01681770b9616949be85f102d6079c0f584a5071907ae6a7827b1989079e0f38d6282ef001401a85af02e200e415d816b005a086c0e181eb0bea00243ac8757060a13f43aa83130a060a5c12a85c70b4a174c2f885f909721d1c44c8bfb15f62ff45c992410a8207f40bb93451766129419b82b084ab05c401a85af00720aec0b5821b04aa05dc26185d7252e226444f9241059e4d14146816719c90a3613e916719f605a4628425580120c4c1828171052e086c12a8b1e82d700b410d8039006a05c40048d151aaa16bc6cd82bb252e226c400923719964df415481cc805b086c01c803502e200b46bb80091a2a16bc6cd82bb051900b610d8039006a05c40b582a70b5e0aec0168d4b1ad6175c94b889b1132227c4009241059e48dc9a29167198233a40b48c30805b0aec0168d4f0bae16bc6319297203230b444c8cbd02d2490434742bb8eae13f43aa85030e26231420d402d8b5e1d5c27e87550a061c9c77d802d058a318c6d496df05750b162d78c35051b4a5cb6f889a805b00b414642bb913617546d5873111890a36649828c805b324c77d87270b5e1d5c3a990a7252e09dc44d91c7005a11c40b98cd70d9a171416c42a78012141c27e84f50a06342468685d7001234143938c63203230940b98cb6843700d4b5b8035043617d46cd89df0cde0e3a10dc3bf074e0ee461a8d951246309a01cc0350072086c01a85f502e2002401c822715c9044e2ec92ca807300d42fa817102d6002411182bb054e2b04186831302da0b1c00485f5044613f428182c5007212ec1898047061a0b1c3ab84f50eaa140c388858902250b162fa84fd0ea61d54281841b097a0b143a3879d15c62c5c58986730dc215dc6e642c58a0613f425e82a700120c14189937d052a5b243aa8abd15922b1c55d86e103cd0aee0b8830d062605ac01a816d058e00242fa8223057600e4b5b82c4807313f43aa85030e6200e2162c75515fe0c3418982c715ba13f428184bd19f22be215dc171061a0c4c01a816d058e00242fa8223060a13d43a98503052e124c15d8add16b6357c6a082a519f50aeeb5b803485571d5c27a87530a061b1c32485cb09290aa66aa827d1bbd05de6d4827d1a9d044e9bc9342806b00d408987530eae05ac0b88177055200243ac8317060a0b1415583670b8216f4123850309ea124c0048753070a0aec2d98d151a3e34241da8b5a8577140c27a84930ea6357c15d8b5a8b672b0455d827d1b0a0ed46ef4385801230b46128c4f18a10d9e3ab875905560d9c2cc860c86cf00143ab875905564dec2d28367054e0c5c18685eb04b61d5c3ac82ab15710d9e18b937b0ea600243ac8507060a13f45dd83670c82190c122841308690d9e18b8009060a30aa155c0052c76) (q (ReplayFast.packedGroup 6 0x5fc1a8834d069e005c517874d14d6265c543885f096612c409986d114fa13b43f581b511f252c48c08cb512da27ec08180a303e2116cae3897f2b2a283253eca7d145d2a1e517874d02fe287c53ec521036a23e2535c54310cf0d441a6813b0966219c3fb92de802f0d4400b8a4f8db20cd409d8d0a802f26242a1817f06a20d3400b874f0daa12c442f84e3143d005e2a1817f06a20d341a78a3f139e1d34421884510be233c25984b102661b4443c89d512e20cfc00b4a3f939e1484432c1b511dd138e27188652d3921ce28c834b06a20d3c3a6869127f621ca51dc551283d28de13482e32b0e0a9c9d641af870a06ba11dc23b017928ce51990e9073e4442519c3b70756432a515ca01144f470c05d4a258a3a183a511c54d2551287e1a783511085286e22b921e942f0ceca4444e389ca138c36a84b094270c8c62549dd8a56537c8be8103119e554c4ee4a0f8c66079a505c5270ef1281e5a38b21149e57fc5a549638bfa07543f48963197e08cc35481e68e1f149c50391c90ee20bf419485cb0e1e4f72503c40b2c6d28162b385650a7a14fc55b84d315652806288860e93fb1f9435d90ea93f3464c3d149f5860e466a4f9c5fd0bf62b9238ac7990e2927be2a4845726c927ae30f95b693cf01040da926a93bf018c0f649db8bd21cdc30449278b8a18840f340238046249a497c023125d19d60118674800b008c002487d804621f244ac023112922ee01188ba91eb008c47a41eb804607aa417c023105d227e011889e838b008c0e24839804620e22d0c0230b411866011861886af008c1ab47bf80461efa3d9c0230f651e76011879c8d07008c341474380461d0a3a0c0230e811c6e011871a8e03008c38046a780461a9a37dc0230df5056601181588d1f008c3474599804616622eac0230ba925ce01189728b67008c2d945af804616ba2d2c0230b49141e011850689fb008c27e44e78046139a26ec02309b9106e011841a871f008c1c7438580460e12186c02306190b6601182d8858b008c16242b180460ac2154c02305510a9e01182a682b7008c0ad428d80460a3212ac02304a9222e011888a8437008c10d41e78046079a014c0230051276699287748867008c30f85ed08661a0a4ebc47d134300ec4d049d38a2215c24e8d1d7036d27368b888029393144ca0b8dfe938b5004b4e49c3a2e22d24ad894411af926fe1a081c2937b07648e849b988c6153441449b583ee034c12e49b18a621de23c5d3ff040a1e2a4d6c79b258d08a61148045044516d603880450b9a16d24d4c0f100c21ea24d2c765165d16e6137947e806316e4018916704fa4f4a4d0c0f1168909c63758271059526762bc8175254d26662328584932b06042a78463260231b201bc745006e1d2a4c9c32f2cd126463388760931f0bbc24d47fb8a661fea475c33511d526360c1953488ef0ea423b42bd860e0af24c5c0091839261e00490a4930700249cf493f8a4624fa449c5231135017602e93c2838f071c449492d8a5a24b24bec523280d0a3e194828e92f314c4b4f42b58b7e0ad24bbc009208520b63cc882c92eb18dc9b949738be25022158c33b056125ae091965c92cf58dc60a45f98b7a4f5a2ccc33f0bf10ab62de82ac802b0054ada438d8b320e32186c2e30619258e2de954a92870baca8844dd867e1372497c54f2426238445d49278a9e22ec3c748ff84e21a22476c4632cf5232e3a988ca914f1e542844897a82a4854b4e4675a5d2197c47082d88b3f1acc1978121244a497424c902709d5065ea948deb032d16461378149251507163cb889683871d4caef41c1814e3292011c9631286070c00a81c50382008c4e685911056596c12482fd0656028c12c926b11da32d43f0865f01aa0f6c21989d3295623fa2c8c629004627342cf8591038607140e08641124e259c12282fd0656096c476864b173a294445388cf0f8232d407486750bea57ec11282f1011224bc4e24967814602dc65288ec926b0d0c18d492f8bee2692011c0230ea6250c196892f14764662497c92f0682258a497c3330046258c19d89bf004624d44a181b7125e114c4d689d311fe52944c385111b42555c2b896c5206622044dc81330da2192c8b881a301864d9a49ac943065a008c3a981c5038e28ec18d834312c524be19681c5038218fc05b824c81770c7c6484023836a0054011892f128624d405d492f838a0704497894292bf1314a56486f85d221ba4adc6ef12a7054425f4951814647aa49dc68b1275253ea3d857884c31e64130494d88c215fa481c2df1205252e14b88c30529251e8e0969a91d704ec4754941958a569ca3a480f89a6203a49fc5470af124f628985629277040cb5449399eaa3f9c1418fa6926f1d5461044eb8a6a13aa49ac63f065a596a3e9c7e322e61f4a499c45b0af124c63cd8d12925f0cb4122486f82ae21ba496c6b322ed24ae3cd8527268124a62a791d4924709ec9d5923692371e948e449178e6e182a489c70325d1243e17e82c6920f1b04859490383ea480247ece231c2a38dc0728eb491f7097c15d825891ef11dc73648f583ce179c1e548f38032003c05d48f18a9a2902475c4c92a99239e0cb91f72a51239613482e10531238e3a685191085238611b93ae91a714d408a8198919354ac21c81330c965422462c5bf239922f629d880e9177) (ReplayFast.packedGroup 6 0x216416089591222286429f887290b30f9c48f801706960d441a78a2d142a12042238ad510b125662e2889e907f159c41f8884928b14fc4cb47c9868a48aa259c8ef002e27043e489af0f9214ec25984490a2212c409086e306960d441a785611aea35c49c944b18a220d2c1a784b109d512ce25989690a7624f43a689af08920d441a781b10ac22404440817f108d12ce00b834b06a227fc51484490a761444259810302424c1450844b3802e28a4288853b08920d441a689450ac2220442e96170da2256419581990a5e06c450884b31231251600b8a290a2214ec224834b069e12c249ec0170a2614744fb491f802e247c504851713ed247e287851113d91f264a289690a76219c4cb87c90ad625623e4c7c910cf06c4480485f836224623e4c9690a760d2c1a8834d127a28442878867133612cc3e486d11302585c193811f11ca247c42f47c98a1e05fc29d834b06a20d3425986d12c2e1f2442f874f10aa28d424086f10d2a28ba259c17f09661d3c51a92e912dd12ce28784b2927b05fc29d893c932f05fc49ec34f06a21d342898843110624f24b4c0171381251e28c8ac0928b005c4e08947136615ac4a249478a1e14ec1a5835108a6157c441885509021a2c8c98944923f1a2cb1f44b38a7612ca43cc513128e21e2432c8650b0921ce1a58351069e36346c4939490cb119c1c7467592f219d2431c7a302891b8e19785350f8a13ac0288c23070e171c4c944ed878e4402271c047288512ce1a8834f272912c605186e307f511161a8834d2c2e471445e4017932e111425989d5067205fc27689bb0a821d3c2588017134e131c55c89c70f36273c28c8ac1123e1f2455d897102661b444c481f112c9111625989d5088a344c4d744b3896213b44dd8017134e131c43281b302fa146c480854315ea273c3a688730966271c09d882d131112c643289971366148c27189d509da26ec00b89a70962133c4e38799105a23e44c4844125be1fbc4268d13108a26ba258c4ed1376150c27189d506a20d3443184b10da224c6974896490c7005c4d384e313aa114442f8863109a2104422883d138e1e644b448618f2e473a3e4c351069a2af2271c86509c6271c3e488611262273a430c4ed137615040be874f06a20d3c56344e382fa2bdc4308997069a005c4d384cf09c52bde27689ba90c313b400b89a71376133c3a78351069a0d3c2a086d510c1247e3a78541096520f61a5834d107921161a5834f014e147c1fd483d8bee0f02276c83d135e211427689d510ca147c48f89cf15eb1e5c8e78964907b219427689d50a4a211400b89a70a8e0d2c1a68af51366115c1c888f9139e271c3e985f709aa20f41e04af58eaa2b5a422c01708a2269a276c4ed0f9326bc222c74f002e269c43281b3120211142a2851f15e913b600b85250e9e151c1a8834f005a2b5c4d98865036605f428d89010a8a211427688db0fee51d43e48ac495eb0d2c1a8834f02fa029c424491f86960d3c48f4ae3a302148492f482586422092259c351069a12ca570d5650c1124ee8b987e3230224ec8be4add8a8e4b3a56bc3db1e36118c0c3818515ae0554a0f4ad7851a00a41bc849495a7201c4014acf8d82464a565c04d22f528fe51f8ac9895235f2563c8030a42211a561c79b19392b061a583511bfe1a649234abd943e4f2255dc74f06a20d3c2a093fd1ab107161858303038928ee1a181c482b70d2c1a683e3147643041b9815a8aff1a542bf4ab986a20d342a086d52b1a509a55bc7e3293d20961a5834f089618c4412928e956709a41708ff693bb0db44ee868b252a5b043148827245112ce50f885f09652a1e34587610c524a5246fc34b069e112c46f4017802e265e0d98900802f116400b899707222752535c6291325265e5358a8708b2265c00b85490f3626ec4e386d511d2030c3644a6b94d626ba543c01714fb149c44d4a6b82fe1d3c2a2886506960d441a7851f014e211c425844b07f5212642483fa947f05fc1a8834f09da1fdc0d049978a8a0ce4464c8c90186068c47487f50da2236ca12845911274c6cab04017802e224c4e749699a26473c4b448e38dde4a7a449c893036a21944cb89d511c628fa499c525126528fe0cd834d08b2226c68991cf235a26bcabc80a708963b72471c865132e27542ba85770f32271c5cb84c9280626bc4dd88cf0f8232d405183db1a6228fc4719560932f14643a6817f06a20d3c2a288470fc2231c8c0847d22f9224e4d98a6b1126275443289970a862e5c4dd89af07b6118c51f4a6b8a8a265a51fc45913762836ab08787253d25b609984ba91c711a444a45398e0612fa00bc9cf002e14e44b68017137611641a6910b138e26cc3cc89d502fe0d441a785451192238c06187ef158925b600b896d0a7314e44cbc74d02fe0d441a788650a4213b442387eb100652c44d7453983360d2c1a685390a8a116444989bb13aa118c94f941f21821e1c0aa814b06e610e420d809e92db26cc1a583510d2214642408857119a25b246fc63111bd25fe06188c891f3152c3cc8578802f005c2a1817f11f228fc1a8834d069e366442148f98a860d441a687ef10be4b7c25984b102661b444c48a3f139e0ba40bf8351069e1d3427688450fd6233c4bf88f902f6040c8c0886492ff1d1c345896da2fa219247cc34b069a0f1c86040178a86)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd441a7817d272a0d346cc434b92222454345809b12d214541a8834b0a32158c44188550902220442e834d13661af435583c1112a269c9d2815b0da2585c4dd45198d16244404d89690a2a0d2c1a8853b13760f044d3815b1366234c240897110aa141c441885f0ace111c4d7415b92221d5448a81830a5a056a222c46308210bde48689d5122a256c17b89690a321b444d989bb098a111228cc915013625a428a817d06a20d3c6738795139e1d341918519108e220446389910ac914663b8896885ef2454449851905ee273c48a87b3135d0bde4b48771013625a428a817d06a20d3c3c8884705ee1d9c6d089688f23026c4b485151102367228cc83f12021e4428c491d8fc222044638cb52a621592480c9690ee2026c191874d12d214540be8351069e211c48087e11102231c0818cb50aca45f43b080a308821a2c314943c8a331d3404d89690a2a05f41a8834f13e214ec28c483f912624523b8c53b137511362b3877111050f064b4834b069a17dc226883f0781237e1a6910a908b11544ee479191be026a3b8c84d108918962e088948047153c231852d0ea61dc48e486bd05fa0c0c01186250f2124662e5837e92131f8c48449158136062400b81b6922324344ea483da8ea2b14ad88d7d0c96030c09986d1107924364b4853d013614541a8834f297e242644181a4920b1bcc37481e691b3118c46c4901813605f41a8834f15c523be34588e491a7026c1a8857e91970f6c98c48a588d25142143c26705aa0a1a44fc63b0ef1224e0a8892890e70ddc1bc889510ca55a2433c52b15ad217e1ed84552ac121663d381448137026c4b443f98aa60fe2420c5cb079d15760418be900fe00a217cc455274d0ade37784be800b118c47883db2b460014914409b91de026c15b850f13650ade15b809b05f214f43a7855d0362114c42c817f1081216648684d1120920f627d91f88abb0adc04d82f9107a157442c82f908a614f43a7834d1b22210242cc53d0e9e0d2c1a6844108aa1b8c6b388408abb284428784d3098a28bc510855d088214f43bd874f1082005c1a687a31b59157629e874f06a20d3cae6899b066e1e0c46b855d10851e0e3c187810c961b44449455d82fe217a17cc9d5056e20f404d855d05f121062b28a1f11050d8e19784eb11a6047401442c1865e0d8c6a482c109d502b60aa80ad0167059c27540ad815a02cc014455d817a15723fdc78703d515764e384d789a626ca258c5bf0b7a264a05ec5530a6a1d4c0c087950e36375ca338cb1105e1a943588927113e142c2378021002603e405e84ea85f328d4508850f09a2134c26289e5145e288437781b11232238c7f784692b9a12fc4cd813305f215c422389fe85f314cc1ed845511e21fecab080730052225404b8d30813720f404d82f9139e0cbc9128629114e1acc2cf81b129da280c55a84b085f3026c41e82b70a7a0be419792250c52167c4d784b186960d3c2888447114a368217cc85f0a7a1dec3a780170696529c51084cb13ca12c4288855d13fe0db422a87a321b1026e41e82b70136210417c81b1294e246217cc2b7107a210404d84d70ea614f40c0812109d6028c42c82f889af0adc41e8841013614f429784d7024206c427580a3294e2414a5e88591211210604d884110ce14f43bd874f002e0d2c50e84cb13c604840d884eb122a028c25888590aba27ec1b6925d08aa3e9486c409b8242026c42081b109d6028c43389150a7e21cc42c89fa90e72df44ab4867824213ac05181b1099a244429f885913e22df44aa485986960d3c288844907f61a842b2484194421334517409b908206c463683730a5e0484a5e890111da04cc0aa814b02ae00a404d8a0310b2267a04dc463024214bc0c087550a9e142c04d84eb13fe266c42cc44713a5210663694ed0b96048442c84d7145e2104518485998da53b42e5812113ca27a4420c4eb104a4eca41ec5130e9a0d441a7886702fe14fc28cc847096722040d244b186a20d3c0bf93fd067228fa1b1c05126fa510c4c942b7856e25a447784b30e9e06c44dd890106c6143ca5389b2858310644c942b792d20adc16089c685f330844fd42c185f2143c4d982f90a2226bc28c88ef05f212cc16088cb096120963a98995024213aa258c50f0a22060451a89ff126e284217cc4b311de0b044e7851911de275417c89710362240429f8563110a1ef44b2891325d2262436882d50e5a1a2c34a94ed13650be61a8834f036224040bf853f272a158c17c8887295e21040618453107a047c4d384b111e226ba096c53508c61b04096849682b7056c78d4519896626ea160c9bb0582251443343f98f4e1e3a160c017145a1d540c0801707f21464160893c87f3005c3aa8181023625ec4a38825141230844fb42b789660adc4dd86ef12610b066108a08856f12cc47782b7058228d21b1c351069e05fc29f93948583005c51689450362247215bc3f906c60adc5018c9d12b90ade1978509002e26cc15b850f13810ade6eb94670b8a227c6eb868b06a20d2c19785091366120442a88830582005c50c8453056e24421fcc79513a90d8e197801706960d3c1b18795145a14442238873142a4894314885907f121ce288834b06a20d3c42c83f90c52264c345848126c2159a42cc84d12150d8e1f3832f0a6a005ca338dd70a1218a43458363123e) (ReplayFast.packedGroup 6 0x2a94287853d154625ec3078aad11022d2454c89a9066e573454f49a98f021b44a0c83639fde22ac3c683629313143c4c449a784de070a4cfc0ab0051266e2a6819b097e59ec368850111d252ac06188812a561104502499797a62f2c6ff8b80932b1e946eb4991845e09124c6caa509a62aaa4c4c51118092606109856492f7144c5528aa31bfe4704307497188c614ac66f496f95461564550895d88ba25724b4c14b0051259643e83ce92bb1344ab84959848a09242de93ea85af0cac16b49578b1e508c14d48fbaa3a086a07bc53501ed1dae0fa82e50ed51f2e94992f2871b23ec08080a512b229cc4ab8be703662a9c2a28b670f961f8459d83db08ae15242938753232618fc65592f32a3a02d44ae848d043606141c6495d8c7e54742938bd72b2a2e143ce865d13dd255e47d8101014a1e5c64e8b3a91f7255c5538b670202029447d8b3a92b306d408048fb979a0cb41178a3b17ce2bac4ac869f174e49cc4748d7d0186235c0da87e314e604a405d8103170a0bac0ea829b0fd20a5435f86ad060e23ea4accaeb065a28ec5f385270f36206c4178b850cba07e412e80c3158a1fbc3f180bb036a29ca4abc1b302012556a1882c48d431a841fe494b84d20b844c695fd029e0cf49c78cd0820304045f0446f8aa60d140c1875308de161405a80af08ce1a3c273478d816200a2080c4530f1a04040528a73296e14542b28b3b11060cb43f1894b179a327431f91930f4a489435a8bd72b2a2e124a5c78d296e040453985150aca220c3f1888116922cec5b38be7014a28ac6488129170a0bd408190330f02192c4a5927329fe2e9a4a5c22f065a1ad417794dd05320c1c13589478836097a080cb3b0f1a2d9c0d88ab5014a22cc117845317ce2a9c5e683390a22368481988811156192c8b881a1034604cc0618aeb23ca26d41838363016200a408a961b020124f629a811f0d6a0bbcb52966109d524de1a2844c8f1b2cec49b89d116cd1b3e078893c8bab075491140f7928a0d0c19781810ea6563c3ca85d51bae519c35286b10b5a16bc1b386cf01ee09d4b3584ea8bab0cbc3ca8dd727321754352878c928b1e54a18882f2c0e1e362d786ed0f1924de05281b1154e14fc29a832f03021d4c5b38aeb167608bc4598da5179a36844409171128a24dc19a8c8d174d25163ca882e927b050c006d2a3001924de1a1831b0346030c974865f0b2e098a1a6c795069924c637385ae859f59b416748238c7618d40f340a597ca029459d415b97ce49cc5d340a596ce02940ad81b315d62a9c5f181b514e62e5c5e6882311ae1b945f3869f287e2e9a411d173234246441928b8482b706d4539879117ce2e5c4118bcc814b02940ad81b68b2f4c8434295a082b72cec5b380a517c22a9c28984530a7e2bac2b2815b11060bc48b98597179a18c4755875d06421a2c89f8b84921b52c48e18a24814b2d9c0ad80a5121924a618f818e914316349aa486b8e8a00dc435874a911b18a4a83487386f21262411c1b315a62a9a372c65f13dd15762ae94c88d1b053c34686f10dc9203624c87678eaa155c4cc88728cf3059c273464f8c7a1b12315c75507b64ba42a9946f0a15161e3da858682b71e9c0ad8b3b17c2114c289864f154e14fc31585648c9f114c5f18513036229cc3278b852322233c42885652b5a52da327cbe30ece08bc2898325024e193c5f394b70aca22044418b4922e64fd48be88ef174d193e1a0818327aa030467392ef2bb5056e5f08453179a24345cb8631154e29cc450832116762e148e78aeb02b62f9a315c88322e606dc2cbd4f90ad624a2052cb3b283a06c4539818317c2114c28995ad0f462f9ca5b856511061f8c8b98cb5230245f405281030d16165c5c28dff17ae497401b8bc08b2f144c2b2888322e645f44408b49142618ac317888d064605f44db874d061a0c945d38d79066e165c13287811046193c33c880c92532e146ff8bd6921b2f345cb890c923f1fb46ff4915864a060c134814f067a57f4a7b8743146d203640688748ecf2f8c5eb961d0ecd244644a93a4921b06c4539490186de4bca46fc75724051ea63d487f8802f005c4d4408f802e023a3dbc0170f6d003600b800c8f53005c3d44875802e21d22c3c0170b0d224600b88908f6b005c3da47ad802e1eb2469ccab288647aa449ccab112647aa45ac52508b623e23f9cac50fe603b2449d641288520fe88f963721991ece2bb90e48f231e648e7477186b212023b3c47528051c369ea870c8a330c8475544fd950e1d7a26bc2691af111362a9844c89231e54a18844c88df14c48c983db0c7e142c33f95071eba12342e591fd002611ba226c78f0dce13f2211c2ef29dd0f0619281d504d2252a1a8cc9d1f4a464a1a7d4052382203a1a6ccb1105d0d2e29a863f23260f6c45a80b716fa124421142f784d20b7c6b0415b865607548e8822f2a16463c08f82eb05360a54183826b04da17148b782bb059d026e00b869300c24644a6f88cf01e204243e08143196a4e043eb4017802e25a404d84cd137624542228969002e135c04dc2f7138d005e17b89c701360bdc00b87a711bd026e1a589151222155c3aa818312d20d3429d89bb0782269c0ad89b311a625c4194809b135e14c41ed845510be26c428596a30ca618e423481e6813725a404d844708990d3604d89690a2a)) (q (ReplayFast.packedGroup 6 0x59ec25f8397093e506cb0d8c9f1302032c0158085006a1cec15a80dd078605ec02789af027e3abc838907b20023bec82d413fa21644648128efb219500d6723802b0a9a127c3c6916500a226bc01a92d5106e20ec95187cd027e01f40788e44806b3e0c81280351d1126be7f48fd91f72492c7274205872e4a4433080650d9a08cca868205135e1cec06e89b32bf20f2417e817b2bda092a4d9cfdf21fe3abc83349af8e9605e41e883cf2bf20bf4a9948a386ea0f3a44fc559113e055c9a39207097d227e2a685590fb21e943d3832d0cc659ec25f84f10a021414234846b0dfe1e24a058787087e53dc41181c311761de404e85bf11161e323ecc5590cc612fc4d986ef0f45198e00e86518ab205440db45df865a1ac444f441d8ab2114c22e841d0bbe587c89345df883a15643d285df0a73055c29c45df8ab210743d387a50ef61174229801d093e06dc0cd950102a212fc45687870dfe1be4411961f1fb6448488f90630bbe019c32889a92126001c3ee880924d9194630b81751f0a03c409f87d91146194220ec01d08a6156422e841d036e198ca808151224e506c9488b6106fe5b5239cc6b103cd10762ac801d036e05449a3801d08a6156422e81b70e720544a8089af1f0a05cc3d78e8b219a12fc39b841d16c126be0a882b72a02114c00e8a7f12a61b444d7473982a24d1c08181512a0226d47ed89530e721cc439b909302f6448c88e9539255e418a4dac151056e5404ad48a7f135f2d8426889af17bd26ce196854d102e59ec25f84f10e621bcc4118778935f14f42b2888116925a643c04423884602bc01449a9a0c60a94849499f87a20f342e08386926b1d5411789348f870cac014860f0f851896ab083cd0c4a0f424b2c32b0c1e09043e1c11d033102de05b8b7c8dc71bbc7f7832b283212fc47186598c1e1962095c45d08a6449a00ec01d02561bbc37184be8f1714fc3e146e3803a04ac3778fef06560554307929f0cb313c4576441d876e447205bc1810a6602dc1ed841c825700742a7812b0166507c09580b3097e156400e812b0cb221043c580ab06961b8c05985350a9e0cac3fd88bb09621e36a0d84bb08ba11ac4b2478b816612fc37c86ff1176208c4c985cd133d02ce0aa814b0c1e02ca32cc01d025614d42ac811f0f1a53e40aa86e30cb21e2c036941b097e588422e82eb079e12c42d1499f8df21bfc4cdc8230491210631a91131325196629a832b0a0e19644c988230ff622923c5c54f26ce10fc37c86ff07c2208c3ce412b803a153c195878b0a5e04ac090819901560aaca0f478b8f1600742ac8d2516d6134c5b2478b8ab21e9c4cf8559003a266c3d389a908a634943be82d30a9e449c22e8397221621043c58f0f20e1210689f82d701124ac42df8840935353e44cfc6490d32455a4cdc99b0c92156434c87a722ad266e00e85590f4e3494854899585d62b32168cf0905a11a664ca8b8917de1a645ed4995a5322e2c3488b82858314d437982c1105d25fe4bf88e88f1b0cac08f90770f192626278915c85a309a416847358c7a18dc0f34423884600a2247c6b52325107620e848f08410a7614e8735052926061c7897b88d659ea2fdc5fb0c02079a160c6e90e620b020d7c341035d143623484bc86ab28cc1aa442384820f7a160c823132504b637984be803b0074a7c82c10846144c2888989025a301a211c01d29f20b0483b811f0846118c297812b274259d4055887d0556531c5794423836200742ac94f905822abc29f9077023e06045ea84490aca22048b88b6f0a1a0bbc8a78423061a2ebc19a8571115616cc0d18133018605ec4bd84388a1b007416081b10ab253e4557853f17aa11242b2888122e22dbc441917317be2fc42868bf30d2218c43ae450d823e06043a984eb202602ac0588baf05560cd40d180c30a1925ee43e845c92bb586cb3d450d8a9a265435686bf0b66525428084ba8583007408f94f906560b042868199015602c415588ed28f10b0600e82c112b912ce2598969a2e22d24ad88d7d026656a24aec1b1153206c483b8a91102308bc8c788112a16267a408c2eb03aa01fca4c401d86560074408850d12d2143c5ef4811865625ec00e899b171a2dbc5ef81b1294a2044459845313022fca408cbdf036252945ea84490aca220c8b98dff17e61b8c4ae881115e525765ea855912ba2f224cdc1b10ab22abc29f8bf1171a2f7c407888322e637fc5b78bf3132a26a4af087a528ce18ec365898d88d24a7a4b4c46312d125ee231852f12d304840958199015622c6b3d82ab82aa25a200ec01d0556529c4bd801d05560cac950899b09e211ac0aa81670f1b0664307c0ab0f190aae0d8832b030222c4636852f0ad60484a7683591546066415584490a22183c0518883109a0fec1ea8f1a916306c454d8aab0ab22a944c6850f11624fcc5568a9f153226a61958181045e0cec46f87a51bae519c4b7c63b0d95007600e94a712de25ee289850f28f22f744598b6492df0074160c54d058222048b88b491b762b14a3a85010186192ca4a42c18a7a069200ec1b1153600742b5812129da2a8c496868b0a22183c5568883064250a200ec1b1154a0074550844f09a222c455682c1153222cc4b7401d836225ec29980b716fa04740b381150a9a217c4788455262a12fc40b841b1a62187c379801c92f7) (q (ReplayFast.packedGroup 6 0x1c942be4a0981864e1c6dd4205887208142f68876907b235c3f7883c940b0ca412a87748b0f14542888a5881a31bdc068435f86c20d7c2c34a038a2233c2313d14f0d72079a1f2c3e50c4d1d063a084ea83d307a4027804b09d527fe2a689c1281d2796ab289e493f759940c745b782ce23b2095c12b0b6d271e15189c72b3927e669d914493ef0c8c7554203ab9a080a4f8c047070d27b63ac959a840b4dd410242b580e205b415a49e9a3ee364c12349e589621822102c54d087246b4966820493ab1d4ca33853513a923fe47f84be93c725ac30549d593b2208a4e9c61f0bce19823dac0c7018a1ed24e8c54d086226da4e7c2a300ae271e3148c5293831d4c2968f1a932b14e410145b78eaa16da4c0cb97181d25d62de95c892d717a425f48bf87a20f342e088be8c271634309495782da54aa4a9cf2901be399a485c5130a2a297a483c8230e0a0b3247fc4690e1101be037941e90cf1534433482988c6203e0ab967a8ec71bf40f3464f88d2193a33fc1d512ad17460ec85d08cef199c89045b98c0a0e1a0aec15d0b71193e37e88fe8bc3090430c45d38ba611e423d81731f11174e86a817308fa3dda283c6f32d721832273c5e72ac11346023968288eb162496444118a0a04aa1fcc22f2aaa022c0229550871f4a449bd437b8bc20d56333866f22550cce0ea9497231d0ad693b84be85274c3c1494205a98219820d5d27d034f01cc25f4191849617241224163a472570a095c50317220c6a050c0290c1e0282068c905281653da032c321063e29e2021c3bf076639ba003c12b000d00763488a76800f19dc00e8507008632745458559000e06dc03283f902c6114c06896992066192c0c8885f2c3d06460a895a919ed03465ef8a7b17e211d45f940438ab200740db80650a0e001c15a961f0085019633b806481970c8c2e940658ab200743278453036e060c0328007229e141c0c8845511e2217c6e780cb01a2069c33f81ab252217b4b3d87ab06f61d8a0c8c01d0a0e019464e8a8b000e453c192855920ee0bbc0a88953025a0814b3d837b12ea139c3258307066640cc53d8bf32cde35e44854065800e453c28380650322260427884ef1051019600e8559036e001c00e8507120e0bbc83b8a7f06aa10441c78065101e586a1c7c453000e41dc1778151082225ac273838f0666586c325903316dd0d5602184d106a9241e00e85590c9d0d561aa8bc88cef007433b45518aa205440d74507803a141c33bc5592a1d174e46b867711b5134626885d32cdd1f6629689068f932e945d1835b17411d0e1e5804707a1141e3ec8559003a001c3d281b70f92528c3d38743132a141a4dfc325230d26de20e841a9303208c666420585de081448286b92d721d2a4b3c5e907a1252e1bf85cb12cd141e0a8907709ce077ca6e858f0d7e141c3b2943511764e92407c0cb10fa26fa327c95b036d18b63c389b689d313a440741639a2e1d0c1928269067a058ca3f84e705c25a221fcc7c901a20fe405a90770c590fe63e490770c9e0e3c1758cfd068a1e9c1fc80c10dfe1be444a842f0e6a5622327c0cb01a20c9483b87430052077c05a94dd052a488c136863f0c9d0ad6192815108220ad428182691a2e252c4a18980937f069c3a1817a937714c43ce49b792ea22ea497c5af125d11d6a0184d308e926d638182cc93672a9454d9595147126be289851514f1227e5ef8b8d2b2a29ea445c2d50e591f565df8a6d2b2a2dfa3c6c32d09e211a43ba896f23911df611789be8cff069c25f466385fe557a2e9cbcb17ba243453844c1abfe2f1a1aacbbd14da24345e342b9808e4b4a09fd38d1045001e003812b803a156422281b6808715640954007803a15640db86630a9a12ec23484bf0572001c09f898106f6010c2f6885e827f15343e495691a2e22a2021d5010cc6153425d8469097e0ae4003813f093e0dec2e985ed0bd21c142f88b612836130420583550086020c179961f1f2e41c485492cb1fd1130605a84f12a42092215cc663027e001c00e8559036e153425d846b097e1bbc40b812d003a3274545950106f6260427388f12ad254ac199864b252211048fe90330d9a0ae416d8179006d0dee2788735016a1304a8395b906f5194687582488c5b0e3c21144c1878648aa1bdc97506f6079a1e1c2fd270504fe00383db0a9a00742ac8663078649e43d287a70a62107409f84bf0f12139c0db441d830a562a1e1c4bf040b1bbc39889f8827f464c88994b50c7e02d48dc837b11161b2c33f84b8806b0f6c21a8d31112900c617e8244800f00742ac841d113e08140db8157097e1c14b3d846b08d24d1c3be82a1072e127c0cd9501067a345c27380cb005602141e1941b00623c7472380352412182c2e185bd0b4e0924105813f000e393c7f8862d1f5d04fe8858f831fb21f548654031810a0a841cb82e503ae05ec02883cf0c0a1b2c09f800700623fa2003c00700d21302018cff51c9e3ebc0188fc6827f04fc84843c3810a0cf494895f907a20f34305805105ca05ea102c89f083a00742ac82050ca206dc15ad67b08d212fc1cb819b056a55ec45487092c3617a44c080cb010a00d215ad67b08d2140406087c9068a57e44c080850c49081600e8559036e540444f8663083a00742ac8453025a59ec278882f056a12fc377846b0a9a205c10242b58336) (ReplayFast.packedGroup 6 0x2a6450c847f0a7e144c17784530aca15c44418b59281a09a4378855314ae0b5c3f6447f826604ec23f8b58889f048c0bd41778196481458c808f127a2db2047c1770196113a030c061011e0632227cb6b0ab206dc54c844f099a2bea227c53f0a26158c4419173023e0c9c22782e1288e1a2c9228b190c6253e45b1444f8a7e144c2b1888122e22c6450c92df16b10cf628a850f14b505de065817715322db4065833c869f111c076433d871a15645b58453112e50545b7888122e24b7c5ac833d036e08ee17082690652060408f84eb25de0a54351809904750cf62ac81b729f22c62169c15703c31c1425f4177800e2c62076c13b0ae1032e5aa80cb16c6144422480ed16de05dc58c8007122a0e345ac969915ad05de0768b6f0a7a032c5b184490a222dac58c8007071a13342af888111062d243f181b1284e28d452b40ed81962d8c0d88a5701da2c640f08159972e2db2076c1b114ae032c5b180a7089214445b58b19143214ec26685611102220c443885d0fc61f3ca58818b16da040c0ac88ad16b21b6407680c318e204cc6778b6516062b32076c0ed00f62c6c56640cb8362295c28a817705a62dbc29e833d16da0c8c58c891514322d64b4c86e11ab233c446b80cb0882113c8b98b6509fa2d8219ec48f16310b4e0bb82ef0362295c28a84ab16da2c6450c853b160105de0d88a570a2a2dac1698b6d06460cf45b7853d069e2d940938b19000e0c9450c8af9099a2b8c0bb88ef2d310cf60d88a5705a62db41918b6b0a2a2c6450c853b2d360d3c4418b650fc645cc0938cb522fa2bac52842d396d606c452b8515030615643a982d316de1c745b284d327e62c645ac9193067a09a4170801f19a21afc35685f10f550b4e5b581b114ae14542298b19000e28648c98acf2c3a5a6c3458b65110a22bc3de810302b222b45ac86d927f21ca41698acd0bea17dc0ea947116c11a1e343827495d7028c314868b15d52c0e43d81270cff0c94175867e82b30c9417081589603114ca06967c95ff220c2da4ab78a26114c50985650c52220c55b9506911b32d452880a311192bf6b2484cd09962f120adca2102b52bee50c8b1895f31b4400f8a2095c713345714af78a2a4fcc59f49a993523f6a57ac32505c50016610802d08aa00144764aed86ee55f20acc159272108c611883de95d71d9cad749038a6218fc4814ae38daa33da540c5150a222a02488c73112212b5e3708cf095ab29546ac8a48958f1bacae941e1868a0782560d4e727c12af60a495f294ff0ba40bd49b9808626e2009c013001e0592021ca7f0086297a53fc3ad07720eec73949bb9d1a58e41d38e7a93735a4c7454963ac6e29fa487c63b0d7a264a137c2ff121d046613781192855246e470861f2a39240e19496a512351fee29882e104d21fecb38944b12c6240a3fdc32906861afc35687fb0b5e4804470820104a91fee29887fb11c20b624b1c6330c720b6226ec7752392171426e46f98686153c37c87930cb619544dd82550c72229449746f9865e14d437c86ff0ff624bc4708639137507a6197853528d207a225ac4b5244230023c7c7a50f1d2556907966c928b180c2ccc1d9045513be3ca84ee869b1e541a642338a5a1de42cc82332a351fb619f9201275a258c3c94117822e048c014478fa8ce4f646eb40bd8f2a02f23b9c795199a1ad4177863512aa1d12277c343128a13bca42878f0caa2552352c46313711a263f692de892322ec452434da8620cb46588491069a0c1c344921d0d4a1dca344c4f10c6a208c3b789550d1106fe23084c90afd06f60de81bf103d2716349832113892aee77692d121b1077e0ef802887f70f541fd45098a2e142255cc6ed2825230e29184968283050496f489986462262199c1d5231e0ccc461858e8a131d3c23093fd284d02f6197850901792ad622c83cc950f15dc84a4a7fa2ca0932144c289249929ce196863b0b7e1de252fd0cf223a0ed47464a59865a18ec4de49a7845e0cec4d348f7acae1a6c47b408f81e2023a51fc181065624d251bc79929251c5637787148f0711643c1474182662b722ccc6ab0d7a166226bc23500510b8e17184d682831fd446d81408163004400780b10e8128d617a8c9089ef4b7c59642d19d562d020f0c3250eaa1e5435a8ccd286218d427b415983aa1d5419292f104620cfc134818329ee07840ef82d902b24e941688c70946718ec3b286350df64e342cc4a31846a28a2517c38514292896187830105310fb605183ed144928b61fa8e24944349cc36a8baa861b0c3418c8a208813040c204409ba322231c8b895b101362b1241ec7e3107926e629694c300451a9e4dc86a6859354740f342bd83ea089a0cfc1f5291a0b24099819f057928a619d9256944b518c2754a2185c6168248ec3230a22247250fc7e12b29258e2f794d08d4b1a940f340a1848202823c6c4630f190bb61768962943b00f499f48af8a7622ba283c5070c210d56338835492ab1e544aa476783061d9a3b5c33b0ed522f6192944e85af0bac16b4873824a21ca248c553092116d626288bc815b052c056420f841e16d24ccc7571331248e3938922832b0bbc0ca4a19800e0e3250ac22f19d5231639988c492070cec4814839867620e2508c54d256d13de3ca84f6915f143c45748f58c3e23d22d0c3250b41158628a85608afb)))) (q (q (ReplayFast.packedGroup 6 0x1f8caca82ca844f1a5411342c59672143c52582c50a7a0b2c4849594864f540406542cb802a2c72162cb6f2a02005416287e3110616d41c642c5ab2a2caa14fc2e5291909c653d8d5914d109b65338d5914c108ee3d28775239217144ff422785aa4fe20eec2e904e2523416682cb1e12080417f88e103ce1ac4a89416b97e62f9c262816a83b70614233847e838f2fccaab8bac837b08ec5d2401584ee023c00a81da832f231c46791710f82065a0d1cbe517de03645d64197834245c43a6817f034606f40304195967e2cb406c8b3a802b00540ca82ef0d7654a40cb829f03ba071c9d087bf24fd06560ca82270a7e06965a085130349036626680d8844f2afc0ca822705ee12ac5a14227832a22045a48226832b00543608127157e0bac14f8d692a4e2894183826d04d607742d98946802b00540ca8a9684ab2ebc11dc3352aae04ec4af8bde84132cb459b834f167506560e3823b032a593408f825504120e34162813982722cb2162c3430eaa0bbc08f8327030209a441c88e52b0e24f212ac1c704760654b2682c5071a2d0c227833919ee555ca5686d104aa2cb2162c23b038e065426b853f09662d0a0cac2ef023e14d427586b5032a126cb5295930b921efa11dc1a909ca0b140e384ab071a2cfc06c8b2d0ff608ea272c2c509560b14559853f038e047c29a84eb0df2028c5968b3f167251e459b8453066a51aca5788830186197c974884d292a1bfc1ea83e107fe18a43ce42c583520b1226bc5130a1e2d42162cabf16862ce417b850f0589113e59c84c516750c5e59f8b4316760ce457142c5ad0a2cfa148d6771685097eaab8ba484ab04cc0f842378bf61d1a116c4f716750826177914f0dde082432d86550b5e189cad5874684571534042887d0836567c52080be844f12ac5968b3f287e2d0a108c7b50459007600e8a7083b7005454b41c7802a48120a8caf71685036619a813b149e1394a5640cfa63a17ac1e840c98d163872060c26928ae015408b405f80be4afc8064055830e28c200ac055002a0354060868d05de0d04638814d02ce0a6c51295912a46097c12c865504220b143a340c18d52030202ac1b1002a01542ac80d52a09015600a80cf283a0ca402a8151019231c40a3814d02ce03640e393a50cb6195412a87cf053609b445641c798e2059c19493cf2b4a071c0ed95150ac209520edc14d028e0d040c1868f12e608d438641c78652155c1a09565038e1f3a06ccc7106520d0426b86bf0d5a16bc3d540cf89560052064c0c9019e045cb18405584d2053c170945718e258c40648116802b06c4a668227017e2afc17584152a5a567c0b6868f2a2a076c02a80150d7608ac3039652802b2afc20a8227017e567c34795152a5a05b402a950101aa00542ac80d90eee0dccac1415182a2113c2a84227802a0d040c18559046e0bbc06a84152a5a1e8c11395230d4616cc354930f05362894a8a898704b1089e20a83db2a5a54042aa80d505de0d040c1819710260c3c18083170b1e2894ac3829111aa1974ab541f783ee089a11bc015157e0bac20a95012a5a05b41c6870b0a761a8c3bb951505361a3c0ee959f0b66028c933961d046d1ddea8080d5002a1abc06c46a38aaa0354ab440d9871a14ec2ac87a12c3a08dc7a580d91d41154683b8550846f2a2c3518562802b1d4c194801504d2053c170945725e24a2c11a8201022e1f3a00ac0150d6a08dca8a84152a5a1a3c4c795230f7e567a3b7cbd51ab22e8a11bc0150d6a0bbc194834101aa10540a3814d09ad07e628785b508c24d8a0d4cb3909a62cfa00ac3290ea60d042ac87a510f6540400a8237017e035420a959f0d1e54544a186bf0d5a0c3c2d9826303f21ddc493876f035108de43d83290ea6219a00ad41d06520d042ac80d5082a1554a968813028e05340b6830f046a08dc2c784d70052561c00a8deb0d5a16cc12e84390bd655a4b054875a85a33dca57919d295920860bf8563110245c44418339285a33dc56295b105f6185c2ed86db095a21d49ca8095104110fe1ed841b0a9a16cc21f48f7aa8a17c425f489d87b60be22b8c57111e11a6e22a83d08ae315341ed89b6852f09a45148009052d11deb2b88f70d3611dc44e40c18d7215c42d780c092e3449c7ef84a721fd1fb61d2910085231aa414887ec8f77144c3dd9244927b1aa41b3491d9d3e39342578e7c91ff13c4a1d45718d721aa43988570915b07742d744d7ab22135c18795b28fdb47a41b344d789ae5642351c7ed0d45221e7ed84af21e9219e2988775082a0f6c0d446c38bfe18140f346af8d861abc2d941a9830606a23f6c8830fc622045a48cb5166635645a946698fda199c33491408fdb452c33791428f9f0d040c1930b04aa0a623d5d64727491a8e5248a5327e629522b8c5af274915860fc917489fb23fc25d44ab8ab23472247c58d0b121c4223fc7550aa64c4218cc09700510b8e5ea89f717e502a6054810b031505de002831910cd023e0478b548273114c076408f811e032c0bb8b1908fe0c9454c94a516de04e45b28ce30d765a9cb40958512e2118c52b8b631b76247209ccb6f067205fc4b083250a261d341778a19000e13142da84612d0233dca1694ad295e220c9ca82690db61b7c30d8139026a031442a82e314ae047c5be8f9b16c61a2c1af848088ff032c04781771632) (q (ReplayFast.packedGroup 6 0x1c55681a316da15649ab4585ac4a59342b589ae86af1a040fa83568aff2864002456787f627d22b0c5eb0599157eb138b368aa7295c2a98b648aaf0ba41538748804b145401242858a5e583a0e4c31f04ee07243f296c7050915563778748850b0a14aad402597ba59e40124553898a25322a8c2ff2d1912ce2598bf10db22eba0a4c14914ad13de04795ff16c913a6aab8ba289cb14645f744dd80421372048c53d0a2a024226ec2eb022e22f226bc2e10b41134e473894a898711ac4584237a71a08da119c32d0a5a1374519832d0465030617080c083f313140fc415b8ef6056a187d2d112c50a2618782888967127c5104445865611121fdc21907f5126e291899c8153145c05444918a82518223fc58d0921076e29581da889f06144d3444783061df207fc0ff0d0d08c60578230888b06044ea40358aa600d21fdc30f0b2d0c5e3cb870e85a31d5c4ec42bd86da556c494810301460af492e85c5057508264ee836d0882159444187e322e6082204dd39b01350af692e95a308ca1b1a104c88d113107a68b8817f06722b14108881e83531124a594195883627d209cc27d04f622ba03ac075019d02468f29396800b03ec00a8445000a024459b8a97163a2cfc288853f035211242b28883109a45cca408b41032a2cec2668138832b048427580a30a2206041684139888a06a40908015163a024459f80fb152e14fc0028b37089214442b2888322e652045a081e9110a1ef458c8559062e065419f820925d21b4409c87290e5e09fc13e8f5e827317d409c8abe84132cfc59a845d0bee04f42a992e913ca1b447c382830e5106a600a8b1d01222cfc59c8695035203ec54b853f000a2cdc2228559088e51ac4e4888516821ef43c78b1904124ba448986d111162cb2104c005166e144407d8a97167214fc00a8b1d012206a422389c916822cfca35888310aa2c6422285590f1e07a429a8753110a1ef434a81811676082411688af166a040c275966b0aa64ba4368946f0e52142c2fa83e3157e21f415e42d198da0d641fd89c085972f6c1ad8bc48523144412a8a9b154e2aac5528447059651aa116c6950e55024600280fb002a2cdc54b8b1d0a7e02445a0832105a1024607d8a970a7e001459b85110892159444091711632111407b8b43067240cc67895b1158a024432586d10266030c9b3822c84ab14ec29f8aa684770484359922509d6126431480a306b2111c3508da0834b09545f3413981120af2056c32f114d001609c838d015a00142ac8d25163104e60568b41002a2c7443c8b3f0a2603ec54b800502721bc49748b18815b0014222871b034a20940568b18834b111400280fb0e360cbc54b8195163219d407d8a97000a111438d8b19032a14cc0c0862b17d22afa056c1810a6611fc234865f125e217c25886392c3e19a2002cb4301f62a5ca528445002a15642298b19000a06942b380ad089e0e342cf8897167d001658c8015163a11140c085591102220c8b9823b000a02b459c8dff168108ee5a180fb152e2c64229838d0522225c0488b3e815b0cbc1ed8533030202b411d42bd85ca0af2056c91b01590aa601e81b90f52322a109c2130b6902b63a983db0a6606042a680ad025a142c15484690e7111365f98bdf2bfe2e320a4c08f2b2a2d9208cc1490231032622480c8864f235c3f78883064e158a222c0fb2409104e13382d52865103e174815302f5102e0aa967a86cf18a444e4345a2e22d24193cac92b610c6e5e582c5821a2e020a8c131030a4bb20a3c2e92c220cec55e802881f7156400a82c502a20c9c58c81b125d2197c8e780d52a5a105405f80fb029a051cacf802906361e9c1a28d8108710d1629683732c36125218dc3450eaa060c3ca831b0dce1bb4198849906fa0d9a18dc31b0b4a4e921efc1830aae26641a283df0d6e244422643df830614ac23f8467068a20344398678864f0544ad68b188637169420742bbaa0e474a0d7c52b092e12642338379035d05460a882c5088a0e32064ca270ac900de289853b099600dc064855e82a306c40a84275966e18c45a0415182a214ec13a82bb002a0c6c595427582a214ec5378da111022d2413a8ad4863714542298565144e2d32180c7e301750aee00a8b3714562c720a8c1b102a22cb413ad4cd16310546193827502a2133459f427584ea0b1415080150ab20c0213ac183064e155416289990a2a0a8400a80cb082a051c13a82bb16562c9c19b8ae2857710540b68341030615544cc82bb06624c2c18d836d08aa17ec1e9431b882a03541a081830aaa2664016831b046a1a3c24d8872864f0c9c150849f0e1615643d28a77099a1b648ac43779fba449425390fc864f0a8416280150ab2291c180c32716310aee0c1855513321d4c359858510e6219418092b905fa0c244bc9225116e0ddc209849907be05cc146961b057601e2180c7530aaa060c359887310ca059c347849906ee0c041ef840d0d910dde912840b116d0c9e0c1855513320d0406a8415283a54b40a38275064e1e8c198837709371adc2d9956886ef497424c84c30e9621ac1bb85fd06cd0c9ea96841501aa0f6c2aa852b03061d4c359887309321a3c1bb959f081a1c02162c1b105890b2e9b085aa858b2ce416282cb14960c9c1a7895b167d0d3eaca87e31106134c274857e8597292c1c685b51106) (ReplayFast.packedGroup 6 0x945ea40ab815a00da047c57f0156043c42a884d2aae0ce43a7817f0a76001400380250ab2023c22996c50aca1e2c81986d102b61b7c36d89851746220406380c50c9a45c41a295b1026a12b442380ed0f46071c28c863116ee1eec177868b0e8903b62bf853b000a0cac01280ed047606f2076c35f07da08b40fc408f815615fc19c8ae30a7600dc00285590676114c2b2878b19e240cc44080c30da2192c8b895b1026607c40478b8905d222acac18abd028e21f408e817a811f00dc00280ab0672114c3c580c3045e0cec2bf853b0aca2204af381ff02fe1d3c67891712b6212b442383d501da40cc30d86d1026607c409a83450db61b7c06280c7021e45cc42a8ae301f6023c174899727c22af428c82650142272c5ee802b06be07a40fc8281090503ee2728bd081db14d422780cb8f86004405040ad8a6a001403285df015902ae055857f0a760014195802508a62f545f985650c6214644408883171a45c48b9811f25be49144778bae815715fc0028037004a02ac487845300ca03b45d740ab800a001c05540ad800a08bc0128559067601942c487a5088902ae0028037004a06940328a5915e5023e002832b050a02ac090852f006e08bc19d81190f8655542074065915614d4117832b03020cec22788df03861f0c2d981ff01a627d201bc0ad03be163c1c68559004a0524148808f01f609dc3d180cb00ca14f452b8b6d0b0a21e42298b6b0aca284c44088830c522d243f182bb1ab2089c01b42918b0e0a420a4c33d0a7a114c2b288830fc60522148c53d011e032c229856511061f8c1484301979628ac5384279829e4dba13bc0250ab20d4212ac0250eb6163c052853b0a322a120fdc34f2b2906a60128a7b2c5a2f5428a81a91251077e0d8808e83b3054c51c8af5153d054e54d82131549043e29f832681b3054c17281fa8163009428a850f1519023e54c857f015a02c406c81d907ce167c485845306721d3c047853f02fe1594678878b2066220444180c7018a19348b895b1095a211c1ec810f14ad076606c80ad0162114c44b83390e9e023c1f3853f02fe00142cf96030c7e297444e851516e61594678878b2066132c4408883018e031432694ad021e068e25683d9108d036604780b101b2068a087c7e3063e556c17d87b681b300141a591930d16154c04740b18a7e163c047845301621d343ad8513064202942b28881110645cc3af87610d2e03641a285191041036604780250a322dd2058c0ad16c6163c1c68a01110245c4ad88453067214443c5903319e2176c36886db095a03140638b6d0a220ce45719557140222048b895b10266220c3f1808f16d62d6414880b105d21acc09087470932370c53f40b182fe144429f8a0111020d143a7939507ae45c4ad8813511062154047896116ca0d7c24181f9021e09e414081e8815b00945b7405f8cbe0d0ca8b4025804a017c00a91d70ab202b40db4055864a0b8402a80c104d24e44a2b81de815b009400a805f0eaa0d0ca7181811022404c0568015045e0d0c25592e90cbe2ae2056c025002a017c3aa81810686538c51f8007064a1dcc058841b015902f61c282310d1d02b6974865f0acd009601280ad1536017c8eb8004815b00940568b8b0a2614fc02f855908a6159458e8881143245c496f935716ed02b602f819b0ab2163c00284ef03b206da02fc08f004b02f4002805f23ae009405680d907be13da06cc005143200948eb853b01b102b60028a19004a084c29d80ad00be29c428c83df14dd0096056800500be0d344d78a190a76001c53c8453004a15941ef888306022f4a113c2e916b102f690280ad8362163c12a805f017a02b413b8559000a15ac11392e9239e28fc9ab873101fe4a6a113cb6d01b314645b140bd8b1e017c05e80d9071a14cc0c0800516fa045431581a396da084c5b240d9ac9a163c12a80d90b1e0e342da856508922f2a06cc58f04ee2204441917122e6265c12a855901b24d5c28c963d15590366b008b6c80bf001411383fb03460cbc06c805f0193163c1c6853b150229dc0648bd087f7017c06c836194ee2f6c002959514320d3e3f18afe844f481406cc05f0346163c00281d916d5017e113805f03460364002832f800e11ba15dca5716c21454aad892906da040c05182ba81b3036402f858f071a114ca0a88830fc600148eb829194ae0c7cb22423394d202ec5d1422788a615fc0d180d9000a017c11391930d1656b42a94227a82a220c3f18005110a1ef41a78a71044e29a451e82e5065e295a06cc1b100bf001402f81a3240a163c06c81d9153108b63458a6b07f903662c7838d01b207641198b5880bf00142cb858f071a51e4b4d88850f7a220c42a84cd0346481413b884100be2a945518291045a089c0818aa1153e13ac5488089067e168417282d90962166202fc5970346481413b88410b1e0e340ec805e865f29641ab41d9865e060449a822f068604e6974865f07f6096a02fd479099a0364229969b110a1ef44418855110221745b18b5916ca0cfc34a846103f222bc116836102062d8456684eb0112168436886fb05b21ca4396961703b2175c09c805f0cde395a2d0c2e5157a183c0a981fa8b2f48142cb81a28b3f15ac0024597869600121a7c34f01762f2a2c7c0070009068e25581a3000a001c1c6887916d5068e0028b6d23ae))) (q (ReplayFast.packedGroup 6 0x2eb2012c0c90a2a02b40028015006e08bc00381150682007c0c1857f0a7600942ac890308a61594440888316921f8c6ac876f0252324408182f515c640cc67880d5283a10545d5864b0da2053435a82630e8e53744c1829a819302b40028015006e08bc00381150682007c2bf808f004a156453c8a6912060cdc3708453140629ba056c0ad0a261d6c0028015006e08bc08a83410afe14ec192808f004a29ec17180b188a6284c2b28629110626fc3f18cb50146093400494e3070a08c43478414815b04d428a8005002a15fc29d80250ab22fcc481845317aa159444187e30252040c05686b506d62bca056c005002a00dc012822f000e04541a0801f0afe156438e870b0f4a30342599158803f0c9448a92f1029e0b8400f82192ae502463a9844f00a9001606480ad01da2434191857f0a760014289874d012202c401b8453189615945c086290c5e22044418b490fc645cc6ac9181196a45f45bb810301461a2c08c925d2b5e2dfc1bc84cb10422b445178a9a81db02b405880c9171615fc29d8515012202c4229856511022d240768d5916ed03b62bf8005006e03b4a6680b1153503b6196803706762d2411780b11afa5a74af386d1027e2e22056c08f0162298a048c0b1012203b45c140918162032405685150a7a158c4408b490afe35645bb800511061f8c0478037299a26cc01b833b045e0242076c4c50afd02b606480b1011e299401b808f0162009429e850f08a615944408b490afe02b413640c9804a2e34058c0b1019203b407d80ff021e047418f85150afe132c29d8037024214ac08f84530aca22044418b49068a45cc44c8d5915421d7c27c8ab709162e840a7868b035d048628a857f0a760014047803703ba114c15085651102220c1a28120823b14542bf853b006e114c2b2888116920d146ac8aad299a2eb2087c0b101f603fc51585150afe14ec01b802508a615944408b49068a05ac3b740ff821e03fc07d80b10afe132c012811d1792047e29585150afe14ec104411d816215fc262811e821f03240a440ff8afe14ec0a940fb816215fc26580c901f603fc087808f14da0c842bf853b08a60d9c625410f811e29e207fc57f098a023c53840fb816203242bf80fb011e2a0c29d84530aca22045a4834501fe009413840ff811e00dca668a3881f7023c0128255151d03b6058857f099a001400380ff01da032407d857f0a76145406480b108a62bf42b291c3057903ee29d80fa81ff06a405840ed81620014003961c81930324058811d021e06f428a8037000a15fc0ee852d0d66580c076844701fe0692076ca2b09d203b20eec57f098a2e940ecc3370dc2114c67841bd8352023c01280050afe13141388a7111b6580c4288a0114dd06a60478a77099a15fa087c10f023a02c4064800505d215fc265832d037a00dc00282e90afe132c262844f0a2a0cec29e808f06022efc2988c9d2326114c39885652c22220444183450fc62a94aad814f020607740bd808508450326058857f099a0014047836104ee0322087c57f0162132c262808f000a06a4174810e837b14b435992250bbe18d4153938d0e8e27cc411410f865a29c40878a6c835302c4266808f14ed04762bf80b1099a131408e41a5aa5a125a08ec53b011e0474002811f2c0606a208fc02517bd04760128bf0821f1acc912863b0c6a0a9c11b40bd84364e32058c0b1023e043c2bf811d1a3622045a481a51ab2145444187e32ab6040c8b98005011e00dc2ac81bd22fa1a2c24c823306f206dc90b84f908ce02f20dec57f023a346c4408b49034a35645d641a5823a14542bf8d1b11061f8caad810322e614ec002808f006e15640a4917d0d16054c90b887309f2119c0db80bd817a06ba0a9c08f035105260128bf2823b15fc29d808f004a29e4289811d0ac5047e058814902a6023c002857f023e346c440888316921f8c6ac82770465047e08f857e823b04744404153829202c40a98037000a14542bf8d1b11061f8caad8103110208bc196833b0a5a00942ac8277145606947d287a50ef20ba42ef8635092e0a9c2328747104617ac2fe82792bce2a4a0d2c00504ee00dc117832d067614b43ba91c90d56208c10095e702d753345514153800a02c413b814901620014196857f011e00dc5378511089228044408b49299a28e419c969d2d8a21d453b86d1027f0804359813f2449052605880050afe14ec0478277035104d6047802514f50486a6681d8816302c4087857f023e07ec68d8881169235645d2411f8e3222040478025023b2d241384115811e4812058c57f011e02c4012853b0ac6220c3f1889e821f023c01b80ad8ab253fa055c3db2661023e0478005036215fc05580ad0b3e53e40a98aac815b02ac05640ed804a2a8cb459215140102b601b8005036203b42bf853b045e0cac0c0802508a615945518aad1102220c28c8631169245cc54d92452d160b8434582968157001401b88b3036203b422980ab015903b62888aa2815b15fc29d81b1004a15944408b492d15023e01b8005011e4c242cf94f916fa22cc081811d022a02b42bf9557000a00942c280ed16ee06f410981c681db0ce4002803708a65b143c586d10186584421140ad800a001c0128bdf02d62e32047c0ed0afe02b4aab808f0a222e8a076c037000a023c2c29479121e0192056c08f0a22) (q (ReplayFast.packedGroup 6 0x75c080890323264f4439f8731232618fc1968447029e5234144410182a6060c0d8816b052e04040c094cd0fc255bc0d24181806e02ec0c04277815a0014ade8446800b00140564271816606da136c26d04ee09c413c8e7c85c7163439140658a4a0f6c0324005a3ae001216ecbc705af2e5c53640f586fe58dc07a42d18a463c6a160cbc529062f2215ec77523920b444b741fd83fa208c30c42bb9796029c53842a78c72283a14bc1b32a0202c2149d4f1086d0a462e68292850b0b7c2d84281879a184213cc27707463a5a13bc26d04e20ee41d08e7e84e30ef41dd87ec84db26ecb1c83bf075243da135c52714e50996841909707e63b3a131c7450ada1d2a0f1c2e103c502f605e81e684ab510c1c0917b136107ae0fa833b2b6207ac562423fad7e059c496423b8b82498211bc2e9105e177c2c986f50ac2155a119c6bb2d5108c68a787150dde1d243a285bf112908b6026843c82b7056c2598be6844f58dc32841eb818604cc14f82c705fe07ac4fa413988b204e2112c0c12721086622b85250f9632aa0afc58902bd084e29292f284132bc45688ae92bfe28f2097c12f07de0c5418182a30c522cc2101c4ff0a0a061c15584ba83ff0c4c004c009052907ee375876a83f3483c4ac41e988ea407a0efc521138907761aa837b0cd619cc8ad41d9864a55720e2c3c7008e4d0a0dec7270379008e23185270ea6151c0e280230d4a142c31088bb25510016002886283af001421641bd800a13820d7c00509b106a600284da834f001426f41a5800a2ea20ccc00517b1060e0028bce830300145c3416b800a29d20a9c00517d903de07b9176829b0ce42a2893b11ae1fbc6be81a10da21d020a4c2e500f20d5ca3691a4828b049c3608496827f3a540bc909c82731514464413594f2029c5e940cb94862c545cb8b0480f301e450a8be9083501e6340807903ea075c124902f0b7a020c112407980f22854065823f03ea573c172822081971a0450a81f5045e025c479960524d657dc30c81d7205e16f41124015845e55048cb4007800a2ab45f5801517ca032c016845717a62db409c8bf3038e001c0618b41142a2bc2003cac511d21fbc36886d50fc62fbc19d800705d229e455e80bb168201545c540cb800a11645f54015800a2fac00a8459178d00560028aad16822db4117801514f20e5c5f58547027e2f4c053813917e604d42b980cb17ba118c46c87e1192202ec094831d1716040cb219675049a321c99740cb94f22f4c0538b41072e11c406590eb25a20dfc3d785cb12963b147808ebb05062e2a065c00517d629e45e980a708820e5c238835b019613544e58edb028a3f3c16d807b02e605e4afb87f31ef64214046810d0216005c40c82dc828b05b416d413f800a115c5f54015800a005209cd1cf026b00142bb8bea82431bfca92411f8b7a40ba065cabb0f66032c77b411d8a4e1e6c2bc41158eae1d640f3410f8f3229f43008799126e18040878a99022a18040878799116a226c278852911c6295c5b38b6316da046eadd94b0822b1804087882d16b1043e3cc810f022901f6293807c822b0d0c9ee410f9262521a03cc07905ae09ac40840ff8d664fa4af140fb86da4e9c3b2849281ef27b435340ed8f0e0f9445d40d181a203b2059c1b5016503b64fc8d3b21561c7c8af40d18d1621fc69d91470e4a42b2065c40d25a1010e4dc80430196297c1d890da81970ef4b3140c989f648e2059c0790159023e4a980e301d638c2040c005178501e60028007071a023c0da80c9000a023c05980790102001ca47838c80f3001c1c68079034e0d8c059c005036a023c003838d0166032637782c110c502ce1958007071a01e40d881ab0a9a02cc0b3819909e212e2059c007014312fc1c64079800a01e40598081836a218a03cc079036a001c1c6808f0a9e1bbc04080cb02da059c0a58b7d0c1e117447e4081800e0e3404786ef283101e600280b3036a218c03c8007071a523c04740798362001c1c6808f0656060407680790192055c0b6816702960d1c307819909e6028404080d12d72228a064c181000e0e34195808f036203b403c80810dee0d1cb3d832b09e211ac4b284108103001c064838c80f3006c0aa941901021bdc03c834704060344178894481db001c1c686e3011d032e25e84fb131211ac06540c9a8320cac94f84bf1fde1962059c007071a023c05982c1097d023e0da808f000a10b40588007071a02cc117832b0686244c208967a816300145b44007800a001c0da811a811f001442c4007836a001a032c5490a15001e0028b87000a2cf40328005000e06c455483210eb6218c0478ba901622f3c2b58bd9123e4b7a058c00517521a24947408f8eb64d5a032c1b1000a01945d48aa92aae02c2032c00517d6023c003800500ca2cf2058c08f0162001a032c5350bbe0192058c00517d603dc5f6408f811e02b60028b3c811f00142168007147e0d0c117832b093e060409c407d8f3620ba01bc005023500961cb807c803f00140a24015836a2faa003c005036a2da2002c0ad0afe009428981d9015a023c0128005002a00dc4868513045e001c08a8341003e15fc29d832501622e8a047c0250a2602b40028015006e08bc00381150682007c2bf808f03b229a2012c0ad000a005401b822f000e04541a0801f0afe032428a802503b2) (ReplayFast.packedGroup 6 0x2b44574869515dd04060028100816315243648c8f24a100160d980b1036600121ebc80b10e10f4e3ef81a6877f175c39083be878f09e401343c18e4e175c1dfc1a725b60e4a1dec8330862163421943bbaafe224a1dcc79719390a9e32782a6876f0d3488e43b59472029c55143b3830e061443e43b1808e060a1d7c3ab14ed0946023825107010eb61d683af21aa0d7c89143af86ce0d6c87043ada20e431c1a390fa84a3148c12843ab874a29c21cbd11b22b20d7c87941af872e06ba0d3c397034d0da61cb836886cb0e5c1b24393872e0e4a02ac3b500a90ea61db8054874f0ecc02a43a589aa01521d1c45100a90e861d88054873f0ebc02a435d86ba01521cec3bb00a90e6e26780548733131c02a438f875601521c4c3a900a90e161d3805486ff0e9402a437b874601521b3c3a100a90d8e1cf805486c30e7402a435f873601521adc39900a90d5e1c4805486ab0efc02a4351877a01521a7c3b900a90d362fb8054844b0b8411242318b1208c2113d2d1044d008e3cb802283b3170c0ec41458a5a0512010c02109850a2629682888617006c26e43058b3611fa0e5c1cb140907fe18281fe838b17040e241218a9e0482184c1cb2ce10b6e40d8036856f05fc56041978a42065a030c32300c1067e19d819e84c3150428442318b2a10fa0dbc1150d05058e0db8a3716320d340db8163056e098418482fd146e1e6458c8d1300aa27a416d4163836e098418587990462153c377817918fa155465184f10a02118c0b142b7836e1e64377810f0e9205bc15b434b82de09c21a3c3ad00a906de14b81b7046202ca1a2d533008508c601b82ef0f3208c21a0c38f0f32184219ec6e90a190cbe2f4891686570614032431588da16ca180c8ff288a108425e83dd0ec50b760718e2c8283050460842d99c8203a470b42d79c82038c71542c195d228f40868ad085131aac9bb42818502010e02183d300a909b602a8611008507c6221805483af0fd4a7e41cb8a4e00da0a0c0eb01ca3b2a08dc0e301d23ac2083c3d104da0152070c2651d920fc476540c588ee0152040c35b00ab0314195810717820b745de8177018a0cac5e3808100aa2f240838bc1193209845e282dd177a0f6c22b852514da2cd429083230a962efcaff940516fe233c0d987c11a26063c05191eb1a62234c023862d0022003c974879301ae225407092391149041e08380c506560b72083cbbd065629b40628bc70102273404081b31542041c5df80c5178e01545e4832b14da4b7c5d0882d178a031e26480c6820f020422b8525018a2f1c02a8bc9065629b447c8bc50fa61fbc08387eb11a245f48c88a510d162dfc3148b3525e60c943b38aa125be5a9c5d0410781020cac53680c5178e01545e4852508ae1f4c3f783db0a420c8c0c780a323d61084698876715424b7c5d08b3516c218dc16c92e8818f14841918691280a118446688cf10ae1f04240818f06b22542062c08100aa2f243cb81d68153101cb604055818a041c5e38141018e1a2c0548aa100aa2ef48c98b34820f02041958a6d0236041a063c0c50152031c5e38141154201545de8bc50102072c2bb854907b605dc5e086d511d2030c21b41cb8152031c5e38141154201545de8d130101050604080a90f3608fc6898288818f031c1958a6d0102046e0628ad31541041e19582d71779031e1958ca729b629b2054c081015206cc55040c583660202054cbbf01020cac536854502362f042a38141178a02a45e3802d280657fc4638b7f166a2d246dd93f50a0a0c545b040a982362f04195808101522d8422b88070fc21f5459a8329045e18fc4df8300815305045e2832b14da2d843bd8bbd02362f0419c8545177e268c0f887d52b2a04a40548b350206041c4a5809117420b04ab18781018e03143da88db0ffe1fd4ad88ae5039619fc0ea90171e3e40fa0f8c9690fc1050608d8bc1065602040a08bc710361f543f091712b6204cc096807d16690506040832b14da0cbc19582d682372efc08d8ba1093e0cac5368081067a04cc0a088d70fde2b145b080c306822f146be94750da2192c0f88d4d16fe0a24260434191ae5a720a0cbbf02362e841958a6d0fc61f5459a8141178a4fbc5e3809116c1050619587e30faa0c94170826901020504536433d977e046c5d0832b14da0204ad887ef0fe21f8c8de87d509222cd413482e1178a0c940a0c81b1af22f1a08dc32b14da066c0409615028223ac5bf864b178a206c5e389ef02350cbe5698bbc865706d4040432788c64cba16fc2df07810c568098ba08627086450d430387b61d4c8c9863f065a3d7497980b5091a0952180c52525e605dc12a42718e8a058c3a4405581022f1402a8ba10dae555c6be838d11b6151c23187f512da56c202acb61005a0cec1388b7f00aa2cd2138c081178a0bd43f080bb04e10bd62a2833922e22d24ad887812d3a04cc3688add07190156a718054851306d40d98aa114da149c3cd881b16fe2ef45e080bb05121f845b0961522e22e8417481eb15c90a265df94391669046e5de811b154109e627896bc84ef151c4a741a586fe58dc0d24271836a29b20ebd1cf16c106c68759690834b1ac44d6418387063af41c041818686516a0b5c22f00bd054e0448455029f0db41e6409b83be026a080c03704e1001605691d704ee02b40028447003e))))) (q (q (q (ReplayFast.packedGroup 6 0x2b34067841b01fa3862025c04b020101de20d8065062a27ba025cacd009600140718077157d012e00284410036025c0188015157e22d405a80cb009600a2065c44101a6006a018c0e3088204040da8031019603e4ae780db15d103e607c8015088200c4065808501d2046c7668acd15d22bbc20d84c900420e3207cc015088200c40658085020200140718acd15d2036c3c8804b0835036e79581731e0a11ec23e8f2709a23cb2065c101036a005400d80cb028100c608081b501d203ac22080150062006c03a80cb1c4a386c06d8ae9019e38640b3816105b20f4423e873d1c4d036e00280e3011d032e935804d156900c600280e30062023e55f8acd00ef08bc02f80ca806300540428101000a2b34018959f0f2221f4025c021068100c608081b52b9e005404284410161006e00d804b011e05bc03b817505ae03c407c8acd00622afc11782590686036c00280cb020e38d439d88b91c75012e07c8acd00622afc11782590686006c06d8005019e01dc02580ca81f32b340188abf045e09641a1825d0c96006c06d800501f2023c0678a912a122bca07cc031159a097432e81010a92038c55f822f04b20d0c17e9623002a006c0b780772a560e342548e932556401c247886d093624cc1a240db9c5e038c72e40cf854a2b6a025c0050096004c08081b5016223f2025c713003600540259623093e069c434888f019e038c72e84251cf5033e71784251c6901de16e8e4a806304040da8030809705b403b80ce806300c42f7843880630404aa2931d006223f200dc07b11fa040400a81b50036033c018c00f0161006e03d801b011e588c06f80eb1e463ce44a492f71e1600bc0b38f06803701ecb1180df01d605bc0ba8f0b1e0e00bc00d8f2312423ce200dc07b020206d400a88fd019e23cc06f80eb1e7201ecb11816f020e0e2478583cd094e0dbc1c685a3097d005600a801b006223f402595c1020d012e00d8015157e00c40258acd045e096c18382fd06860f0c12280f9008627a406d863f0f3e058207ccacd157e08bc00d80150062012c12d83c30202184480f80f9125611d207ccacd157e08bc00d80150062012c12d830705fa091430880db01ef47ac08040db8fca43ac4fe812705de0a62025c10712ea4dea018cacd157e08bc00a801b020206d40bc804b006203dc18382fd04ae0f0c122881d008a57440b982630532038c06d86af07be286c1c040f7957e2b340258031045e0fe4aa39555065a0c94a789633086251f402382492396515407c404b845e3b1caa2807104920914045832d008e47ac23a40158036015c08080f7009647ac55f8acd045e15dc2b9801500623b1caa282490cc6091423a82fd038500561178549085e551c17e8191002a0fcca1b4031845e097412d96330061059675183a71cf1012e080801b01ee012c57481e90aee5bac0b28209048505961c2835f02c9090e73683a71cfd07a6080856d03d20e641c684bf0412090c23d835f02ce38fa121c5771cf10826072805507123b4a0f4c5772dd5059673980e51db103de22b80f7157e2b342e3822f13d20bf41968475205e504a07bccab23ee092455f404b80360404025854923d62afc566822f01ee05e4aa3830705fa0f0c122819113d657446b4864081ef03dc06f8eb701ee0e240728eb281ef3adc07b80db07dd03de70f8e2106be3892025cabf159a08bc00d8101000a567c069805f051a47cc2318340803704040da800502ca030c00d89cf017e49ac4799579009248bc02f832b019615cc02580d181ee0d02025c00502ca04040da801b06562ba40619579017e23cc917805f019649ac024804d0aee012c16d8ae7058202047bd40cb95222b6c579956315dd012e080832b0aee06d400d80bf05a2090c00281652af223cc917805f085e10a49358049009615244e781e92d2a11d4016838d2826142c234830701961c2414e8208819712fc0b7829504e2350c06880ca85a300140b2832b020206d400d9579017e23cc917805f085e10a4935804b0a92273c3c294d9048e20ac19693f72b825a542c485f1071a12fc2bb857305a205bc1a596090856032a195c165020206d4002801b2af202fc479922f00be49ac024804d009615241f280432b820cac13c856d09720d06b4a838c8657010c080854906560a0408e81e88657010c08081b529b2091c415832d1e9a03e624c82088037006c05a8abe803705941f2810101f2006c20d84571a2627bc1a0810681f30f9404b8029005a0cac07c80fd02f6344c22b8fad020d0f9602094f082cb04040da81650082022c50d88f284c7098c1f28f4306ce3cf21f2c34f070a3ce2131cf411e760dec7a34165820206d400283e501be2afc566822f07da115cb0288f32b220bf41fd856d04c60e340b28407123a0e6457444078c2250e447381e92bad098e2bb856d0c2212fc0b78a1104c616fc9bd43fb82020f941f680df0aee0fc21f9c427247216ca1f8cea11d460e1474443ed820206d455f8acd143610e432e822f0a9223cc1f6959104da010c17e811d03d218342fc95d687db013405843e5820206d41f280eb157e2b341f68f4107123ce21f6c3ed07e23cd41b18f3a87e301541c48f3087cb04040da8e39157e2b341f28e3707da0fbe719835f1c690fb6117840d13d223cc17e959087cb0d9c71a43df9daa3b941d38ee287b3) (q (ReplayFast.packedGroup 6 0x11a40ab813f105a0ba443786f702f615440458bf5053e1d1c6a186cd252247e42f08b18827f055c10a8829101e11ac0148101027e234c04b8a1a827f20a41c088290c920e8c34c813e837b0614014413fa25a43541d3912280f701ec1d1813f1f1a449c86c81bd226105ae0b581d684874b6415342158c220b9400f82148453455c88c838522c105968ab911906be43c202ac16500aa1ecc1d4914880ab0d5402a90e882cb059475042158326158430441e3873a0d9c1a38e6c83a711f48f641cd8d32441a0d6d08b038a41f20c9c611003e469a0b5c39d068e39d20a5c14b02d636dc1aa8c3682d70e741a78c428297052c61e416985c209a4169854702ae078c9c895870aee3b1c166928b0dfa079c02283e105260a1458c41619fb212a488d402791fe009a07ccae1003e1842075d0af210a0d8484840d3810243c2059c5b32ac1018e324910680bb184400f8f10809314947fd4037836a00dc059403f807e034c0758385218900fe86e914106c2440a00fc1930c0a01242e185c10b7a16fc00f90ed22d2411401f93b70ff2223c07c9115042e109483c401f82c2012400f86050b8208a40e981cd0c0601240c9801f0b7a16fc96386050b82170c02e8217042a082c03186151f3a1fe488c888f13be06b415082a522363f649e7816912fa05aa10ac21520e1082e812835f207d074e02481610b86073433381d3100a200430a8f21085e411a0e9c1cd02c201240c9801f08ae1814333820b085e074c4f38975048a3bfa105c0490b8618143018f3f1e420d8c30a8e3d0ff2085c9208f2500d606b41058f4e839b180c02481610326007c30285bf0b7a17042e1805d0b4e43c480b827d039a1fe4333888f21de090c2178f368487432c87892c704860e2c34c897d014a0d5c3a8905b042e08a2121cb3f0e4a1eca105c5890b1a4c1c981820a83a7445c1b18ea8832718140b0804900ba170c2e085bd210a42d40c982171cd60d8c84841938cce42dc217824282c3012402e8161213a16fc2de85c302c201242e085a7227204f486c913d224e11e42be8631237505ae14d8698809304042bb8257020216fc2de805d02c2170c2e086050c06084c09e816b04b6097484990cd224609f413184710932074c1a980492582064c0584263a2460e2c34c425d82d6097410981b504c609c65e883a51795098e13183a5075e09965cb8bdc84c7098cb5d863117dd098e4c08a8884bb12640b9819084b7084c0da813d017e2cdc1a9962701c23b9c318825a84af095c02e81610b8617042de85bf0c061e943cf875b0aee04f484b90d1226a15f488f4257820215dc301879f0b7a170408082130b86058409e82570b7e180c3ad84b104d602fc12e90cd048a3b8a12ec0bf04b615a4122872521a9096e774857d1da9095e080805d02c21704302857720fe424c1af9086848b0fdc59b41d783ae4352121d09120a6403c7ce8f2e845308240f4421586be4182104c2090712015486542099d120d7c73c41e99d421ecc056c3632215017602e82090aee08242de85bf0c0a08540f4832d0159085602e86030f4d017600f805d043e170473c90cb0c0a0e242e082090f660176302822906c6015410482150b86180c2c6905d203618543fc888f00ba4414885842f1e76277c3a882a10bc649c488442298412085410f85c30b7a180c2c682291ca2396c74082430c2908a610a821f0c0a0d7c12282291cbd091610f85c30ff2185472a42298c0a087c104835f0bca01ac44793c30ea208a471c42438ff2223c3338e83085e38d44ef87510542178c74392711d1108a62178e9a841701ac239420982c2087c2e08605032306448668e6f071242fa0f4c9b108b9075e7488055224506460c88e7b06be3a2a0c8c05506c643d20b5c797258d058630283a2829f1cdc083414b9b660d446e841418aee010a08dce9906fe440a07ec3cd0b72041a07ccea7222a0d8c87640eb81a6439a070c26503ae0382074ceef22820fd488e40e39d1628b474c40df81062afa06dd59f163103560fd81f519d6096c20d85b32d7208a2069c3a706be4432068c8270665023e083857707e2023c1c4838f2291033e3c3885e819719f4aba408f9d1244441aa910a80bf185c448404b81be038c74940318a8e45c45048ac480430ddc44384a9094a3f4200dcacd003605ac55f401b8062006c0668005002a00841a04031811e00c4080854900be005402586e907a217ec32b916c8063023c00d805f020200543858547019603340108967156a033caf284fd02de052c1558167006205048ff8373053604f41ec8ad104f63e22010c085004221f2067c70b0a8e259c55a84fd009a0aaa065c70b00da01cc4b384fc811f040422c801480370404002801508b2006c0b6952b071a2afc566944d2d29017e080801500be023c22c80ca811f2b340668101011e005402f816d019e012e025838c819f152422c82ab253e2ad498d843508d20dd42d940cb82da006a047d2e9159901d6036810680bf12fc1c68acd25d2012e00296948063040422080150062053c01884410036012c4e78acd012e038c06a820b011e2b3455f822f00be148c068404b8062110400d80e300ae04040028523159a023c06980cd11f20a3406840318882006c07480eb002a00c4025805702823064080852500ea156c0328e1b06e2110400d80e901d6) (ReplayFast.packedGroup 6 0x4e4016825317a6090c11942538c6e18f4032890508d21cd42d985fd0be508ce42587e10746029c09480bb07fa040c5c5808104660992121c25f22e22d246dd91e5158a250428080c304a610ea095c46306ed003e0b7817904be0c9c0958295001e090c1d883bb09f9090e0bc8106801f05d412f800f039608540958765052618fc193816f02f200ac1dd8242825705bc193817902560bac08382f38b7a278a095c16f064e097c00781cb042a1e7c0bc8629006e0bcc17281070b7a0a8c25f87890c5a22ec19883dd0c4604aa179c53905e5003e007832785d20bc400d400f800a05d40b783270772097c0eb82150eca0a4c2e3800f0c8a187ca0d400f8b8e0e1c007825f03ae08543b682952a6608bc9178204877725ac1e843b982f205bc193825f03ae08543b681750eca0a4c1e681d701ea010c1d8c193097d0c9e0bc825f08ea0ec406f814b008658dc12d8326876305e41e8816f023e506a1d7ca891806070460743a9817e02643f4439f8b7e5ae43a2403f807e19bc888914906be43a2080c101219a43041bd90da8203040487a8361223904061ad839f2201009e013810080930124080421384260402135c26b020107a60f4810087230ec4080438b878e0402128c25102010dde8f98100816302c40804031806204021b1c3bb020101de03b810086af0ee408043518dca0402063c0c702010bd617a810086270c4c0804233846604021a5d00302010d264618100868b24cc080427984f204020c1c18302010d06928810080cb019408041a5834a040210cc21902010ccea1c8100847f08fc080432b95860402011c0230201043e0878100823b0474080414d829a040209cc139020101f603e8100862f2ad40804315950e0402183cad302010bf6430810085bb1ecc08042d98f22040216bca0b02010b4618b8100859323e408042c19436040215ec93f02010aee4168100854f226c080429d9006040214cc80702010a561c8810085275aa4080428d9a9a040213bcd13020109b6655810084c74774080425f8a8e040212ec5490201096e291810084af152c080424b8f2e0402122c45b020108ee22b8100846f1e6c08042278f32040210ac5790201081e2bb810083fb15d408041f98ae604020f0c56f0201075e2938100839714940804181830204020dac25f17bd066608084570a4a18e448040b7953204042a485250eb61dec05b885f1136195c3cf88170b6617ec1b78168816f04043bd875b08ae15240168a97016e28e40cc880302ee01145a48d13154a2a7c3cf95ff066e2a6c8a782ef0366192c2d9877f0d7208ea0d9c9ef020106c60b683d083330404292855b0426028c3148ca5155905ae8f8953e82d30d24080415188b204020a0c631154504fe4de82c8818b0f3c062408f811e0402070cfc7094e424206fc611003e1822064c47526d5027688a838922a101ee0b6820704dd01d62e389f080ab01540cc832d00ea2f7c51d8b6480eb2a940cc81b514e20cb4293854900f632748e48bcb057618a431a844b0a3e2d9403a87e1109602ec1ff8b8307aa0b6c04881cb17b62e9432e94a92ac501ee19c854503321e6c5ed807b0fea236c04e8d7c80f706645b280750fc21e6c5ed81b514e20ce4ad88ac5018601ec0488ba502762f5c09c83a3069a03245e58129020619fc57440c98f3615242938d4d08ae01746db830280f706645c180bb14362f2a03ac199036a0cb451d8bdf067215148b88b492b622b1403a80c328ea201c6be864b17960aec03d879b17b60276b4e86d717ae2e943c1804480f706640da8a7117060c7c64887e7109e147c2258549065a149c8e487750c5218ec1ff83d50876116403d8bdb0d9652d41a692390c1237da03dc1330332149c03e8237025a2e9409d8bd680eb0b6c0488bdb287e2e9202ac1b30331013e174879e808b055c080802b2b9a0854016857308ae3604414804500aa271c809804f0c921a641144055806e02fc55f959f0ab9013e19d89c7202608bc19682bc808b0404015857308ae36040ab81e10a9a2c644e38045065a50dc8e488230cfa0322022cacd02ae040401595cd042a20a422b8b19044e360402a8173050a1a640ab81010056573410a882908ae089c6c0805502e60a1432482288057055c03a804505d257ac03d81010a9a055c02286f7097a1414174855100ea07cc495833d10de078441491eb005607e43a38043041e013a03dc157008a0ba437b8551020209dc03a800f0022045c0b4404f8e8e350c124402b82ae040403a804505d207cc8f586f704ee24ac389802b105200dc150809d02f6010c091804f0e7a191c03d8a0702d603840f891370279027606f807480f70d4c503404580ea055c08081e1105202740bc8083008e011402091eb00f604fc3cf8abf0492266c4d2864e827f055c38189b525d2265203dc075013a011c0b98157042a01ea04ec157042a041a03ac157013a506437b941b2a56017403a409d8202203c13c882902ae027413482e1027e21bc37b8c7f0aa205a40d8817302821cf44aa413f9566040413c8157042a1e7c083832902e605a204ec101101e09e4414813f0f360274045826d04aa0cb455f409d82ae203c09f846b005211a417281d7012e02740a8832d049607f448341d782ae54aa0a8cb190836577209fc80f09e220a401b85030a0215340a8810108d6))) (q (ReplayFast.packedGroup 6 0x5e03f80830112005c06d80290072081c0bc80ab0e921bcc3a58045006e00fc03e82db017e526cacf953a807f022400b808301b6081c0bc803901561d2c0b9818302da034c20d967b2c36515401f40db82da25ea069c1790072005c10380ab0e9605cc0448083030604ac02282b51632088c0ea8290815705b401c8017040e02240418173030602aa066c713019a0372055c21d097e1ccc10b871302ca037405580cd9ef63f3c16e905b08fa09fc20140abad62082a01cc08902da0ec40558039002e081c041807f02da00dcb3d897b0f1a036c01440ab8072005c10381730112020c0c1812b006e192405580cd0c5203ac34c80d3075d02ae0558bd0819b05cc0448083030604ac01c804500fe05b401b80eb12f600a4b3d8469097e192406d80cd0bda22a432980ec819b25740668b6a81db17440f340eb82e6022404181830072005c103817902561924098812301d6073439391108073020c03f803720ee03b401c4131a10a0b7439390e882470d841af9148807300a401c80da8243432c16e80fd870a43a2076c07f010641dc014818702f205cc0ff801703f202240c1812b02da00dc12f83b107c6142c23480db03aa0a6c2e286c5104612fc2f8822281b702fc06d40e79dee3b443938ef8815705b41d8817302562f2c1a68207074a452200bc1730112020c0c1812b008a01fc0b68179006e0014055801701ce03b483b802b0052023413890cd21263e147ed80f1076e2ac45dc89a9026e3b1c154813c81db04ac0768f8517960b1453740ed825609c2073c089074502ae12f811d02e6022404181830256005c5e981790112020c0b981830256005c03a804500fe05b401b8bcb14de57fc5c08b3703aa0dac176825f023a088c0ee85ef23be2f4c0ee825f067a16cc35c8bcb170257fc537409984be07040de80aa807307541928241048d005e04483e70072020c03a803703e2039c10e821f042e04f40dc80ed06ba020407e8d0704921854b0295f72b9e02641d487f90ffa02341238259026247bc19681211e523dac0b680171f7904860908f8504f62d5a090c49f03521c4c3928649075903f6044803700ea020c1f3803903e2039c10e821f01da020459c40ed87ce41fc0768ed50492589a076c13d03725814afb95cf0752023479981311eee00ec760816d0ff2005c7e540e781120f9c01c80e700ea03b403a808903e219bc86840ed811207c41d3866f223d039e04483e7007207c488e80890173433c1af90f6816704041c283a7217d00ae05c802b0b121704ad58179079a037a015c0b9005641dc068807504be03b405985e90f7257940c994d709fa0c2417580e6816703b400280d100ea097c25f84b9263605b413c84690f3e0c2404f956110ee02cc7a69641035609b407e40ed8172034412f829501da12fc25c816f02da11a4362829b0246037c308812103aa2c62091c25f097211a498d862481db0a543aa90770bd2064c30582eb2be2039e0448155079a097c25b88c5053645940e091fe817300ac068812300ea00dc12f817302ce59ec1c584bf09e2140428284690bd249c427e83b1079a170407681b7070e045c97380b911fd00ae83b8075006e097c015815705c214e4169967b071612fc27885010a0614140738173079a17040db89e30f3e0c243b48b711f62088408b82392641039e16982e102ae56acaf8860a81a316dc15e846300ea0a4c1bb85cb01a20dcc0738a2311da17a40ab82ab01da5792073c463059d034623182a3059d01d612f80d100ea039c0d884632b2e5ad4149802d054610140b9814a836301d400786390c7e0a543a981cb000a00dc1ed82650a0a11a496681b3086616cc4e984bf03620d8a007c25f00ea072c10a80d1001e00dc3cf82f30b7a171c31e80431a6205a41a88c17008a0ab2179c25f00ea072c10a80d10f3e0bcc1ed826508d25a8c39a42f38c8646ac17942cb879a0f2c044936a8383072c0c3919480eb0344007862901ce01d40e09637013e0e8c021928317a20b2c1908bda813f0a8c06f850109cd01d607381c1000a097c03a831b0fb6102c25d84b90b7a0c44322816d03ae0cb41e6821522ca10644c88c5b013d0c862e9883e863701d416743118b7a047c32082f38c425582167d67b02da041a151c25f032612e2132c3db0396097c2058265005a04bc285426588160f6c13b81cb01a2097c42f929f2cf628343ed812f0bda055c30981b680eb11a428080e70382034412f95610fb6094c0b6807501120bcc0b4425387a21b0c45f41c18b6e0a4a073c0d1001e097c2e281c104a6096c23182bd08161d9432393e50c824cbc192812701ce0c44b444253934a2cbc119c1d7042907062e280d104ee1d940bb91cd131a1b12018cb4928ea192c01840b7816e2a8a068c23302c6097c08e800f000a00dcae6801b0382034432380b714960c1c5a140b7816e2aba068c1630c5209940bb80d104a602da068ca7b01a21132129c62905460ce409c8307005a094c52b426597aa2a8c537814d0da6034418d41c1ab9a006c119816304be04740078629006e0f9c28e81c10c8e295c53d8263045e099401888c70eba58043458a6329ba41dc0ea82cf231d09961f386470c52070428e864b205e515429b8945064205cc121c36b14c508ce31482a302c6097c08e8005006e2fcc53c8aad06722d045788b6d045e) (q (ReplayFast.packedGroup 6 0xe4c0348fb30cda3eda01ecf651ea63d9c03483c107090036000816d002e000cb3d846909e223b44bd84bf02f205cc022886f04de26d438283c510fa01d41c5800d272255d43bc879e801b173c6f59165015e0c02000c02702da005c001967b08d2141428184bf0da223b40e2897b008e05e40b98005093e262c03888f72a920b0c045925500520a8438195cd046a01d40469465053600f400687270bae069c434924107260004034805f124604f43368faa80bf3d440f78f56801b127c0068f991ec21c9413e8a9d12fe2e7a006c00d1f52410403480f10e4a0f4a006c27b001a3fac01fc72508fa2e6a01ec03d1fc23e3c81a800d80d203c4006403d807a3d7c7ca827d041900f62eb803d1f4e3f9c01d81ee807b01a403140278022000c0b6801711da07140bc8173093e009c01e904d1eda3efc844909f11ee03c403485d70542017a01ec16d002e000c4bd802710fa0234008967b0a0a23b40e284bf06b205e40b9849f007a06b48278f6f1f82262c47b80f100d2402c150800d882e06e401d800c807b05b400b800312f6009c43e80112cf611a42828503097e23b40bc8173007a41247b4898b11ee552416190052b9a08d4a32829b211e1c8423e8283173500f60b680170006009c1e2807512f621f400888ed02f205cc24f85d7007a23dc150803f09a201ac84c8fc51ee2394c0348f9e80d70efc0348fbd0cda3f0a01fc3c5007d00f61e2904b0cda4142013c011000605b400b88ed038a05e402288f7209a41241c2904e802305b400188ed038a05e4008803d00de009c1b38385062a42ba013c06f007a17940358011037605b400b800311da07144bd817902e6127c1e2887d072601d441a883723de06bc03d80271f8101ee24f85e500d60e4c41b91ef034e0f140e283bf007e1344858866d250500fe01f8048804f02340e28f6f01e211f43d690ab007613440138083201501be01e85e500d600440b68017000625ec24f8015078a21f41c98075106e20ec8f7880b034e1c943938889078a23b40e28feb00de134201ec003002e011c0b9803d00cf0e44a7882c0807b00f4008800302da005c47681c512f605cc24f83c510fa01d40338fd51fae1c9c2ec85a902d6069a033c08d078a06ec47681c5093e019c152807b1efe03c420b83d30fae1c943d6910f00761344013901d010702bc6f5407b8e4e4a941eb81a6807b00440b6800311da011c1ac817902e63da47dd81ad007a0f1403a90870cda4232037c027007f02bc55f403da1d645ec80289d7211d004600b800302da05e40b980112112011c12f849f007a022c03781c522f63f4c7be9101255e441a01ec4ed1fa6044c7be40118006011c00b816d02f205cc47681c500223f8401e83c500ea3f6c3368fe2807b23b4875917b12720a6c56840118bca01ac24f8011072a0a9441d880b26b10046001816d11da07140bc909f00220f1403a90930cda4282008c1c5213e0dec84982072151000e00b816d02f200fc03d800b040e0044001803d010a0d847f482a50106427a042c16d007e00440018085054a3f4a042c179007e422201ec0030022002c103807b007e05b40bc8173093e25ec43e808d007a3f4c1529088807b06ec03585e5072620d401e82a51fd100f67b68fbf007a03c43d640038016081c001803f20e100460058207000600fc838800b040e00fc0b68fe90016081c03d81730256004402282770f91020e28384be8023019c0dd800b00f600fc0b6817902e6127c1e4897b10fa02340088f6d1efa3e3c2f283931a1e4a92008c03d0d9d002e0b6941b00ea000c01f801702da05e401b8213010605a40228011074657dc1a9800a810705b4041838b0e6e12fa041c5e7002e05b404f89e3010a59ec25f952b0b160e2c27885030f0e2744330400b93522b7a001c01702da000c784952b002e05b447b81510089000e0b9816d002e23dc0ae804510fa02341d982a100f600fc0bc849f00063e4c8518fe5097e44142f880690105000e0b6801711ee05cc0ae804510fa0ecc150807100f600fc0958179093e12fcb3d95cd0da255242f882c3057e1bf422f85030016000c8448f6d00d21774031c0f100bf4b141c9400b846a2afc9e681c307b219247f34003846a0234038800300d22afc9e681c307b2018a001c2a101063df42ee8393106a20dc8e388012546050c005800301e602ac7af85bb1c060da428b80b31f2a121475288530b8a19ec02f8f9081673d7c13e81d0815725dc1e582071f2d020e01e80f102861f5c95187d10f5a20dc50e858303720e4c80d820f220d01ee01f801702da05e40b9849f21023f347bc80f1010602ac47b8045218201ec03490df028617749518837072501ee05580171e1201ea055c16d002e00fc0bc9081010605cc7bc8fcd01e2127c82c806702861f7440481ec81073f3415082a511ee416203dc957007e0b7200ac017008a005201fc03f02d205b44bd803f2cf613c425f801702f200dc12f85e9079201d410a873713c64be404185390f3e0b5c135822b00f5020e01f83c902da12fcb3d84f104be085439b850108d249c4ab0403f82da12fc00b8507007e081c03fc07f069e02ca03fc0b906ce0d1c861403f82da59ec278825f042a00e6090812300330e9c8884011802200640454017802e08ec03f8017010605b403a967b12f623fc01480970581) (ReplayFast.packedGroup 6 0x500c46391712bfe2e0496f838d02a200aa04ac005154600dc5378bd3166e2f2caff8b81064a024c5e89403118e45c4a298103012a23945d192df071a0004055c15107a1025601b8a6f17a61484191809317a22f2ca0188cf0f82063c05195ff1702514c0818b37165e2b9c17585d4812702ac0308bd502c60e3415d8ba3044e04ec074816f006e29bc5e98521064601845ea82bb1746058c1c692df0fde45cc3af868b066a150c09d930d02062cdc113874b0e8a0e7c08780dd0dda1834adf836b1701018601b8a6f17a60c8c290874d02fa26ac0028aa3166e2d8c03080b3029a0e34aab8ba305d201e419d830d1702024c3f088c722fe06343af81030d1609fc04a81c901ad024e19c854522e22d2415b8ac52b621e04a3a80930c3a1ec40d140d782322b1c174822f064614843f088c7031e1d840518629049a567ca8e82ff28ae0ac41be8028812b096c19c8545064614843a6817d09321254345845f29be45f40828109118e45c45a48847056e2b14a3a80950c360842059c061000a2a8c01b8b6314de2f4c59b8339064614845e595ff17020bbc0598207061a2e8caab838d0272035c4a580cc81af0004018840902f503360b68014816700dc5378bd3000a2f2caff8b81166e2a8c0598b63067204e4153838d09ea555c26b8ba28167000c4a5809b82da01a2030c03714de2f4c0028b3715460ce43bd89ab17a21e7c030809b071a2e0409c814d074609c4001894b224e05b40f4409987b608ec12e843703960f4418b83712cf64a7c2f4807301ae0262029c1b307b608ec12e84370396041c00a85e70b82014c0f387db0841020e57489dd15cd01ae0b6800280cb081c0014053809a0c62028c15101a1011e19c81388033072c153400b8eae11b40324003808e0064005804700a2000c1c6808300d6085c023800b00a2000c1c6808303261ccc0b2806b043a05e407080e9019a014cb6780ea8107011c1cb8083016503860b980508017011c028800b071a0e8c4b8404780a2011c0b9827904ee0942023c23b00a200041c6817902e6011c074843d23ee0e0c1c0858d0b9611c4114874b01c203ac1cd84a9094e2dac88d91cf2af607d457740eba07e26847cb40e181d2014c83891491f2e4abc854405381d20e641cd84a701c24184522902480a301bc02880531d4245241c7910a80a701441f8835507124442028c069278a5bac028806901d2129c1c683b1097e23b439d81f32c9d014607480eb221601a402880531f064094079838d016603b40c940f381d20ec425f80ed8e66275c88c40eb80d208ec21e40e981d23f7c11d80e91fbe05447f480eb1fda0e147ec40eb81d23f7c07583c91b863f3c7f4835f1fb103ae0748fdf02a2393c7f483891fb103a613b80e90ce63fb2074c44104ba19c43358ff11fe608cc08f4083895e12947f440398076081c04182070071038e01f803c81b7079c39a951c81af04541b7802c802b0f3400a40d3ac82267a055c00515450046055812504be004205cc179059902ce0b0910a81631c2c19d928b0b2201fc0ca406b879217a4035860c815b064c02e93a88157097c095837900230044954409d92ce4cca041c0832215018629083230e9a150c0bf86d50672077c9f7969d11d2235c46d87e305f61fd403081a08033020c88580192195020e0918082811b49ac058408b802a08b408340858002010a041c0fd21c901fe38585ed0e0e1a14163407b88ca19f41a4407780fe01dc03d837f0712447a03fc07700f643e41ce811a80f701dc7408e8f06ce046a03bc077040e027203bc2071d4d01c60e5823b25e5005e00b912480df01bc0388e8906ce3a52038c39d071243fa037d1271d420dfc885406b8b125ae406f4069841243940568ea080cf097410a40639afa2a6201fc20700ea081c0f0803f00ce0174031801527ce58dc06f84750eca59ca033c207007e16f40f082370fb61902031c03f0b7a276c10383a3071a05b4010405f800a035a01fc20700760ae4047403d840e00f41a991f700be03a4031806706f600fa01ec3a3007a01741038677223d00f6103803b23ee00f2033cedf06f63bba02fcdc323ee081c071805f00c73b8c12480372c4d017e08d837f07ea3b7a01fc3f5220500f61248b36807701fc0804027805a0054002804103960b04979806d24fa16f40978076802b06440f18191002a39c41ad8e7c802f081c8ac401583220dfc1d090c08023097c15584b70381003612f82ab096e061c127400182e605b400b800311da12fcb3d897b0a0614142348011004e000400a83c510fa01d4006803d203641742768f7d11ee5524161803b0542573411a81ef28ca441a01ec017000605b44768015078a25ec43e8075001a000401380112cf611a42828503038a12fc0bc8173093e00f447b954905860a84ae6823528ca0a6c01f901d1eb6408439381d2807f017c7bf910f04f600fa02fc72712463e0413e8ad8807b417c7b18ff90e4e48dc8fa81a6801b37ac8b280af009100060018017008e05cc033849f02e605b4001801711da07140088027000200f4006967b08d225ec25f8037078a21f403a838b011a017c83590690cda418a02fc05f20ca3ed4031857b0b021774839927125021c4c83a81a704fe11f40e7406381e201a47298835106e47bc0d78925147a042c3d6405f8e4e175c0d388692482)))) (q (q (ReplayFast.packedGroup 6 0x147c0bf8bf10e9e15145b58065171202ec3f09171169256c46be8969071a12b442383d529550196117832d0ea6135c5d59557071a011c3ec830f01e6081c04f808480c30cb41ab863f17e209b414c80a315de2dac3f0869f23a22eac0ea955717120e349bf817717b5013e59f803184ba006c0eb8237023a00c411d82a7017e01262af809080630cac199823703ae0a9c0d2809a805b097400d81d715560b6c11b811d08822a5c19583330182015401183b5136618a43f3884f07fa0a9c040401b803600b45558aad172e2a8c0188105155d00c65cb8aa3152e1dec018838d0476012405180b5015e32d465287e10fd618a45a488d12d1645f454c868b061a051c54d86eb0dea57fc55280a915da036a024c38d0ef62e5c55181cb152e0a7406e8a9116925a2c54c81fb0b661a02018c77b172e02da016c01b009e2fbc003806117e62db403280010062011c3f0832700de07f40168093026a147c05d89fb1716134c00a402d84ba00b403a83db02ee09b40388af1083a2f7487580a32cbe013428d81f7009227ea032c06117e62db41c681c715e21a7c5a0406185b22db2027c01b172e008c183801b172e008c030804e8023034400882070211018600081cb047609dc0bb81b104da01c4051804d196a1fac468917d00c20b245a18af3089a02bc1858029029e5062030c68b07b62fc434c8027060a03fa027c01b172e008c0e5838d0a8608ec13b829d22e24b7c030806517e22d0c0278af316de2fa419d822f01aa067a032c227167e2bbc07e8b6a80c32eac1648bae803729dc51c8a79003629bc030810514f5018652b8a3d00c20e34aab8a690d3e292a030c25d147a0a64463823b07b6295c0e58177008e06c4538802d04da01c46ff841d009a4d0c53182310b1a292c192813e803729e41f380650a3a18c453d8061071a0004ae6804700ee00fc32380030266059cad887ef22e61d74b00801b0d16090a030ca7900ca29ec52b955714d20184468960114960c34531404180820232080c2fd16d5026e153809a81e7075c15380f30137026c00140d38b5e060204bc1510202034400080d280bf10bc00a40498052108c04b804880775834943803a804f08ec02f810b09c603dc013803a8217072c11d82c903660174083405f80e209b4b2f808f04da0b040d9809700da197c02f408784ba1d4c11d83db039601c40438303091a264c18940879b66021c332866d1bb601746e840fb84ee08ec1ed88cb113a0db402880fb0eca12640b892cc821309741a28002820b089c13b40d585ce035207dc25b01f504060a8820481ff054431240fd8496052207ac1cb0ae100d611d803481e7075c07a40ed82a2506a075c15110ed03a60eb87c480770f2c01d40e182a210e206fc1512ac1037611d8d30818b08ec7ae400b830a002a060c1d70d3902b60eb89fe81233bdc001816d1c520e24770401d803a019616c8a56803b28f452586310a3a1d6c175801d14d22acc13480a51e26024434588d10eb900761318a4b03aa0bac22586310a3a0f9c19a801d2a4e1a2c3ae88c711a245c404880650719007619a8a7714e20074475875d071a231c8b8806481231fdc131875525be29a452b84d7149501f61038ee680cb058c53b806502660674061944d14ad01960b1806502a223b4000802b0e86267a032c00307620d3401f8207225100263f587f7014e3244094851f017627ec18e81032c7a2db45c5826909ae0b8400440618fd652c41f38a57147a292c03c955714d1014631f82f8804700dc537803d0ea6008c14a800517aa2a8c0288bd116c601845e5807d174602440568b810652030403240ad837e565441e838c812301f45d18061179600f4011829517aa0014551803716c629bc17b82e503ea2e044e18a1e80fb008c01e800515460a545ea805117a2555c36b897f07190196194875301220b84134822503ca45941404061966e00f4011829517aa01440028aa301a20e34aab8ba316c61a7c5734051807a008c12e811c80472b9c01e815100a20a5c551802317aa151403040238496008c0b180ad00020b44062406182a2014414b8aa3008a2e8c19a8037007a29bc03082db047e2e045e595950fc245c40d08133025a01f459b406182a2014414b8aa3008a2e8c19a8bd10dae35f446d87f5034204cc0324051800a2a8c1c68151006e00f40eb8a6f00a22f540308bd1046e0b6c1788b8101ba2e8cb0a8bcb01fe0cccaf195e908ca16b438840dd807a08dc0eb8b370d3a50c403e86350bfa155a030c339007a075ca13955711b62d8c5d187f505ca081c0f54051807a0bf45b1403d80a20e3406f803d08e200dc5378bd3166e024c5e883230a420014551854300c22e8c20f83351702065c0708ae680c30374573405180c200f4049805081c30bac0ea94d481bf00f40498bd117a600dc5378103024e537c3498b8081bb2cdc03c8b6280c32cdc0498bd100c22f5406b80df0c2236945b140d7869a0e8c059839b071a0256000808e807b024c5e8806117aa00dc5378bd3064614845e59403119e1f040c780a3012a0e8c1a68271007a02ce88e8207229100f606f80ad08ea00f204ac03714de2f4c290832301262f445e59403119e1f040c780a32bfe2e04a298103166e01845ea8257012a07640598ba3067e0b7cab340b3812a0014551803714de2f4c0498bd11796) (q (ReplayFast.packedGroup 6 0x4e009816f0041004e001801b004e13240028aa504b6019c0168039011a006c001800709922a9401b879f01f6000c00d84c9154a127c003800b0bfe007c01e804b006a3d140099641017a195c50b403d8036000c01dc6d5155d00e6001808d0036009c2648005154a001c12d80670f3e03ec016803702f6049401a871f09523ef201ace93009603947a2926b1dd500b60b68020804f0e3414b808d071a001c07584bf253e01cc98d846b08d2037c008800104a6014c32b809680234c6c94f8469097e05b407f40078022001c046801103260e8c010802724220332013c01b011a00440c983a30042096c015806702da0e34045839b01c5004600d80110056009a008c01b0006001455283a50021009e1c6839b0021007616b849d20464a2200ac0bf0abe3b8a007c24514990036046870b02b64492005c003000a2a42001c0370005001e046804c8007001c52b800b0006473c32f834325d21d54007815101da00040fe802d001a00541ba88ba801f023400d806f01ad000e00d800f02a2081c0228003026629ecad887f511b635f436b8a68801f003c0238a7a801f023400d80d1069a0e8c04f83ab0165002e0038a57001e0d44046827714ae002c51e879f01f6006c046838d14f629c419c86d52aae508426494cb14d2030c099833b03ea0b94146807f053d003e0038a57001605441c6801d14f6555c534800f0d3e28f2007c0bf001e00d200ec01b14de295c005838d05fa197c53c801d1496038453180c3082629a403c8a3c8017023400d838d069a0e8c1cd80b300ba064c0d992e90016081c8ac86d514f5002e00d808d071a0e6c02091270146038a004c177004d001e0038009003606240058039071a0b040619421062608ec0d9803b052a2d0a01cc08d0476027c04a400b801606242af83a3017e0244125803f1b0209d4773400b831202fc024808d0f3e2d0c0c4855f166e147c00588d70fc6063c18e8d8100c1002e00d969d1afa0e3436b804516590026003815100120a5400580471685002e0c480070012002c05f8151052a003c5a1803580360e3471194208017002c007c089157d002e58c82770012003c3b2863302a20a5434d80fb0582006c0a88075071a030ca108af30d86002c20d83712a2a03dc145803505ca07d4110403580360e34a1081b511d62eba007c189062500260468189001202fc13b879f001e0864146865f1631003e004808d02a24a340af82ca8013002413681890abe01dc01e4009811a228432381cb04ee00d43cf4007801e00e400381590079001e02a800f007200f400d8b97007205440048047000e2fcc29c8bad00520a1c5c5400980362e5c01c80a500122374b4e8bf300ae006c04692e9007202940c493cf175a569420f864100a22e2a02bc65f172e1a0457840558036003c01c805507360e9402b80a4800f02340034057811a008c003c19b172e2f7400380d080ab003c02a4051845e014202ac01b0046029c1d180390312066c1a68b970166001c046809f008100e602b832d00c2008c0538207007201ac10380c100aa409c0344055840e3bda01cc01b011a081c3a9839b074a0e3402a8463054600e4476816f01cd018604681d70312008c03380a7007e0b5c020809f00562464042404180360e8c1c6839b1dc60104045405780360cb43a98151052a008c0538057071a018402a806516de01b405d841f0fce2ebc427807105ae547435e86ab043616cc100827280e3112c314863b07fa0d64579828911ea1a02036cb8d16062bca032c01b03ae0a9c3a98151052a0e3403080550a86029c28f817f0e9e0ce417a86d52aae5084b4e87e10186235c46d892903161fd408192bd02660194070865d0bde17b42f38b590172041a032c08d065a019422f8465270e210ca08882301de0b5c1f483eb0912435a032c08d028a0d245aa932311f5018600d817f11d606fc03083392842098406183d5068101865d78b8d09ae2dba02bc023014e054414a804700ea00ac014800117be005416b8b8d089603a4611859c80a35364a26402b811a0342014c08d000200ac055400f801e09da008c01b07460eda007c01b011a27840e5800f005218fc8c98071018a2b2c008838d0736021a014c08d001e1e7c01380290366009c0e580dd112a015c0304029811a076c1ed823b016a02bc018802900ba0b04036808e801f02341ed823b13c2072c0cd80510f3e020c032800f01be23c407a80c50f0e06aa032c08d00a21e7c4f080650719020e05a837101ed01960328af102a6006c5ee81bf11d62e2c5d684d716d9019600d823b07ce0a7442280c722e2020c96f8b65191a2e92028c08d039618fc06280af00e20dc41ed80510332464c125806504760b0406180930002080c055802b0159024e046838d15e6022404e801b17be12d40df8baf171a036408b828480cb006c0328047071a508406182c080cb023400d81cb0ef61e7c31f80c5016a01c48c9832d0476278412a806500220e3436a942107363784061902305190236389801a8103146c0c6885b090d013602e81b28073118c12d8a232cf600e4026800c80fb07d4058948c8037001400d40778c8e09d4225807d1df9008601080a080df097407c406584ba0c0a030c25d1331013e12e848c8063097421a402d84ba45b200dc037003600b40188a77009e0184080825d17a2) (ReplayFast.packedGroup 4 0x4c54d80bb0fc22d240318a970d02002a006c01b0006023401b8a39003e2a8c5cb8aad03ae0e34225801700ce1d4c1da80151b664494771800d065a0b8c00e823d26464c841599283153209cc19783bd1429005e0a8801b011a0d341cd80b30326005a00fc23b011a006c00181cb155e0e342a08037147205f43a7800700ce1e7c07d8aa50a36118426481b30c96100446b885510860f5454b91930c7e1a2c3b8834a802700ac00d808d04b6019c3c3879f000e1c2c811883305c62304144807b06760dcc0ba816700fe4a0c03e932c801f006c0018007004e13240028aa500260a540078717003e00848be8845119e1f04a588aa28043000c556401f8006098a007c0030036004c14a8027099200145528007005a3a4c007801f07ce0db486b803306ca20c43e6802500b23d1402f83db0061007e01b8021003e008c07793e301a6012c01a96411e89008e0018aa3000618c45564021811a000c0648a950dba2a4a007c08d0006006c01384c9000a2a94003825b00ce00b47498dc913c2003c01040138006006c046802709920014552800704b6019c01689e10f3e03ec01e8dc91d26004c010d09b008644bc0b7817506b21c847ee8f8b22761284251804f07aa000c078802f00b6371c6e58037000e00943e387d10222008c1da851f1091))) (q (ReplayFast.packedGroup 3 0x2c1c686d12b962a7a006c003155d002e00d8003007600060018aaf001600040068151000600dc51c8aa3172e2ab40228a9f066e003c54d83290fb2081c079400f8006006c05d828705aa099c3f08aa5102a0abc09988ec801b08ec000c08d0006006c00580371472001c0688001154a00342258029062e2a8c04c8a9b06b2117c18f8695021a0202006c08d0006002c03a8007001e004c006879f155a00640a091388027000c54b400f801e4492006c08d000e000403a80d1065a0b5c014808d0cfa1b2c06585bf0085002e0468003003600dc51c8aaf071a007c551844b172e2ab400b800d0992003c552870b051e) (q (ReplayFast.packedGroup 1 0x2a8c01b8001001628e417e8b971559002e0018a98800f0e3400d80030476001c42280c71549002600080090032033c00840018036000c000800d0dae) (ReplayFast.packedGroup 0 0xa000c00080371472002c00682fd0012001c556400d8006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38794 : (runProg 6 (evenMask 217) (s38794,get4 s38794 0) p38794).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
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
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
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
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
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
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 58] [12] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 58] [60] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 53] [12] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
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
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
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
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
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
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h24 h56 h64 h76 h80 h96 h99 h103 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u23 := (R u56 (R u24 (R u8 Z1211 8) 24) 56)
  have u22 := (R u56 (R u24 (R u8 Z1217 8) 24) 56)
  have u20 := (R u56 (R u24 (R u8 Z1220 8) 24) 56)
  have u32 := (R u56 (R u24 (R u8 Z1221 8) 24) 56)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s38794 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3496,(R Z7500 u64 64),(R u1 Z3 1)⟩,⟨Z980,Z4616,Z980,Z980⟩,⟨Z1950,Z5797,Z1950,Z1950⟩,⟨Z2668,Z6680,Z2668,Z2668⟩⟩,⟨⟨(R u76 Z176 76),Z3758,(R Z7690 u108 108),(R u76 Z176 76)⟩,⟨Z1326,Z5162,Z1326,Z1326⟩,⟨Z2157,Z6090,Z2157,Z2157⟩,⟨(R u113 Z2928 113),(R Z6851 u99 99),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z455,(R (R Z4211 u32 32) u96 96),(R (R Z7776 u99 99) u108 108),Z455⟩,⟨(R u93 Z1486 93),(R Z5383 u20 20),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2322 109),(R Z6292 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3043,(R Z7035 u64 64),Z3043,Z3043⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4463,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1760,(R (R Z5599 u32 32) u96 96),Z1760,Z1760⟩,⟨(R u49 Z2496 49),Z6554,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3234 u64 64),(R Z7262 u99 99),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3591,(R Z7536 u99 99),(R u65 Z28 65)⟩,⟨(R Z1036 u88 88),Z4687,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1974,Z5966,Z1974,Z1974⟩,⟨(R u113 Z2713 113),(R Z6722 u99 99),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z244,Z3818,(R Z7713 u108 108),Z244⟩,⟨Z1360,(R (R Z5258 u32 32) u96 96),Z1360,Z1360⟩,⟨Z2193,(R Z6136 u99 99),Z2193,Z2193⟩,⟨Z2970,(R (R Z6868 u64 64) u108 108),Z2970,Z2970⟩⟩,⟨⟨(R u76 Z498 76),(R (R Z4254 u20 20) u22 22),(R Z7799 u108 108),(R u76 Z498 76)⟩,⟨(R u29 Z1507 29),(R Z5434 u22 22),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2339 45),Z6396,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3066,(R Z7094 u64 64),Z3066,Z3066⟩⟩,⟨⟨(R Z747 u16 16),Z4512,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1823,(R (R Z5653 u32 32) u96 96),Z1823,Z1823⟩,⟨(R u113 Z2518 113),(R Z6582 u99 99),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3313 u96 96),Z7310,(R Z3313 u96 96),(R Z3313 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3656,Z7554,(R u65 Z62 65)⟩,⟨Z1140,(R Z5081 u20 20),Z1140,Z1140⟩,⟨Z2030,(R Z6004 u108 108),Z2030,Z2030⟩,⟨(R Z2781 u120 120),Z6756,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z299 u72 72),Z3861,(R (R Z7734 u99 99) u108 108),(R Z299 u72 72)⟩,⟨Z1402,(R (R Z5317 u20 20) u22 22),Z1402,Z1402⟩,⟨(R (R Z2240 u99 99) u108 108),Z6196,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z2991,(R Z6952 u108 108),Z2991,Z2991⟩⟩,⟨⟨(R Z535 u12 12),(R (R Z4316 u22 22) u23 23),(R Z7818 u108 108),(R Z535 u12 12)⟩,⟨(R u93 Z1593 93),(R (R (R Z5462 u22 22) u32 32) u96 96),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2394 45),Z6440,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3093,(R Z7145 u108 108),Z3093,Z3093⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4535 u32 32) u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1839,(R (R Z5711 u32 32) u96 96),Z1839,Z1839⟩,⟨(R u113 Z2551 113),Z6616,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3337,Z7347,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3719,(R (R Z7604 u64 64) u99 99),(R u1 Z99 1)⟩,⟨(R Z1199 u88 88),Z5115,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u45 Z2084 45),Z6038,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2835 u120 120),(R Z6817 u64 64),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u8 Z360 8),Z3946,(R Z7751 u108 108),(R u8 Z360 8)⟩,⟨(R u76 Z1442 76),(R Z5357 u20 20),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R Z2268 u12 12),Z6244,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3018,(R (R Z7008 u64 64) u99 99),Z3018,Z3018⟩⟩,⟨⟨Z556,(R (R (R Z4377 u23 23) u32 32) u96 96),(R Z7841 u64 64),Z556⟩,⟨Z1730,(R (R (R Z5532 u23 23) u32 32) u96 96),Z1730,Z1730⟩,⟨(R Z2457 u16 16),Z6526,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3182 u64 64),Z7209,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z927,Z4568,Z927,Z927⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5738 u32 32) u96 96),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2589 49),(R Z6646 u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3451,(R Z7377 u108 108),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3505,(R Z7515 u108 108),(R u1 Z11 1)⟩,⟨Z986,Z4655,Z986,Z986⟩,⟨Z1961,Z5840,Z1961,Z1961⟩,⟨(R Z2675 u120 120),Z6692,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R u76 Z187 76),Z3762,(R (R Z7698 u99 99) u108 108),(R u76 Z187 76)⟩,⟨Z1342,Z5175,Z1342,Z1342⟩,⟨Z2170,(R Z6100 u64 64),Z2170,Z2170⟩,⟨Z2942,(R (R Z6855 u64 64) u99 99),Z2942,Z2942⟩⟩,⟨⟨Z476,Z4219,(R (R Z7780 u99 99) u108 108),Z476⟩,⟨(R u93 Z1490 93),(R Z5389 u20 20),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2326 109),Z6364,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3047,Z7054,Z3047,Z3047⟩⟩,⟨⟨Z671,(R (R Z4471 u32 32) u96 96),Z671,Z671⟩,⟨Z1773,(R (R Z5605 u32 32) u96 96),Z1773,Z1773⟩,⟨(R u113 Z2506 113),(R Z6565 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3244,Z7269,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3632,Z7540,(R u65 Z34 65)⟩,⟨(R Z1040 u88 88),Z4703,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u103 Z2007 103),Z5980,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2734,(R Z6730 u64 64),Z2734,Z2734⟩⟩,⟨⟨Z265,Z3829,(R (R Z7717 u64 64) u108 108),Z265⟩,⟨Z1370,(R (R Z5263 u32 32) u96 96),Z1370,Z1370⟩,⟨Z2199,Z6148,Z2199,Z2199⟩,⟨Z2976,(R Z6880 u64 64),Z2976,Z2976⟩⟩,⟨⟨Z502,(R (R (R Z4272 u20 20) u32 32) u96 96),Z7803,Z502⟩,⟨(R u93 Z1533 93),(R Z5441 u22 22),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2359 109),Z6410,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R Z3073 u64 64),Z7120,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4516 u32 32) u96 96),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1827,(R (R Z5658 u32 32) u96 96),Z1827,Z1827⟩,⟨(R u49 Z2523 49),(R Z6592 u99 99),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3317,Z7314,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3670,(R Z7579 u99 99),(R u65 Z66 65)⟩,⟨(R Z1144 u88 88),(R Z5090 u22 22),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u8 Z2045 8),Z6012,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R Z2786 u120 120),(R Z6770 u99 99),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z340,Z3874,(R Z7739 u99 99),Z340⟩,⟨Z1408,(R (R Z5326 u20 20) u22 22),Z1408,Z1408⟩,⟨Z2245,(R Z6206 u108 108),Z2245,Z2245⟩,⟨Z2995,Z6982,Z2995,Z2995⟩⟩,⟨⟨(R u76 Z541 76),(R Z4330 u22 22),(R (R Z7822 u64 64) u108 108),(R u76 Z541 76)⟩,⟨Z1659,(R Z5478 u22 22),Z1659,Z1659⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6494,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R Z3103 u108 108),(R Z7154 u108 108),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z883,(R (R Z4544 u32 32) u96 96),Z883,Z883⟩,⟨Z1863,(R (R Z5716 u32 32) u96 96),Z1863,Z1863⟩,⟨(R u113 Z2555 113),Z6622,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3355,(R Z7353 u99 99),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3725,(R Z7612 u108 108),(R u1 Z103 1)⟩,⟨(R u93 Z1281 93),(R (R Z5127 u32 32) u96 96),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2121 109),Z6058,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u56 (R u24 Z2847 24) 56),(R Z6832 u108 108),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),(R Z4132 u22 22),(R Z7758 u64 64),(R u24 (R u8 Z369 8) 24)⟩,⟨(R u76 Z1449 76),(R (R (R Z5366 u20 20) u32 32) u96 96),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u45 Z2302 45),Z6256,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3028,Z7013,Z3028,Z3028⟩⟩,⟨⟨(R u76 Z593 76),(R Z4387 u23 23),(R Z7847 u64 64),(R u76 Z593 76)⟩,⟨Z1736,(R (R (R Z5537 u23 23) u32 32) u96 96),Z1736,Z1736⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6534 u99 99),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3197,(R Z7239 u99 99),Z3197,Z3197⟩⟩,⟨⟨Z934,Z4587,Z934,Z934⟩,⟨Z1927,(R (R Z5744 u32 32) u96 96),Z1927,Z1927⟩,⟨(R u113 Z2603 113),(R (R Z6652 u64 64) u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3456,(R (R Z7382 u64 64) u108 108),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3525,(R Z7522 u99 99),(R u65 Z20 65)⟩,⟨Z1019,Z4667,Z1019,Z1019⟩,⟨Z1965,Z5851,Z1965,Z1965⟩,⟨(R Z2679 u120 120),(R Z6708 u64 64),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R u1 Z201 1),Z3767,(R (R Z7704 u64 64) u99 99),(R u1 Z201 1)⟩,⟨Z1351,(R (R (R Z5197 u20 20) u32 32) u96 96),Z1351,Z1351⟩,⟨Z2182,Z6114,Z2182,Z2182⟩,⟨Z2958,Z6860,Z2958,Z2958⟩⟩,⟨⟨(R Z481 u12 12),Z4231,(R (R Z7786 u64 64) u99 99),(R Z481 u12 12)⟩,⟨(R u93 Z1494 93),(R Z5402 u20 20),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2331 45),Z6372,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3051,Z7085,Z3051,Z3051⟩⟩,⟨⟨Z696,Z4480,Z696,Z696⟩,⟨(R Z1788 u39 39),Z5612,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2510 113),(R Z6569 u99 99),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3261,(R Z7273 u108 108),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3641,Z7544,(R u1 Z38 1)⟩,⟨(R u93 Z1076 93),Z4727,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z2019 103),Z5992,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u56 Z2748 56),Z6737,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z290,Z3843,Z7724,Z290⟩,⟨Z1386,Z5282,Z1386,Z1386⟩,⟨Z2210,Z6170,Z2210,Z2210⟩,⟨Z2983,Z6890,Z2983,Z2983⟩⟩,⟨⟨Z510,(R Z4280 u20 20),(R Z7807 u64 64),Z510⟩,⟨(R Z1552 u96 96),(R Z5448 u22 22),(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u109 Z2363 109),Z6418,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3079,(R Z7128 u99 99),Z3079,Z3079⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R (R Z4520 u32 32) u96 96),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨Z1831,Z5666,Z1831,Z1831⟩,⟨(R u49 Z2527 49),(R (R Z6600 u64 64) u99 99),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3323,(R Z7323 u99 99),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3677,Z7583,(R u65 Z70 65)⟩,⟨Z1186,(R Z5096 u22 22),Z1186,Z1186⟩,⟨(R u56 (R u8 Z2049 8) 56),Z6020,(R u56 (R u8 Z2049 8) 56),(R u56 (R u8 Z2049 8) 56)⟩,⟨(R (R Z2813 u23 23) u39 39),(R Z6797 u99 99),(R (R Z2813 u23 23) u39 39),(R (R Z2813 u23 23) u39 39)⟩⟩,⟨⟨(R u103 Z344 103),Z3879,Z7743,(R u103 Z344 103)⟩,⟨Z1412,(R (R (R Z5341 u20 20) u32 32) u96 96),Z1412,Z1412⟩,⟨Z2253,Z6214,Z2253,Z2253⟩,⟨Z2999,(R Z6991 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u76 Z545 76),(R Z4342 u22 22),(R (R Z7826 u64 64) u108 108),(R u76 Z545 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5492 u22 22),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2421 109),Z6502,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7174,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z4548 u32 32) u96 96),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R (R Z1869 u99 99) u108 108),(R (R Z5722 u32 32) u96 96),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨Z2574,(R Z6630 u108 108),Z2574,Z2574⟩,⟨Z3413,(R Z7362 u99 99),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3732,(R (R Z7617 u64 64) u108 108),(R u65 Z117 65)⟩,⟨(R u93 Z1293 93),(R (R Z5141 u32 32) u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2136,(R Z6066 u99 99),Z2136,Z2136⟩,⟨(R u56 (R u24 Z2856 24) 56),(R Z6841 u108 108),(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4148 u32 32) u96 96),(R Z7767 u64 64),(R u1 Z408 1)⟩,⟨(R u76 Z1459 76),(R (R (R Z5371 u20 20) u32 32) u96 96),(R u76 Z1459 76),(R u76 Z1459 76)⟩,⟨(R u109 Z2314 109),(R Z6266 u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3032,(R Z7017 u108 108),Z3032,Z3032⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z4427 u32 32) u96 96),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1751,(R Z5545 u23 23),Z1751,Z1751⟩,⟨Z2475,(R Z6541 u108 108),Z2475,Z2475⟩,⟨Z3205,Z7245,Z3205,Z3205⟩⟩,⟨⟨(R (R Z959 u20 20) u23 23),Z4599,(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1936,(R (R Z5751 u32 32) u96 96),Z1936,Z1936⟩,⟨(R u113 Z2616 113),Z6660,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3463,(R Z7391 u64 64),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3581,(R Z7531 u99 99),(R u65 Z24 65)⟩,⟨Z1029,Z4675,Z1029,Z1029⟩,⟨Z1969,Z5956,Z1969,Z1969⟩,⟨(R u49 Z2687 49),Z6715,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3793,Z7709,(R u65 Z226 65)⟩,⟨Z1356,(R (R (R Z5224 u23 23) u32 32) u96 96),Z1356,Z1356⟩,⟨(R Z2186 u108 108),Z6126,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2965,(R Z6864 u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u76 Z489 76),Z4247,(R (R Z7795 u64 64) u99 99),(R u76 Z489 76)⟩,⟨(R u93 Z1498 93),(R (R (R (R Z5420 u22 22) u23 23) u32 32) u96 96),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2335 45),Z6380,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3056,Z7089,Z3056,Z3056⟩⟩,⟨⟨Z722,Z4504,Z722,Z722⟩,⟨Z1819,Z5633,Z1819,Z1819⟩,⟨(R u113 Z2514 113),(R (R Z6575 u99 99) u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3296,Z7280,Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3649,(R Z7548 u108 108),(R u1 Z42 1)⟩,⟨(R u93 Z1088 93),(R (R Z5062 u32 32) u96 96),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u103 (R Z2026 u99 99) 103),Z6000,(R u103 (R Z2026 u99 99) 103),(R u103 (R Z2026 u99 99) 103)⟩,⟨Z2777,(R Z6741 u108 108),Z2777,Z2777⟩⟩,⟨⟨(R Z294 u72 72),Z3855,Z7730,(R Z294 u72 72)⟩,⟨Z1395,(R (R (R Z5313 u20 20) u22 22) u23 23),Z1395,Z1395⟩,⟨(R (R Z2236 u99 99) u108 108),Z6182,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z2987,Z6909,Z2987,Z2987⟩⟩,⟨⟨Z530,(R Z4296 u20 20),(R Z7811 u64 64),Z530⟩,⟨(R u29 Z1569 29),(R (R (R Z5457 u22 22) u32 32) u96 96),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2382,Z6428,Z2382,Z2382⟩,⟨Z3085,(R Z7137 u99 99),Z3085,Z3085⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4530 u32 32) u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1835,Z5677,Z1835,Z1835⟩,⟨(R u49 Z2531 49),Z6608,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3328,(R Z7331 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3712,(R Z7590 u108 108),(R u1 Z89 1)⟩,⟨(R Z1195 u88 88),(R Z5106 u23 23),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u103 Z2061 103),(R Z6028 u64 64),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u103 Z2830 103),(R Z6805 u64 64),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u8 Z354 8),Z3883,(R Z7747 u64 64),(R u8 Z354 8)⟩,⟨(R (R Z1437 u12 12) u20 20),(R Z5349 u20 20),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R Z2264 u12 12),Z6228,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3009,Z6995,Z3009,Z3009⟩⟩,⟨⟨Z550,(R Z4363 u22 22),(R (R Z7832 u64 64) u108 108),Z550⟩,⟨Z1712,(R (R (R Z5521 u23 23) u32 32) u96 96),Z1712,Z1712⟩,⟨Z2435,Z6514,Z2435,Z2435⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7204,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z922,Z4556,Z922,Z922⟩,⟨(R Z1894 u39 39),(R (R Z5733 u32 32) u96 96),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u49 Z2579 49),(R Z6636 u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3425,(R (R Z7369 u64 64) u99 99),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3738,(R Z7626 u64 64),(R Z139 u99 99)⟩,⟨Z1317,(R (R Z5146 u32 32) u96 96),Z1317,Z1317⟩,⟨Z2150,Z6078,Z2150,Z2150⟩,⟨(R u49 Z2895 49),(R Z6847 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z441 65),Z4179,(R Z7771 u99 99),(R u65 Z441 65)⟩,⟨(R u29 Z1476 29),(R Z5376 u20 20),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2318 109),Z6280,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3037,(R Z7026 u64 64),Z3037,Z3037⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4444,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨Z1756,Z5588,Z1756,Z1756⟩,⟨(R Z2482 u108 108),Z6546,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3209,(R Z7250 u108 108),Z3209,Z3209⟩⟩,⟨⟨Z969,Z4604,Z969,Z969⟩,⟨Z1945,Z5773,Z1945,Z1945⟩,⟨(R Z2652 u20 20),(R Z6672 u64 64),(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨Z3488,(R Z7492 u99 99),Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3498,Z7512,(R u1 Z5 1)⟩,⟨Z983,Z4619,Z983,Z983⟩,⟨Z1951,Z5799,Z1951,Z1951⟩,⟨Z2669,Z6682,Z2669,Z2669⟩⟩,⟨⟨(R u76 Z181 76),Z3759,Z7692,(R u76 Z181 76)⟩,⟨Z1327,Z5163,Z1327,Z1327⟩,⟨Z2158,Z6092,Z2158,Z2158⟩,⟨(R u113 Z2933 113),(R Z6852 u99 99),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z459,(R (R Z4212 u32 32) u96 96),(R (R Z7777 u99 99) u108 108),Z459⟩,⟨(R u93 Z1487 93),(R Z5384 u20 20),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2323 109),Z6350,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3044,Z7039,Z3044,Z3044⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4464,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1761,(R (R Z5601 u32 32) u96 96),Z1761,Z1761⟩,⟨(R u49 Z2498 49),Z6556,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R Z3235 u64 64),(R (R Z7264 u64 64) u99 99),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3596,(R Z7537 u99 99),(R u65 Z29 65)⟩,⟨(R Z1037 u88 88),Z4688,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1975,Z5974,Z1975,Z1975⟩,⟨(R u113 Z2714 113),Z6723,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z247,Z3821,(R Z7714 u108 108),Z247⟩,⟨Z1366,(R (R Z5259 u32 32) u96 96),Z1366,Z1366⟩,⟨Z2196,Z6138,Z2196,Z2196⟩,⟨Z2972,(R Z6873 u64 64),Z2972,Z2972⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4256 u20 20) u22 22),(R Z7800 u108 108),(R u76 Z499 76)⟩,⟨(R u29 Z1510 29),(R Z5436 u22 22),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2356 109),(R Z6400 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3067,Z7099,Z3067,Z3067⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4513 u32 32) u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1824,(R (R Z5654 u32 32) u96 96),Z1824,Z1824⟩,⟨(R u113 Z2519 113),(R Z6584 u99 99),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R (R Z3314 u96 96) u120 120),(R Z7311 u99 99),(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3663,Z7559,(R u65 Z63 65)⟩,⟨Z1141,(R Z5085 u20 20),Z1141,Z1141⟩,⟨(R u56 Z2042 56),Z6006,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R Z2782 u120 120),(R Z6757 u108 108),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z300,Z3866,(R Z7735 u99 99),Z300⟩,⟨Z1404,(R (R Z5318 u20 20) u22 22),Z1404,Z1404⟩,⟨(R Z2241 u99 99),(R Z6198 u99 99),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z2992,Z6953,Z2992,Z2992⟩⟩,⟨⟨(R Z536 u12 12),(R (R (R Z4326 u22 22) u32 32) u96 96),(R Z7819 u108 108),(R Z536 u12 12)⟩,⟨(R u93 Z1594 93),(R (R (R Z5463 u22 22) u32 32) u96 96),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2395 45),Z6442,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3096,Z7146,Z3096,Z3096⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4536 u32 32) u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1856,(R (R Z5712 u32 32) u96 96),Z1856,Z1856⟩,⟨(R u113 Z2552 113),Z6618,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3341,Z7348,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3721,(R Z7605 u108 108),(R u1 Z100 1)⟩,⟨Z1200,(R (R Z5116 u32 32) u96 96),Z1200,Z1200⟩,⟨(R u109 Z2110 109),Z6046,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u56 Z2841 56),Z6829,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z3950,(R Z7752 u108 108),(R u24 (R u8 Z363 8) 24)⟩,⟨Z1443,(R Z5360 u20 20),Z1443,Z1443⟩,⟨(R u45 Z2297 45),Z6250,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3021,(R Z7009 u108 108),Z3021,Z3021⟩⟩,⟨⟨Z557,(R (R (R Z4378 u23 23) u32 32) u96 96),(R Z7842 u64 64),Z557⟩,⟨Z1733,(R (R (R Z5533 u23 23) u32 32) u96 96),Z1733,Z1733⟩,⟨(R (R Z2458 u16 16) u64 64),Z6528,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3183,(R Z7218 u99 99),Z3183,Z3183⟩⟩,⟨⟨Z931,Z4579,Z931,Z931⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5740 u32 32) u96 96),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2590 49),(R Z6648 u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3452,(R Z7378 u108 108),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3506,Z7516,(R u1 Z15 1)⟩,⟨Z988,Z4656,Z988,Z988⟩,⟨Z1962,Z5841,Z1962,Z1962⟩,⟨(R Z2676 u120 120),Z6696,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨(R Z190 u72 72),Z3763,(R Z7699 u99 99),(R Z190 u72 72)⟩,⟨Z1343,Z5176,Z1343,Z1343⟩,⟨Z2171,Z6102,Z2171,Z2171⟩,⟨Z2946,(R Z6856 u108 108),Z2946,Z2946⟩⟩,⟨⟨Z477,Z4220,(R (R (R Z7781 u64 64) u99 99) u108 108),Z477⟩,⟨(R u93 Z1491 93),(R Z5397 u20 20),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2328 109),(R Z6366 u99 99),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3048,Z7060,Z3048,Z3048⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4472 u32 32) u96 96),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1774,(R (R Z5606 u32 32) u96 96),Z1774,Z1774⟩,⟨(R u113 Z2507 113),(R Z6566 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3258,Z7270,Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z35,Z3633,Z7541,Z35⟩,⟨(R Z1041 u88 88),Z4704,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u103 Z2011 103),Z5986,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u56 Z2736 56),Z6731,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z281,Z3830,Z7720,Z281⟩,⟨Z1380,(R (R Z5265 u32 32) u96 96),Z1380,Z1380⟩,⟨Z2203,Z6150,Z2203,Z2203⟩,⟨Z2978,(R Z6882 u64 64),Z2978,Z2978⟩⟩,⟨⟨Z503,(R Z4274 u20 20),Z7804,Z503⟩,⟨(R u93 Z1534 93),(R Z5442 u22 22),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2360 109),Z6412,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3074 u64 64),(R Z7121 u108 108),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4517 u32 32) u96 96),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1828,(R (R Z5660 u32 32) u96 96),Z1828,Z1828⟩,⟨(R u49 Z2524 49),(R Z6596 u99 99),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3318,Z7315,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3671,Z7580,(R u65 Z67 65)⟩,⟨(R Z1145 u88 88),(R (R (R Z5091 u22 22) u32 32) u96 96),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u56 (R u8 Z2046 8) 56),Z6014,(R u56 (R u8 Z2046 8) 56),(R u56 (R u8 Z2046 8) 56)⟩,⟨Z2787,Z6771,Z2787,Z2787⟩⟩,⟨⟨(R u103 Z341 103),Z3875,(R (R Z7740 u64 64) u99 99),(R u103 Z341 103)⟩,⟨Z1409,(R (R Z5328 u20 20) u23 23),Z1409,Z1409⟩,⟨Z2247,(R Z6208 u108 108),Z2247,Z2247⟩,⟨Z2996,Z6984,Z2996,Z2996⟩⟩,⟨⟨(R u76 Z542 76),(R Z4332 u22 22),(R Z7823 u108 108),(R u76 Z542 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5479 u22 22),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2411 109),Z6496,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3104 u108 108),(R (R Z7157 u64 64) u108 108),(R Z3104 u108 108),(R Z3104 u108 108)⟩⟩,⟨⟨(R (R Z904 u20 20) u22 22),(R (R Z4545 u32 32) u96 96),(R (R Z904 u20 20) u22 22),(R (R Z904 u20 20) u22 22)⟩,⟨(R (R Z1865 u99 99) u108 108),(R (R Z5718 u32 32) u96 96),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R u113 Z2556 113),Z6623,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3357,Z7354,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3726,(R Z7613 u108 108),(R u1 Z104 1)⟩,⟨(R u93 Z1286 93),Z5132,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2122 109),Z6060,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u56 (R u24 Z2850 24) 56),(R Z6838 u64 64),(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z4144,Z7761,(R u24 (R u8 Z372 8) 24)⟩,⟨(R u76 Z1453 76),(R (R (R Z5367 u20 20) u32 32) u96 96),(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u45 Z2303 45),(R Z6258 u99 99),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3029,Z7014,Z3029,Z3029⟩⟩,⟨⟨(R u76 Z594 76),(R Z4400 u23 23),(R Z7852 u64 64),(R u76 Z594 76)⟩,⟨Z1737,(R (R (R Z5539 u23 23) u32 32) u96 96),Z1737,Z1737⟩,⟨Z2469,(R Z6536 u99 99),Z2469,Z2469⟩,⟨Z3198,Z7240,Z3198,Z3198⟩⟩,⟨⟨Z936,Z4588,Z936,Z936⟩,⟨Z1930,(R (R Z5745 u32 32) u96 96),Z1930,Z1930⟩,⟨(R u113 Z2605 113),Z6654,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3458,Z7385,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3566,Z7523,(R u65 Z21 65)⟩,⟨Z1023,Z4668,Z1023,Z1023⟩,⟨Z1966,Z5854,Z1966,Z1966⟩,⟨(R Z2680 u120 120),(R Z6712 u64 64),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R u1 Z206 1),Z3769,(R Z7705 u108 108),(R u1 Z206 1)⟩,⟨Z1353,(R Z5199 u20 20),Z1353,Z1353⟩,⟨(R Z2183 u108 108),Z6115,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2959,Z6861,Z2959,Z2959⟩⟩,⟨⟨(R Z483 u12 12),Z4232,(R Z7789 u99 99),(R Z483 u12 12)⟩,⟨(R u93 Z1495 93),(R Z5405 u20 20),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2332 45),(R Z6374 u108 108),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3052,(R Z7086 u99 99),Z3052,Z3052⟩⟩,⟨⟨(R u80 Z708 80),Z4488,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1789,Z5614,Z1789,Z1789⟩,⟨(R u113 Z2511 113),(R Z6570 u99 99),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3263,(R Z7274 u108 108),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3642,(R Z7545 u64 64),(R u1 Z39 1)⟩,⟨(R u93 Z1077 93),Z4728,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z2023 103),(R Z5994 u99 99),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2768,Z6738,Z2768,Z2768⟩⟩,⟨⟨Z291,Z3847,Z7725,Z291⟩,⟨Z1390,Z5297,Z1390,Z1390⟩,⟨Z2211,Z6172,Z2211,Z2211⟩,⟨Z2984,(R Z6892 u99 99),Z2984,Z2984⟩⟩,⟨⟨Z512,(R Z4285 u20 20),Z7808,Z512⟩,⟨Z1553,(R Z5452 u22 22),Z1553,Z1553⟩,⟨(R u109 Z2364 109),Z6420,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3080,Z7129,Z3080,Z3080⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z4527 u32 32) u96 96),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1832,Z5669,Z1832,Z1832⟩,⟨(R u49 Z2528 49),(R Z6602 u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3324,Z7324,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3707,(R Z7587 u64 64),(R u65 Z71 65)⟩,⟨Z1192,(R Z5099 u22 22),Z1192,Z1192⟩,⟨(R u56 (R u8 Z2050 8) 56),Z6022,(R u56 (R u8 Z2050 8) 56),(R u56 (R u8 Z2050 8) 56)⟩,⟨(R u103 Z2827 103),Z6798,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u103 Z345 103),Z3880,Z7744,(R u103 Z345 103)⟩,⟨Z1413,(R Z5342 u20 20),Z1413,Z1413⟩,⟨Z2254,Z6216,Z2254,Z2254⟩,⟨Z3000,(R Z6992 u99 99),Z3000,Z3000⟩⟩,⟨⟨(R u76 Z546 76),(R Z4344 u22 22),(R (R Z7829 u64 64) u108 108),(R u76 Z546 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5508 u22 22),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6504,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7175,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z908 u22 22),(R (R Z4550 u32 32) u96 96),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R Z1870 u108 108),(R (R Z5723 u32 32) u96 96),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2575,(R Z6632 u108 108),Z2575,Z2575⟩,⟨Z3417,(R (R Z7363 u99 99) u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3733,Z7619,(R u65 Z125 65)⟩,⟨(R u93 Z1299 93),(R (R Z5142 u32 32) u96 96),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2140,(R Z6068 u99 99),Z2140,Z2140⟩,⟨(R u56 (R u24 Z2859 24) 56),Z6842,(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨(R u1 Z420 1),Z4152,(R Z7768 u64 64),(R u1 Z420 1)⟩,⟨(R Z1461 u96 96),(R (R (R Z5372 u20 20) u32 32) u96 96),(R Z1461 u96 96),(R Z1461 u96 96)⟩,⟨(R u109 Z2315 109),(R Z6268 u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3033,(R Z7018 u108 108),Z3033,Z3033⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z4428 u32 32) u96 96),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1753,(R Z5548 u23 23),Z1753,Z1753⟩,⟨(R u80 Z2476 80),(R Z6542 u108 108),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3206,(R Z7247 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R Z960 u20 20),Z4600,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1937,(R (R Z5752 u32 32) u96 96),Z1937,Z1937⟩,⟨(R Z2626 u99 99),Z6664,(R Z2626 u99 99),(R Z2626 u99 99)⟩,⟨Z3464,(R Z7394 u64 64),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3582,(R (R Z7532 u99 99) u108 108),(R u65 Z25 65)⟩,⟨Z1030,Z4676,Z1030,Z1030⟩,⟨Z1971,Z5958,Z1971,Z1971⟩,⟨(R u49 Z2693 49),Z6718,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3794,Z7710,(R u65 Z227 65)⟩,⟨Z1357,(R (R Z5236 u32 32) u96 96),Z1357,Z1357⟩,⟨Z2187,Z6128,Z2187,Z2187⟩,⟨Z2967,(R Z6865 u108 108),Z2967,Z2967⟩⟩,⟨⟨Z491,Z4248,(R (R Z7796 u64 64) u99 99),Z491⟩,⟨(R u93 Z1499 93),(R (R Z5424 u22 22) u23 23),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2336 45),Z6382,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3060,Z7091,Z3060,Z3060⟩⟩,⟨⟨Z724,Z4507,Z724,Z724⟩,⟨Z1820,Z5635,Z1820,Z1820⟩,⟨(R u113 Z2515 113),(R (R Z6576 u99 99) u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3302,Z7285,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3651,(R Z7549 u108 108),(R u1 Z43 1)⟩,⟨Z1127,(R (R Z5073 u20 20) u22 22),Z1127,Z1127⟩,⟨(R u103 Z2027 103),(R Z6001 u108 108),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2778,Z6746,Z2778,Z2778⟩⟩,⟨⟨(R Z295 u72 72),Z3856,(R Z7731 u64 64),(R Z295 u72 72)⟩,⟨Z1396,(R (R Z5314 u20 20) u22 22),Z1396,Z1396⟩,⟨(R (R Z2237 u99 99) u108 108),Z6184,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z2988,(R Z6916 u64 64),Z2988,Z2988⟩⟩,⟨⟨Z531,(R Z4304 u20 20),Z7815,Z531⟩,⟨(R u93 Z1590 93),(R (R (R Z5458 u22 22) u32 32) u96 96),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2383 45),Z6430,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3087,(R (R Z7138 u99 99) u108 108),Z3087,Z3087⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4531 u32 32) u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1836,Z5695,Z1836,Z1836⟩,⟨(R u49 Z2532 49),Z6610,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3331,(R Z7344 u99 99),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3715,(R Z7596 u64 64),(R u1 Z90 1)⟩,⟨(R Z1196 u88 88),(R Z5108 u23 23),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2067,Z6030,Z2067,Z2067⟩,⟨Z2831,(R Z6809 u99 99),Z2831,Z2831⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z3885,(R Z7748 u108 108),(R u24 (R u8 Z356 8) 24)⟩,⟨(R (R (R Z1438 u12 12) u20 20) u32 32),(R (R (R Z5352 u20 20) u32 32) u96 96),(R (R (R Z1438 u12 12) u20 20) u32 32),(R (R (R Z1438 u12 12) u20 20) u32 32)⟩,⟨(R Z2265 u12 12),(R Z6232 u64 64),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3011,(R Z7000 u64 64),Z3011,Z3011⟩⟩,⟨⟨Z551,(R Z4364 u22 22),Z7833,Z551⟩,⟨Z1723,(R Z5526 u23 23),Z1723,Z1723⟩,⟨Z2440,Z6516,Z2440,Z2440⟩,⟨Z3158,(R Z7206 u99 99),Z3158,Z3158⟩⟩,⟨⟨Z923,Z4564,Z923,Z923⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5735 u32 32) u96 96),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2586 49),(R Z6638 u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3427,(R Z7370 u108 108),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z141,Z3739,(R Z7631 u64 64),Z141⟩,⟨Z1321,(R (R Z5147 u32 32) u96 96),Z1321,Z1321⟩,⟨Z2151,Z6080,Z2151,Z2151⟩,⟨Z2916,(R Z6848 u99 99),Z2916,Z2916⟩⟩,⟨⟨(R u65 Z446 65),Z4184,(R Z7773 u99 99),(R u65 Z446 65)⟩,⟨(R u29 Z1483 29),(R Z5379 u20 20),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2319 109),Z6284,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3038,Z7029,Z3038,Z3038⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4451,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1757,Z5592,Z1757,Z1757⟩,⟨(R u49 Z2490 49),Z6548,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3211,(R Z7256 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z970,Z4611,Z970,Z970⟩,⟨Z1946,Z5776,Z1946,Z1946⟩,⟨Z2662,Z6674,Z2662,Z2662⟩,⟨Z3489,Z7493,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3500,(R Z7513 u99 99),(R u1 Z8 1)⟩,⟨Z984,Z4620,Z984,Z984⟩,⟨Z1956,Z5801,Z1956,Z1956⟩,⟨Z2670,Z6684,Z2670,Z2670⟩⟩,⟨⟨(R u76 Z182 76),Z3760,(R Z7696 u64 64),(R u76 Z182 76)⟩,⟨Z1328,Z5164,Z1328,Z1328⟩,⟨Z2159,Z6096,Z2159,Z2159⟩,⟨(R u113 Z2934 113),(R Z6853 u99 99),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z465,Z4215,(R (R Z7778 u99 99) u108 108),Z465⟩,⟨(R u93 Z1488 93),(R Z5387 u20 20),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2324 109),Z6360,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3045,Z7042,Z3045,Z3045⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4469 u32 32) u96 96),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1762,(R (R Z5602 u32 32) u96 96),Z1762,Z1762⟩,⟨(R u49 Z2499 49),Z6560,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3237,(R Z7265 u108 108),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3613,(R (R Z7538 u64 64) u99 99),(R u65 Z30 65)⟩,⟨(R Z1038 u88 88),Z4692,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1976,Z5976,Z1976,Z1976⟩,⟨(R u113 Z2719 113),(R Z6724 u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u8 Z249 8),Z3823,(R Z7715 u108 108),(R u8 Z249 8)⟩,⟨Z1368,(R (R Z5261 u32 32) u96 96),Z1368,Z1368⟩,⟨Z2197,(R Z6142 u108 108),Z2197,Z2197⟩,⟨Z2973,Z6876,Z2973,Z2973⟩⟩,⟨⟨(R u76 Z500 76),(R (R (R Z4269 u20 20) u32 32) u96 96),(R Z7801 u108 108),(R u76 Z500 76)⟩,⟨(R u93 Z1531 93),(R Z5438 u22 22),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2357 109),Z6406,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3068,(R Z7106 u64 64),Z3068,Z3068⟩⟩,⟨⟨Z750,(R (R Z4514 u32 32) u96 96),Z750,Z750⟩,⟨Z1825,(R (R Z5656 u32 32) u96 96),Z1825,Z1825⟩,⟨(R u113 Z2521 113),(R Z6586 u99 99),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R (R Z3315 u96 96) u120 120),Z7312,(R (R Z3315 u96 96) u120 120),(R (R Z3315 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3665,(R Z7560 u64 64),(R u65 Z64 65)⟩,⟨(R Z1142 u88 88),(R (R Z5088 u22 22) u23 23),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u8 Z2043 8),Z6008,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R Z2783 u120 120),(R Z6763 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u8 Z302 8),Z3868,(R Z7736 u99 99),(R u8 Z302 8)⟩,⟨Z1406,(R (R Z5320 u20 20) u22 22),Z1406,Z1406⟩,⟨Z2243,(R Z6200 u99 99),Z2243,Z2243⟩,⟨Z2993,(R Z6958 u64 64),Z2993,Z2993⟩⟩,⟨⟨(R Z537 u12 12),(R (R (R Z4327 u22 22) u32 32) u96 96),(R Z7820 u108 108),(R Z537 u12 12)⟩,⟨(R u93 Z1595 93),(R Z5464 u22 22),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2398 45),Z6444,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3101 u108 108),Z7150,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4542 u32 32) u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1857,(R (R Z5714 u32 32) u96 96),Z1857,Z1857⟩,⟨(R u113 Z2553 113),Z6620,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3351,Z7350,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3722,Z7606,(R u1 Z101 1)⟩,⟨Z1254,Z5120,Z1254,Z1254⟩,⟨(R u109 Z2115 109),Z6050,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u56 Z2843 56),(R Z6830 u99 99),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z4124,(R (R Z7753 u64 64) u108 108),(R u24 (R u8 Z365 8) 24)⟩,⟨(R u76 Z1447 76),(R (R (R Z5363 u20 20) u32 32) u96 96),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u45 Z2298 45),Z6252,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3023,Z7010,Z3023,Z3023⟩⟩,⟨⟨Z564,(R (R (R Z4379 u23 23) u32 32) u96 96),Z7844,Z564⟩,⟨Z1734,(R (R (R Z5535 u23 23) u32 32) u96 96),Z1734,Z1734⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6532 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3195,(R Z7220 u108 108),Z3195,Z3195⟩⟩,⟨⟨Z932,Z4583,Z932,Z932⟩,⟨(R u109 Z1917 109),(R (R Z5741 u32 32) u96 96),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2591 49),(R (R Z6650 u64 64) u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3454,(R Z7379 u108 108),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3521,Z7517,(R u1 Z18 1)⟩,⟨Z1017,Z4663,Z1017,Z1017⟩,⟨Z1963,Z5842,Z1963,Z1963⟩,⟨(R Z2677 u120 120),(R Z6700 u64 64),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z194,Z3764,(R Z7700 u99 99),Z194⟩,⟨Z1347,Z5177,Z1347,Z1347⟩,⟨Z2179,Z6106,Z2179,Z2179⟩,⟨Z2952,Z6857,Z2952,Z2952⟩⟩,⟨⟨Z478,Z4227,(R Z7782 u99 99),Z478⟩,⟨(R u93 Z1492 93),(R Z5400 u20 20),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2329,(R Z6368 u99 99),Z2329,Z2329⟩,⟨Z3049,Z7082,Z3049,Z3049⟩⟩,⟨⟨(R Z694 u16 16),Z4474,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1786 u39 39),(R (R Z5607 u32 32) u96 96),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2508 113),(R Z6567 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3259,(R Z7271 u64 64),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3637,Z7542,(R u1 Z36 1)⟩,⟨(R (R Z1065 u22 22) u23 23),Z4707,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R u103 Z2012 103),Z5988,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2742,Z6732,Z2742,Z2742⟩⟩,⟨⟨Z282,Z3833,Z7721,Z282⟩,⟨Z1382,(R (R Z5266 u32 32) u96 96),Z1382,Z1382⟩,⟨Z2205,Z6156,Z2205,Z2205⟩,⟨Z2979,(R Z6883 u64 64),Z2979,Z2979⟩⟩,⟨⟨Z504,(R Z4276 u20 20),Z7805,Z504⟩,⟨(R u93 Z1535 93),(R (R (R Z5443 u22 22) u32 32) u96 96),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2361 109),(R Z6414 u99 99),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3075 u64 64),Z7125,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z4518 u32 32) u96 96),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1829,(R (R Z5661 u32 32) u96 96),Z1829,Z1829⟩,⟨(R u49 Z2525 49),(R (R Z6597 u64 64) u99 99),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3319,Z7318,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3672,(R Z7581 u108 108),(R u65 Z68 65)⟩,⟨Z1146,(R Z5092 u22 22),Z1146,Z1146⟩,⟨(R u56 Z2047 56),Z6016,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u56 Z2789 56),(R Z6772 u108 108),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R u103 Z342 103),Z3876,(R Z7741 u108 108),(R u103 Z342 103)⟩,⟨Z1410,(R (R (R (R Z5329 u20 20) u23 23) u32 32) u96 96),Z1410,Z1410⟩,⟨Z2248,Z6210,Z2248,Z2248⟩,⟨Z2997,(R Z6985 u108 108),Z2997,Z2997⟩⟩,⟨⟨(R u76 Z543 76),(R Z4334 u22 22),(R Z7824 u108 108),(R u76 Z543 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5480 u22 22),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6498 u99 99),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7165,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R Z905 u20 20) u22 22),(R (R Z4546 u32 32) u96 96),(R (R Z905 u20 20) u22 22),(R (R Z905 u20 20) u22 22)⟩,⟨(R (R Z1866 u99 99) u108 108),(R (R Z5719 u32 32) u96 96),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R u113 Z2557 113),Z6624,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3359,(R Z7355 u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3729,(R Z7615 u108 108),(R u65 Z115 65)⟩,⟨(R u93 Z1287 93),(R (R Z5138 u32 32) u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2128 109),Z6062,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u56 Z2852 56),(R Z6839 u99 99),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R Z4146 u32 32) u96 96),(R Z7762 u64 64),(R (R u8 Z375 8) u16 16)⟩,⟨Z1454,(R (R (R Z5368 u20 20) u32 32) u96 96),Z1454,Z1454⟩,⟨(R u45 Z2312 45),(R Z6260 u99 99),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3030,(R Z7015 u64 64),Z3030,Z3030⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z4411 u23 23),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1749,(R (R (R Z5540 u23 23) u32 32) u96 96),Z1749,Z1749⟩,⟨(R u80 Z2470 80),Z6538,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3199,(R Z7241 u108 108),Z3199,Z3199⟩⟩,⟨⟨(R (R Z957 u20 20) u23 23),Z4595,(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨Z1931,(R (R Z5746 u32 32) u96 96),Z1931,Z1931⟩,⟨(R u113 Z2612 113),Z6656,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3460,(R Z7387 u64 64),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3572,(R Z7524 u108 108),(R u65 Z22 65)⟩,⟨Z1024,Z4671,Z1024,Z1024⟩,⟨Z1967,Z5861,Z1967,Z1967⟩,⟨Z2681,Z6713,Z2681,Z2681⟩⟩,⟨⟨(R u1 Z207 1),Z3773,Z7706,(R u1 Z207 1)⟩,⟨Z1354,(R Z5206 u20 20),Z1354,Z1354⟩,⟨(R Z2184 u108 108),Z6118,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2962,(R Z6862 u64 64),Z2962,Z2962⟩⟩,⟨⟨(R u76 Z486 76),Z4243,(R (R Z7790 u64 64) u99 99),(R u76 Z486 76)⟩,⟨(R u93 Z1496 93),(R Z5415 u20 20),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2333 45),(R Z6376 u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3054,Z7087,Z3054,Z3054⟩⟩,⟨⟨(R u80 Z712 80),Z4492,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R Z1791 u39 39),Z5616,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2512 113),(R Z6572 u99 99),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3291,(R Z7275 u108 108),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3644,(R Z7546 u108 108),(R u1 Z40 1)⟩,⟨(R u93 Z1082 93),Z4731,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 (R Z2024 u99 99) 103),(R Z5996 u99 99),(R u103 (R Z2024 u99 99) 103),(R u103 (R Z2024 u99 99) 103)⟩,⟨Z2769,(R Z6739 u99 99),Z2769,Z2769⟩⟩,⟨⟨Z292,Z3852,(R Z7726 u64 64),Z292⟩,⟨Z1393,Z5302,Z1393,Z1393⟩,⟨Z2212,Z6178,Z2212,Z2212⟩,⟨Z2985,Z6893,Z2985,Z2985⟩⟩,⟨⟨Z525,(R Z4288 u20 20),Z7809,Z525⟩,⟨(R u29 Z1565 29),(R (R (R Z5454 u22 22) u32 32) u96 96),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2365 109),(R Z6422 u108 108),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3082,(R Z7130 u108 108),Z3082,Z3082⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R (R Z4528 u32 32) u96 96),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨Z1833,Z5671,Z1833,Z1833⟩,⟨(R u49 Z2529 49),(R Z6604 u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3325,Z7326,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z87,Z3708,(R Z7588 u99 99),Z87⟩,⟨Z1193,(R Z5101 u22 22),Z1193,Z1193⟩,⟨(R u103 Z2057 103),Z6024,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2828,(R Z6799 u108 108),Z2828,Z2828⟩⟩,⟨⟨(R u103 Z346 103),Z3881,Z7745,(R u103 Z346 103)⟩,⟨Z1417,(R Z5343 u20 20),Z1417,Z1417⟩,⟨Z2256,Z6220,Z2256,Z2256⟩,⟨Z3005,Z6993,Z3005,Z3005⟩⟩,⟨⟨(R u76 Z547 76),(R Z4347 u22 22),(R Z7830 u108 108),(R u76 Z547 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5510 u23 23) u32 32) u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6508 u108 108),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7181 u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z920,(R (R Z4551 u32 32) u96 96),Z920,Z920⟩,⟨Z1871,(R (R Z5724 u32 32) u96 96),Z1871,Z1871⟩,⟨(R u49 Z2577 49),(R Z6633 u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3422,(R Z7364 u99 99),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3735,Z7620,(R u65 Z126 65)⟩,⟨Z1304,(R (R Z5143 u32 32) u96 96),Z1304,Z1304⟩,⟨Z2144,Z6070,Z2144,Z2144⟩,⟨(R (R u56 Z2861 56) u64 64),Z6845,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u65 Z434 65),Z4156,(R (R Z7769 u99 99) u108 108),(R u65 Z434 65)⟩,⟨(R u29 Z1468 29),(R Z5373 u20 20),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2316 109),Z6272,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3034,(R Z7019 u108 108),Z3034,Z3034⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4430,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨Z1754,(R Z5558 u23 23),Z1754,Z1754⟩,⟨(R u80 Z2477 80),(R Z6543 u108 108),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3207,(R Z7248 u99 99),Z3207,Z3207⟩⟩,⟨⟨Z967,Z4602,Z967,Z967⟩,⟨Z1940,Z5755,Z1940,Z1940⟩,⟨Z2628,Z6668,Z2628,Z2628⟩,⟨Z3465,(R Z7396 u64 64),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3585,(R Z7533 u99 99),(R u65 Z26 65)⟩,⟨Z1031,Z4683,Z1031,Z1031⟩,⟨Z1972,Z5962,Z1972,Z1972⟩,⟨(R u49 Z2694 49),Z6720,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3797,(R Z7711 u64 64),(R u65 Z232 65)⟩,⟨Z1358,Z5244,Z1358,Z1358⟩,⟨(R Z2188 u108 108),Z6130,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2968,(R Z6866 u108 108),Z2968,Z2968⟩⟩,⟨⟨(R u76 Z496 76),Z4251,(R Z7797 u108 108),(R u76 Z496 76)⟩,⟨Z1500,(R (R (R Z5432 u22 22) u32 32) u96 96),Z1500,Z1500⟩,⟨(R u45 Z2337 45),Z6386,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3061,Z7092,Z3061,Z3061⟩⟩,⟨⟨(R Z745 u16 16),Z4508,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1821,Z5638,Z1821,Z1821⟩,⟨(R u113 Z2516 113),(R Z6578 u99 99),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3311 u120 120),(R Z7291 u64 64),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3653,(R Z7550 u108 108),(R u1 Z44 1)⟩,⟨Z1131,(R (R (R Z5077 u20 20) u32 32) u96 96),Z1131,Z1131⟩,⟨(R u103 (R Z2028 u99 99) 103),(R Z6002 u108 108),(R u103 (R Z2028 u99 99) 103),(R u103 (R Z2028 u99 99) 103)⟩,⟨Z2779,(R Z6747 u64 64),Z2779,Z2779⟩⟩,⟨⟨(R Z296 u72 72),Z3857,(R Z7732 u64 64),(R Z296 u72 72)⟩,⟨Z1400,(R (R Z5315 u20 20) u22 22),Z1400,Z1400⟩,⟨(R Z2238 u108 108),Z6192,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2989,(R Z6931 u64 64),Z2989,Z2989⟩⟩,⟨⟨(R Z533 u12 12),(R Z4308 u20 20),(R Z7816 u64 64),(R Z533 u12 12)⟩,⟨(R u93 Z1591 93),(R (R (R Z5459 u22 22) u32 32) u96 96),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2385 45),Z6432,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3089,(R Z7139 u99 99),Z3089,Z3089⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4532 u32 32) u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1837,(R (R Z5708 u32 32) u96 96),Z1837,Z1837⟩,⟨(R u113 Z2549 113),Z6612,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3333,Z7345,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3716,(R (R Z7598 u99 99) u108 108),(R u1 Z91 1)⟩,⟨(R Z1197 u88 88),(R Z5112 u23 23),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R Z2082 u72 72) u120 120),Z6034,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u103 Z2832 103),Z6810,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u8 Z357 8),Z3886,(R Z7749 u108 108),(R u8 Z357 8)⟩,⟨(R (R (R Z1439 u12 12) u20 20) u32 32),(R Z5353 u20 20),(R (R (R Z1439 u12 12) u20 20) u32 32),(R (R (R Z1439 u12 12) u20 20) u32 32)⟩,⟨(R Z2266 u12 12),Z6240,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3012,(R Z7001 u99 99),Z3012,Z3012⟩⟩,⟨⟨Z554,(R Z4367 u22 22),Z7835,Z554⟩,⟨Z1725,(R Z5529 u23 23),Z1725,Z1725⟩,⟨Z2446,Z6520,Z2446,Z2446⟩,⟨(R Z3179 u64 64),Z7207,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z924,Z4565,Z924,Z924⟩,⟨(R u109 Z1905 109),(R (R Z5736 u32 32) u96 96),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2587 49),(R Z6640 u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3428,Z7375,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3741,(R Z7688 u99 99),(R (R Z165 u12 12) u20 20)⟩,⟨Z1322,Z5156,Z1322,Z1322⟩,⟨Z2152,Z6082,Z2152,Z2152⟩,⟨(R u113 Z2921 113),(R (R Z6849 u99 99) u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4188,(R Z7774 u99 99),(R u65 Z447 65)⟩,⟨(R u93 Z1484 93),(R Z5380 u20 20),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2320 109),Z6286,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3041,(R Z7030 u64 64),Z3041,Z3041⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4452,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1758,Z5593,Z1758,Z1758⟩,⟨(R u49 Z2492 49),Z6550,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3232 u64 64),(R (R Z7258 u99 99) u108 108),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z971,Z4612,Z971,Z971⟩,⟨Z1947,Z5787,Z1947,Z1947⟩,⟨Z2663,Z6676,Z2663,Z2663⟩,⟨Z3493,(R Z7494 u108 108),Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3503,Z7514,(R u1 Z9 1)⟩,⟨Z985,Z4652,Z985,Z985⟩,⟨Z1957,Z5816,Z1957,Z1957⟩,⟨Z2674,(R Z6688 u64 64),Z2674,Z2674⟩⟩,⟨⟨Z183,Z3761,(R Z7697 u99 99),Z183⟩,⟨Z1330,Z5173,Z1330,Z1330⟩,⟨Z2161,(R Z6098 u64 64),Z2161,Z2161⟩,⟨(R u113 Z2939 113),(R Z6854 u99 99),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z466,Z4216,(R (R Z7779 u99 99) u108 108),Z466⟩,⟨(R u93 Z1489 93),(R Z5388 u20 20),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2325 109),Z6362,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3046,Z7045,Z3046,Z3046⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4470 u32 32) u96 96),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1763,(R (R Z5603 u32 32) u96 96),Z1763,Z1763⟩,⟨(R u49 Z2505 49),Z6564,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3242,Z7266,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3620,(R Z7539 u108 108),(R u65 Z32 65)⟩,⟨Z1039,Z4700,Z1039,Z1039⟩,⟨(R u103 Z2006 103),Z5978,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2731,Z6728,Z2731,Z2731⟩⟩,⟨⟨(R u8 Z262 8),Z3827,(R Z7716 u108 108),(R u8 Z262 8)⟩,⟨Z1369,(R (R Z5262 u32 32) u96 96),Z1369,Z1369⟩,⟨Z2198,Z6146,Z2198,Z2198⟩,⟨Z2975,(R Z6877 u64 64),Z2975,Z2975⟩⟩,⟨⟨(R u76 Z501 76),(R (R (R Z4270 u20 20) u32 32) u96 96),(R (R Z7802 u64 64) u108 108),(R u76 Z501 76)⟩,⟨(R u93 Z1532 93),(R Z5440 u22 22),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2358 109),Z6408,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3072,Z7118,Z3072,Z3072⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4515 u32 32) u96 96),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1826,(R (R Z5657 u32 32) u96 96),Z1826,Z1826⟩,⟨Z2522,(R Z6588 u99 99),Z2522,Z2522⟩,⟨(R (R Z3316 u96 96) u120 120),(R Z7313 u108 108),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3668,(R Z7563 u64 64),(R u65 Z65 65)⟩,⟨(R Z1143 u88 88),(R Z5089 u22 22),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u56 Z2044 56),Z6010,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R Z2784 u120 120),Z6766,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u8 Z305 8),Z3873,(R Z7738 u99 99),(R u8 Z305 8)⟩,⟨Z1407,(R (R Z5321 u20 20) u22 22),Z1407,Z1407⟩,⟨Z2244,Z6204,Z2244,Z2244⟩,⟨Z2994,(R Z6970 u64 64),Z2994,Z2994⟩⟩,⟨⟨(R u76 Z539 76),(R (R (R Z4328 u22 22) u32 32) u96 96),(R Z7821 u108 108),(R u76 Z539 76)⟩,⟨(R Z1604 u96 96),(R Z5474 u22 22),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u109 Z2409 109),(R Z6448 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3102 u108 108),(R Z7152 u108 108),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4543 u32 32) u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1860,(R (R Z5715 u32 32) u96 96),Z1860,Z1860⟩,⟨(R u113 Z2554 113),Z6621,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3352,(R Z7352 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3724,(R Z7611 u64 64),(R u1 Z102 1)⟩,⟨(R u29 Z1255 29),Z5126,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2116 109),Z6052,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u56 (R u24 Z2844 24) 56),Z6831,(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨(R u8 Z366 8),(R Z4130 u22 22),Z7754,(R u8 Z366 8)⟩,⟨Z1448,(R (R (R Z5364 u20 20) u32 32) u96 96),Z1448,Z1448⟩,⟨(R u45 Z2299 45),Z6254,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3026,Z7011,Z3026,Z3026⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4384 u23 23),Z7846,(R u80 (R u76 Z592 76) 80)⟩,⟨Z1735,(R (R (R Z5536 u23 23) u32 32) u96 96),Z1735,Z1735⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6533 u99 99),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3196,Z7221,Z3196,Z3196⟩⟩,⟨⟨Z933,Z4584,Z933,Z933⟩,⟨Z1924,(R (R Z5742 u32 32) u96 96),Z1924,Z1924⟩,⟨(R u113 Z2602 113),(R (R Z6651 u64 64) u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3455,(R Z7380 u108 108),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3524,(R Z7521 u64 64),(R u65 Z19 65)⟩,⟨Z1018,Z4664,Z1018,Z1018⟩,⟨Z1964,Z5850,Z1964,Z1964⟩,⟨Z2678,Z6704,Z2678,Z2678⟩⟩,⟨⟨(R u1 Z195 1),Z3765,(R Z7702 u99 99),(R u1 Z195 1)⟩,⟨Z1348,Z5192,Z1348,Z1348⟩,⟨Z2180,Z6113,Z2180,Z2180⟩,⟨Z2953,Z6858,Z2953,Z2953⟩⟩,⟨⟨Z479,Z4228,(R Z7784 u99 99),Z479⟩,⟨(R u93 Z1493 93),(R Z5401 u20 20),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2330 45),Z6370,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3050,Z7084,Z3050,Z3050⟩⟩,⟨⟨(R Z695 u16 16),Z4476,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1787 u39 39),Z5611,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2509 113),(R Z6568 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3260,(R Z7272 u108 108),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3639,Z7543,(R u1 Z37 1)⟩,⟨(R u93 Z1070 93),Z4723,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z2013 103),Z5990,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u56 Z2745 56),Z6735,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z283,Z3842,(R Z7722 u64 64),Z283⟩,⟨Z1383,(R (R Z5267 u32 32) u96 96),Z1383,Z1383⟩,⟨Z2209,(R Z6168 u64 64),Z2209,Z2209⟩,⟨Z2982,Z6887,Z2982,Z2982⟩⟩,⟨⟨Z505,(R Z4277 u20 20),Z7806,Z505⟩,⟨(R u93 Z1536 93),(R Z5447 u22 22),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2362 109),(R Z6416 u99 99),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R Z3077 u64 64),(R Z7127 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z776,(R (R Z4519 u32 32) u96 96),Z776,Z776⟩,⟨Z1830,(R (R Z5662 u32 32) u96 96),Z1830,Z1830⟩,⟨(R u49 Z2526 49),(R (R Z6598 u64 64) u99 99),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3320,(R Z7319 u64 64),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3675,Z7582,(R u65 Z69 65)⟩,⟨(R Z1147 u88 88),(R Z5093 u22 22),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u8 Z2048 8),Z6018,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u56 Z2792 56),(R Z6778 u64 64),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z343,Z3878,Z7742,Z343⟩,⟨Z1411,(R (R Z5330 u20 20) u23 23),Z1411,Z1411⟩,⟨Z2250,Z6212,Z2250,Z2250⟩,⟨Z2998,Z6987,Z2998,Z2998⟩⟩,⟨⟨(R u76 Z544 76),(R Z4336 u22 22),(R Z7825 u108 108),(R u76 Z544 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5488 u22 22),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2420 109),(R Z6500 u99 99),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7172 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R Z906 u20 20) u22 22),(R (R Z4547 u32 32) u96 96),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨(R (R Z1868 u99 99) u108 108),(R (R Z5720 u32 32) u96 96),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u113 Z2558 113),(R Z6628 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3395,(R Z7361 u64 64),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3730,(R Z7616 u108 108),(R u65 Z116 65)⟩,⟨(R u93 Z1292 93),(R (R Z5139 u32 32) u96 96),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2133,Z6064,Z2133,Z2133⟩,⟨(R u56 (R u24 Z2853 24) 56),Z6840,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨Z406,(R (R Z4147 u32 32) u96 96),(R Z7765 u64 64),Z406⟩,⟨(R u76 Z1455 76),(R (R (R Z5370 u20 20) u32 32) u96 96),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u109 Z2313 109),Z6262,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3031,(R Z7016 u108 108),Z3031,Z3031⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R Z4415 u23 23),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨Z1750,(R (R (R Z5541 u23 23) u32 32) u96 96),Z1750,Z1750⟩,⟨(R u80 Z2471 80),Z6540,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3201,Z7242,Z3201,Z3201⟩⟩,⟨⟨(R (R Z958 u20 20) u23 23),Z4596,(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨Z1934,(R (R Z5750 u32 32) u96 96),Z1934,Z1934⟩,⟨(R u113 Z2614 113),Z6658,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3462,Z7390,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3575,(R Z7530 u64 64),(R u65 Z23 65)⟩,⟨Z1025,Z4672,Z1025,Z1025⟩,⟨Z1968,Z5954,Z1968,Z1968⟩,⟨(R u49 Z2682 49),Z6714,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3774,Z7707,(R u65 Z221 65)⟩,⟨Z1355,(R (R (R Z5211 u22 22) u32 32) u96 96),Z1355,Z1355⟩,⟨(R Z2185 u108 108),Z6120,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2964,(R Z6863 u108 108),Z2964,Z2964⟩⟩,⟨⟨(R u76 Z488 76),Z4244,(R (R Z7793 u64 64) u99 99),(R u76 Z488 76)⟩,⟨(R u93 Z1497 93),(R Z5416 u20 20),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2334 45),Z6378,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3055,(R Z7088 u108 108),Z3055,Z3055⟩⟩,⟨⟨Z715,Z4503,Z715,Z715⟩,⟨Z1818,Z5620,Z1818,Z1818⟩,⟨(R u113 Z2513 113),(R (R Z6574 u99 99) u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3293,(R (R Z7277 u64 64) u108 108),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3647,(R Z7547 u108 108),(R u1 Z41 1)⟩,⟨(R u93 Z1083 93),Z4732,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 (R Z2025 u99 99) 103),Z5998,(R u103 (R Z2025 u99 99) 103),(R u103 (R Z2025 u99 99) 103)⟩,⟨Z2770,Z6740,Z2770,Z2770⟩⟩,⟨⟨Z293,Z3854,(R Z7729 u64 64),Z293⟩,⟨Z1394,Z5311,Z1394,Z1394⟩,⟨Z2231,Z6180,Z2231,Z2231⟩,⟨Z2986,(R Z6894 u108 108),Z2986,Z2986⟩⟩,⟨⟨Z529,(R Z4292 u20 20),Z7810,Z529⟩,⟨(R u29 Z1566 29),(R (R (R Z5455 u22 22) u32 32) u96 96),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2381,(R Z6424 u108 108),Z2381,Z2381⟩,⟨Z3083,(R Z7136 u64 64),Z3083,Z3083⟩⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u96 96),(R (R Z4529 u32 32) u96 96),(R (R u80 (R Z827 u72 72) 80) u96 96),(R (R u80 (R Z827 u72 72) 80) u96 96)⟩,⟨Z1834,Z5674,Z1834,Z1834⟩,⟨(R u49 Z2530 49),Z6606,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3327,Z7327,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z88,Z3710,Z7589,Z88⟩,⟨Z1194,(R (R (R Z5104 u23 23) u32 32) u96 96),Z1194,Z1194⟩,⟨(R u103 Z2058 103),(R Z6026 u64 64),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u103 Z2829 103),Z6801,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z347 u72 72),Z3882,Z7746,(R Z347 u72 72)⟩,⟨(R (R (R Z1434 u12 12) u20 20) u32 32),(R Z5345 u20 20),(R (R (R Z1434 u12 12) u20 20) u32 32),(R (R (R Z1434 u12 12) u20 20) u32 32)⟩,⟨Z2259,Z6224,Z2259,Z2259⟩,⟨Z3006,(R Z6994 u108 108),Z3006,Z3006⟩⟩,⟨⟨(R u76 Z548 76),(R Z4359 u22 22),(R (R Z7831 u64 64) u108 108),(R u76 Z548 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5514 u23 23),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2424 109),Z6512,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7185,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z921,(R (R Z4552 u32 32) u96 96),Z921,Z921⟩,⟨(R u45 Z1879 45),(R (R Z5732 u32 32) u96 96),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u49 Z2578 49),(R Z6634 u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3424,(R Z7365 u99 99),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3737,Z7625,(R u65 Z128 65)⟩,⟨Z1307,(R (R Z5145 u32 32) u96 96),Z1307,Z1307⟩,⟨Z2146,(R Z6074 u108 108),Z2146,Z2146⟩,⟨Z2893,Z6846,Z2893,Z2893⟩⟩,⟨⟨(R u65 Z440 65),Z4168,(R Z7770 u99 99),(R u65 Z440 65)⟩,⟨(R u29 Z1472 29),(R Z5375 u20 20),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2317 109),Z6274,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3035,(R (R Z7021 u64 64) u108 108),Z3035,Z3035⟩⟩,⟨⟨(R u76 Z605 76),Z4432,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1755,(R (R Z5587 u32 32) u96 96),Z1755,Z1755⟩,⟨(R u80 Z2481 80),(R Z6544 u108 108),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3208,Z7249,Z3208,Z3208⟩⟩,⟨⟨Z968,Z4603,Z968,Z968⟩,⟨Z1943,Z5768,Z1943,Z1943⟩,⟨(R u56 Z2645 56),(R Z6670 u64 64),(R u56 Z2645 56),(R u56 Z2645 56)⟩,⟨Z3467,Z7490,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3589,(R Z7534 u99 99),(R u65 Z27 65)⟩,⟨Z1035,Z4684,Z1035,Z1035⟩,⟨Z1973,Z5964,Z1973,Z1973⟩,⟨(R u113 Z2708 113),Z6721,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3799,(R Z7712 u108 108),(R u65 Z233 65)⟩,⟨Z1359,(R (R Z5247 u32 32) u96 96),Z1359,Z1359⟩,⟨Z2189,(R Z6134 u99 99),Z2189,Z2189⟩,⟨Z2969,(R Z6867 u108 108),Z2969,Z2969⟩⟩,⟨⟨(R u76 Z497 76),Z4252,(R Z7798 u108 108),(R u76 Z497 76)⟩,⟨(R u29 Z1506 29),(R Z5433 u22 22),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2338 45),Z6392,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3062,Z7093,Z3062,Z3062⟩⟩,⟨⟨(R Z746 u16 16),Z4511,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1822,Z5651,Z1822,Z1822⟩,⟨(R u113 Z2517 113),(R Z6580 u99 99),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R (R Z3312 u96 96) u120 120),Z7307,(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3654,(R (R Z7551 u64 64) u108 108),(R u1 Z45 1)⟩,⟨Z1138,(R Z5079 u20 20),Z1138,Z1138⟩,⟨(R u103 (R Z2029 u99 99) 103),(R Z6003 u108 108),(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨Z2780,(R Z6755 u99 99),Z2780,Z2780⟩⟩,⟨⟨(R Z297 u72 72),Z3860,(R Z7733 u99 99),(R Z297 u72 72)⟩,⟨Z1401,(R (R (R (R Z5316 u20 20) u22 22) u32 32) u96 96),Z1401,Z1401⟩,⟨(R (R Z2239 u99 99) u108 108),Z6194,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z2990,Z6951,Z2990,Z2990⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z4314 u22 22) u23 23),(R Z7817 u64 64),(R Z534 u12 12)⟩,⟨(R u93 Z1592 93),(R (R (R Z5461 u22 22) u32 32) u96 96),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2386 45),Z6436,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3091,(R (R Z7144 u64 64) u99 99),Z3091,Z3091⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4534 u32 32) u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1838,(R (R Z5710 u32 32) u96 96),Z1838,Z1838⟩,⟨(R u113 Z2550 113),Z6614,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3335,(R Z7346 u108 108),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3718,(R Z7599 u99 99),(R u1 Z92 1)⟩,⟨(R Z1198 u88 88),(R Z5113 u23 23),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2083,Z6036,Z2083,Z2083⟩,⟨(R u103 Z2833 103),(R Z6811 u108 108),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z3938,(R Z7750 u108 108),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1441,(R Z5354 u20 20),Z1441,Z1441⟩,⟨(R Z2267 u12 12),Z6242,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3016,(R (R Z7002 u99 99) u108 108),Z3016,Z3016⟩⟩,⟨⟨Z555,(R Z4372 u23 23),Z7840,Z555⟩,⟨Z1729,(R Z5531 u23 23),Z1729,Z1729⟩,⟨(R Z2456 u64 64),Z6524,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3181 u64 64),(R Z7208 u108 108),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z926,Z4566,Z926,Z926⟩,⟨(R u109 Z1906 109),(R (R Z5737 u32 32) u96 96),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2588 49),(R Z6644 u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3430,(R Z7376 u64 64),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3756,Z7689,(R u76 Z175 76)⟩,⟨Z1323,Z5158,Z1323,Z1323⟩,⟨Z2156,Z6086,Z2156,Z2156⟩,⟨(R u113 Z2927 113),(R Z6850 u99 99),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4210 u32 32) u96 96),(R (R Z7775 u64 64) u99 99),(R u65 Z452 65)⟩,⟨(R u93 Z1485 93),(R Z5381 u20 20),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2321 109),Z6288,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3042,(R Z7033 u64 64),Z3042,Z3042⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4459,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1759,(R (R Z5598 u32 32) u96 96),Z1759,Z1759⟩,⟨(R u49 Z2494 49),Z6552,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R Z3233 u64 64),(R Z7259 u99 99),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z979,Z4615,Z979,Z979⟩,⟨Z1948,Z5788,Z1948,Z1948⟩,⟨Z2664,Z6678,Z2664,Z2664⟩,⟨Z3495,Z7495,Z3495,Z3495⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38794 ok38794)
