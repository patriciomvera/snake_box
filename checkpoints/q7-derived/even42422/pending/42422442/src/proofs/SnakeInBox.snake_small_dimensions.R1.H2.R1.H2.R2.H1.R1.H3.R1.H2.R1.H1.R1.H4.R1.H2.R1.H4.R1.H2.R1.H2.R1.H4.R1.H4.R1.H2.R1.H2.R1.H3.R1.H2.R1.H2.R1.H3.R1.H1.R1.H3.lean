import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s29901 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1135006073083625524) (lf 155655) (lf 155655)) (node (lf 134153036538020) (lf 9298077839840896450600) (lf 134153036538020) (lf 134153036538020)) (node (lf 1876163) (lf 17046683712) (lf 1876163) (lf 1876163)) (node (lf 17249018089) (lf 91268860657676) (lf 17249018089) (lf 17249018089))) (node (node (lf 112711552835717) (lf 786499) (lf 112711552835717) (lf 112711552835717)) (node (lf 16980091053) (lf 918828888426643500) (lf 16980091053) (lf 16980091053)) (node (lf 136905372803303) (lf 139652204838996) (lf 136905372803303) (lf 136905372803303)) (node (lf 3522833) (lf 17181229094) (lf 3522833) (lf 3522833))) (node (node (lf 6641602578041397330052) (lf 95661806960656) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57729259970569) (lf 138550143057966) (lf 57729259970569) (lf 57729259970569)) (node (lf 69826438291503) (lf 17181925396) (lf 69826438291503) (lf 69826438291503)) (node (lf 3391835) (lf 1153055658985029712) (lf 3391835) (lf 3391835))) (node (node (lf 11068532857727317475340) (lf 1144030862041055248) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 64327135043605) (lf 9298239976024551850036) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104933028053) (lf 1130534363923857512) (lf 139104933028053) (lf 139104933028053)) (lf 116559171977232))) (node (node (node (lf 1089541) (lf 1135007172595253302) (lf 1089541) (lf 1089541)) (node (lf 1107989974220161190) (lf 1080956277062631464) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 7852630117) (lf 1144050653250650176) (lf 7852630117) (lf 7852630117)) (node (lf 9445872513900345131196) (lf 9529917454) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1225023080250834952) (lf 116561319559252) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 1441187619047702584) (lf 9371909854331165917228) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8855486620552901755048) (lf 963886874932985940) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3162407) (lf 2097208) (lf 3162407) (lf 3162407))) (node (node (lf 96218610196615) (lf 1116991671687872528) (lf 96218610196615) (lf 96218610196615)) (node (lf 44535388872717) (lf 9298239972726016966702) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856946281) (lf 1130511269750145062) (lf 62129856946281) (lf 62129856946281)) (lf 3228009)) (node (node (lf 25841409253391) (lf 9150359772062875484200) (lf 25841409253391) (lf 25841409253391)) (node (lf 1108007568553951430) (lf 112162400469046) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 66528440377431) (lf 108856348934152) (lf 66528440377431) (lf 66528440377431)) (lf 92369916264488))) (node (node (node (lf 4764803079) (lf 138551552344128) (lf 4764803079) (lf 4764803079)) (node (lf 11511308765289750364200) (lf 7527082324569524437036) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 7986815079) (lf 963880277863219272) (lf 7986815079) (lf 7986815079)) (node (lf 9408965512754617893054) (lf 140753863868436) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 156134677839884) (lf 139651063988320) (lf 156134677839884) (lf 156134677839884)) (node (lf 97926681115941660810297348) (lf 9297969756748374245422) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 68727060930637) (lf 1144046255204073568) (lf 68727060930637) (lf 68727060930637)) (node (lf 3424565) (lf 135255768875116) (lf 3424565) (lf 3424565))) (node (node (lf 57728185999399) (lf 116553870213136) (lf 57728185999399) (lf 57728185999399)) (node (lf 130306960629957) (lf 1116991671687970868) (lf 130306960629957) (lf 130306960629957)) (node (lf 141303419314385) (lf 16846274670) (lf 141303419314385) (lf 141303419314385)) (lf 3252619)) (node (node (lf 8781505959233624260750) (lf 8855247895680004816936) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1810643) (lf 963870382258569270) (lf 1810643) (lf 1810643)) (node (lf 140204310421719) (lf 15570108424) (lf 140204310421719) (lf 140204310421719)) (lf 954870334929666092))) (node (node (node (lf 9597722763) (lf 112161125564492) (lf 9597722763) (lf 9597722763)) (node (lf 2056371) (lf 9150404810258172526636) (lf 2056371) (lf 2056371)) (node (lf 16577781927) (lf 9371900864724097204300) (lf 16577781927) (lf 16577781927)) (node (lf 3293443) (lf 91270471270436) (lf 3293443) (lf 3293443))) (node (node (lf 29140078370853) (lf 1144006672784883728) (lf 29140078370853) (lf 29140078370853)) (node (lf 12027736550504384708614) (lf 1116988373153087534) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 139104396091597) (lf 138005084798984) (lf 139104396091597) (lf 139104396091597)) (node (lf 3522881) (lf 140753058463800) (lf 3522881) (lf 3522881))) (node (node (lf 1400875) (lf 112156629106704) (lf 1400875) (lf 1400875)) (node (lf 62128917192721) (lf 131953475846196) (lf 62128917192721) (lf 62128917192721)) (node (lf 68727597867123) (lf 1130531062973005892) (lf 68727597867123) (lf 68727597867123)) (lf 3383707)) (node (node (lf 64324987412501) (lf 1116985074618204200) (lf 64324987412501) (lf 64324987412501)) (node (lf 8523620447) (lf 109957605818432) (lf 8523620447) (lf 8523620447)) (node (lf 66528440295481) (lf 1044949469739221000) (lf 66528440295481) (lf 66528440295481)) (lf 107214061436974)))) (node (node (node (node (lf 1204357) (lf 100066497396790) (lf 1204357) (lf 1204357)) (node (lf 65424767508519) (lf 11275075624) (lf 65424767508519) (lf 65424767508519)) (node (lf 1892547) (lf 1135023662652096576) (lf 1892547) (lf 1892547)) (node (lf 2072827) (lf 114358605185036) (lf 2072827) (lf 2072827))) (node (node (lf 112161729912964) (lf 16107724912) (lf 112161729912964) (lf 112161729912964)) (node (lf 4362592303) (lf 117659287601196) (lf 4362592303) (lf 4362592303)) (node (lf 136904835915945) (lf 138552827412566) (lf 136904835915945) (lf 136904835915945)) (node (lf 3211543) (lf 9002947947960004640806) (lf 3211543) (lf 3211543))) (node (node (lf 8412526040113556504708) (lf 1080959575597105168) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128106595147973) (lf 8855392014166615818286) (lf 128106595147973) (lf 128106595147973)) (node (lf 132507192090799) (lf 138001863180310) (lf 132507192090799) (lf 132507192090799)) (node (lf 3440993) (lf 1153055660864077932) (lf 3440993) (lf 3440993))) (node (node (lf 130303739125901) (lf 1144046255204073488) (lf 130303739125901) (lf 130303739125901)) (node (lf 16443416787) (lf 900819985864589366) (lf 16443416787) (lf 16443416787)) (node (lf 139104664461525) (lf 1130537662727225452) (lf 139104664461525) (lf 139104664461525)) (lf 136352529055760))) (node (node (node (lf 2483134469) (lf 112163272884288) (lf 2483134469) (lf 2483134469)) (node (lf 1107989974220161190) (lf 9372062974519473537064) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15906709733) (lf 9150503904843137646664) (lf 15906709733) (lf 15906709733)) (node (lf 2089087) (lf 1098956382189060110) (lf 2089087) (lf 2089087))) (node (node (lf 14161436819) (lf 1144030866671910996) (lf 14161436819) (lf 14161436819)) (node (lf 175926223011896) (lf 1144008871808598060) (lf 175926223011896) (lf 175926223011896)) (node (lf 7449976939) (lf 1135023662652194900) (lf 7449976939) (lf 7449976939)) (node (lf 3326247) (lf 17181474884) (lf 3326247) (lf 3326247))) (node (node (lf 100617059360903) (lf 900819985864507408) (lf 100617059360903) (lf 100617059360903)) (node (lf 12248998395249496195084) (lf 7379517383576880857140) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1657386792662171728) (lf 1130533259983028262) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 3195245)) (node (node (lf 11142328850567594852390) (lf 7379481348182792060968) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16711868617) (lf 9150503894947532996662) (lf 16711868617) (lf 16711868617)) (node (lf 69826975260727) (lf 11006148616) (lf 69826975260727) (lf 69826975260727)) (lf 878300894926897196))) (node (node (node (lf 11208351879) (lf 13423370312) (lf 11208351879) (lf 11208351879)) (node (lf 516139) (lf 810742497369554988) (lf 516139) (lf 516139)) (node (lf 7449927719) (lf 9150666034429723279432) (lf 7449927719) (lf 7449927719)) (node (lf 141304224751857) (lf 458774) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 1826959) (lf 1144052854756982908) (lf 1826959) (lf 1826959)) (node (lf 112713432342661) (lf 100067235512366) (lf 112713432342661) (lf 112713432342661)) (node (lf 110016382146554406048989228) (lf 9372081028500401651824) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3178809) (lf 17181884534) (lf 3178809) (lf 3178809))) (node (node (lf 57727112224777) (lf 138546787123216) (lf 57727112224777) (lf 57727112224777)) (node (lf 8707800064226900869260) (lf 900818887963639860) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1153054011731837136) (lf 2097403) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3449251)) (node (node (lf 7717969971) (lf 7379517376979811090472) (lf 7717969971) (lf 7717969971)) (node (lf 1827019) (lf 1080963973644025910) (lf 1827019) (lf 1827019)) (node (lf 140204310323383) (lf 107756703383560) (lf 140204310323383) (lf 140204310323383)) (lf 1080958479508570156))) (node (node (node (lf 13624270987) (lf 1117004870861127756) (lf 13624270987) (lf 13624270987)) (node (lf 4362575925) (lf 11543248940) (lf 4362575925) (lf 4362575925)) (node (lf 66528037642343) (lf 1080976068271931468) (lf 66528037642343) (lf 66528037642343)) (node (lf 3416479) (lf 127554355527716) (lf 3416479) (lf 3416479))) (node (node (lf 88255274378863047984037892) (lf 94562295316496) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1035937878814244998) (lf 900815589428756526) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 139104127590573) (lf 16845471756) (lf 139104127590573) (lf 139104127590573)) (node (lf 3260741) (lf 1153030369411907652) (lf 3260741) (lf 3260741))) (node (node (lf 11745468587) (lf 1144026463994478608) (lf 11745468587) (lf 11745468587)) (node (lf 16107839688) (lf 954862083492184116) (lf 16107839688) (lf 16107839688)) (node (lf 68727597867061) (lf 1130538759554515012) (lf 68727597867061) (lf 68727597867061)) (lf 3539327)) (node (node (lf 64324987297813) (lf 109962437656616) (lf 64324987297813) (lf 64324987297813)) (node (lf 2089183) (lf 13690830912) (lf 2089183) (lf 2089183)) (node (lf 1693419988264583224) (lf 140753058463752) (lf 1693419988264583224) (lf 1693419988264583224)) (lf 12080930868)))) (node (node (node (node (lf 1204359) (lf 954863187500105782) (lf 1204359) (lf 1204359)) (node (lf 65424633258007) (lf 139649252048936) (lf 65424633258007) (lf 65424633258007)) (node (lf 1925283) (lf 1117010363385823296) (lf 1925283) (lf 1925283)) (node (lf 2072701) (lf 135249326424076) (lf 2072701) (lf 2072701))) (node (node (lf 11745222791) (lf 16913031292) (lf 11745222791) (lf 11745222791)) (node (lf 8523341871) (lf 138550008840236) (lf 8523341871) (lf 8523341871)) (node (lf 132506789388457) (lf 16912449632) (lf 132506789388457) (lf 132506789388457)) (node (lf 3375389) (lf 13153894456) (lf 3375389) (lf 3375389))) (node (node (lf 56628540153895) (lf 819754091852234768) (lf 56628540153895) (lf 56628540153895)) (node (lf 15638077641) (lf 963865984212058158) (lf 15638077641) (lf 15638077641)) (node (lf 140203773485231) (lf 138005084798998) (lf 140203773485231) (lf 140203773485231)) (lf 3539297)) (node (node (lf 130304812884109) (lf 6641602578033813061672) (lf 130304812884109) (lf 130304812884109)) (node (lf 1098999269653364932) (lf 100062001102902) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9298276040563618513108) (lf 1130538762775740532) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 783718705078321192))) (node (node (node (lf 4630814725) (lf 1597504) (lf 4630814725) (lf 4630814725)) (node (lf 35737953558569) (lf 783720899605282860) (lf 35737953558569) (lf 35737953558569)) (node (lf 16443613413) (lf 13422559304) (lf 16443613413) (lf 16443613413)) (node (lf 14093884496544365527102) (lf 2097172) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 5704687637) (lf 1135024764781297750) (lf 5704687637) (lf 5704687637)) (node (lf 680003) (lf 9372080991117006307372) (lf 680003) (lf 680003)) (node (lf 15906726059) (lf 9372062998708729348180) (lf 15906726059) (lf 15906726059)) (node (lf 3244331) (lf 127557308317776) (lf 3244331) (lf 3244331))) (node (node (lf 8486285992611741450374) (lf 100062001020944) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 130305886871749) (lf 7896026217641687826484) (lf 130305886871749) (lf 130305886871749)) (node (lf 141303419363565) (lf 140754334040102) (lf 141303419363565) (lf 141303419363565)) (lf 3285391)) (node (node (lf 96218744414351) (lf 9371729708147047514152) (lf 96218744414351) (lf 96218744414351)) (node (lf 1745097) (lf 12214599734) (lf 1745097) (lf 1745097)) (node (lf 113038991888536552793096246) (lf 11140382728) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (lf 900814494413422636))) (node (node (node (lf 22541129293831) (lf 1135017070347386952) (lf 22541129293831) (lf 22541129293831)) (node (lf 1564861) (lf 9371756731943835041836) (lf 1564861) (lf 1564861)) (node (lf 16040927463) (lf 117661435084876) (lf 16040927463) (lf 16040927463)) (node (lf 141304291852528) (lf 16509747222) (lf 141304291852528) (lf 141304291852528))) (node (node (lf 319523) (lf 819747494782369808) (lf 319523) (lf 319523)) (node (lf 7822338331541218279556) (lf 8855256906177794457646) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 132507057873101) (lf 137999849668616) (lf 132507057873101) (lf 132507057873101)) (node (lf 3473723) (lf 140750642249784) (lf 3473723) (lf 3473723))) (node (node (lf 10920940896786378424328) (lf 954873077803057168) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1712209) (lf 7896125296833490157620) (lf 1712209) (lf 1712209)) (node (lf 16577896691) (lf 138004682096696) (lf 16577896691) (lf 16577896691)) (lf 3375485)) (node (node (lf 12282388627) (lf 819747497601056808) (lf 12282388627) (lf 12282388627)) (node (lf 2056395) (lf 9298239977124063477814) (lf 2056395) (lf 2056395)) (node (lf 9372063017957968363702) (lf 129749620293640) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 810743594935025710))) (node (node (node (lf 3020005387) (lf 14227767331) (lf 3020005387) (lf 3020005387)) (node (lf 4094074925) (lf 1144008871808335916) (lf 4094074925) (lf 4094074925)) (node (lf 62129453998121) (lf 9372026965513663807564) (lf 62129453998121) (lf 62129453998121)) (node (lf 3547567) (lf 1107975676205924388) (lf 3547567) (lf 3547567))) (node (node (lf 95119098552453) (lf 954857684640038928) (lf 95119098552453) (lf 95119098552453)) (node (lf 44535120453701) (lf 8855355985369596788782) (lf 44535120453701) (lf 44535120453701)) (node (lf 9298240007368016167084) (lf 137999715434516) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3211591) (lf 1153049061109858372) (lf 3211591) (lf 3211591))) (node (node (lf 15772016811) (lf 16107044880) (lf 15772016811) (lf 15772016811)) (node (lf 14430150867) (lf 963869282746941492) (lf 14430150867) (lf 14430150867)) (node (lf 68727329169461) (lf 1130537660177088582) (lf 68727329169461) (lf 68727329169461)) (lf 100060054863888)) (node (node (lf 93091568025198314593222676) (lf 8855337967672552390696) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 193520556818512) (lf 1117004865827602496) (lf 193520556818512) (lf 193520556818512)) (node (lf 136905775554793) (lf 738667307118788620) (lf 136905775554793) (lf 136905775554793)) (lf 963869287243235380)))) (node (node (node (node (lf 1335435) (lf 107214598307894) (lf 1335435) (lf 1335435)) (node (lf 93696104730989123407855638) (lf 9298113868637915480104) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1876069) (lf 139646433230912) (lf 1876069) (lf 1876069)) (node (lf 1711436586065690684) (lf 140746884055052) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 44531361898505) (lf 963886879429279828) (lf 44531361898505) (lf 44531361898505)) (node (lf 1564847) (lf 9150539918246993887276) (lf 1564847) (lf 1564847)) (node (lf 132506789159081) (lf 139654083887216) (lf 132506789159081) (lf 132506789159081)) (node (lf 3490077) (lf 15838576696) (lf 3490077) (lf 3490077))) (node (node (lf 88859811084653856798556166) (lf 12080021520) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13758980235) (lf 1080959575597514798) (lf 13758980235) (lf 13758980235)) (node (lf 1144046262788374702) (lf 137999715598372) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3309923)) (node (node (lf 1062952877763674252) (lf 94569274638376) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14430134471) (lf 1144014369366474806) (lf 14430134471) (lf 14430134471)) (node (lf 9298262528114529304756) (lf 9395339272) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 918826693899681832))) (node (node (node (lf 107763146522757) (lf 13087014976) (lf 107763146522757) (lf 107763146522757)) (node (lf 66524816023605) (lf 9371729710346070769708) (lf 66524816023605) (lf 66524816023605)) (node (lf 16443547813) (lf 139651399532616) (lf 16443547813) (lf 16443547813)) (node (lf 9445881521099734106334) (lf 936856480001851412) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1252047976952643590) (lf 136350381572192) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 1728707) (lf 7896017207143898185774) (lf 1728707) (lf 1728707)) (node (lf 9224444023324234301610) (lf 1144031961552781398) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3457325) (lf 135253889826896) (lf 3457325) (lf 3457325))) (node (node (lf 31338833174565) (lf 1144014369366392848) (lf 31338833174565) (lf 31338833174565)) (node (lf 130306155323589) (lf 900818886352961588) (lf 130306155323589) (lf 130306155323589)) (node (lf 141303419363537) (lf 16845946950) (lf 141303419363537) (lf 141303419363537)) (lf 3482023)) (node (node (lf 1071961176664260774) (lf 7527082322370501181480) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 778323) (lf 954863183003811894) (lf 778323) (lf 778323)) (node (lf 140204444672215) (lf 458760) (lf 140204444672215) (lf 140204444672215)) (lf 11544059948))) (node (node (node (lf 9740061023700435124228) (lf 954875284275494988) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1564851) (lf 100067101294636) (lf 1564851) (lf 1564851)) (node (lf 16577847527) (lf 138552156323916) (lf 16577847527) (lf 16577847527)) (node (lf 3195139) (lf 1098992666072973334) (lf 3195139) (lf 3195139))) (node (node (lf 1368227) (lf 11274616848) (lf 1368227) (lf 1368227)) (node (lf 1630279) (lf 918829986595995694) (lf 1630279) (lf 1630279)) (node (lf 130307900154029) (lf 138001997414408) (lf 130307900154029) (lf 130307900154029)) (node (lf 3408193) (lf 1044949469739221048) (lf 3408193) (lf 3408193))) (node (node (lf 127554691580068) (lf 1135017065582231568) (lf 127554691580068) (lf 127554691580068)) (node (lf 62127843418129) (lf 9371864822732938641460) (lf 62127843418129) (lf 62127843418129)) (node (lf 16577880243) (lf 17180876856) (lf 16577880243) (lf 16577880243)) (lf 3473789)) (node (node (lf 1482805) (lf 900812289283194920) (lf 1482805) (lf 1482805)) (node (lf 16980353229) (lf 9372080996614564446262) (lf 16980353229) (lf 16980353229)) (node (lf 9372058511608756486326) (lf 936856480001851400) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 918829992434565166))) (node (node (node (lf 42334217707533) (lf 14362001475) (lf 42334217707533) (lf 42334217707533)) (node (lf 8389107757) (lf 9298059827641410191404) (lf 8389107757) (lf 8389107757)) (node (lf 108807456308923179341512744) (lf 14227865684) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3293449) (lf 114360350015526) (lf 3293449) (lf 3293449))) (node (node (lf 125905424130181) (lf 1135001672419213328) (lf 125905424130181) (lf 125905424130181)) (node (lf 44535120453641) (lf 117659421818926) (lf 44535120453641) (lf 44535120453641)) (node (lf 9298240007367613317292) (lf 138001863180308) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3424597) (lf 1153049061244076102) (lf 3424597) (lf 3424597))) (node (node (lf 59926403964965) (lf 116554675683344) (lf 59926403964965) (lf 59926403964965)) (node (lf 14430134419) (lf 1116991671688233012) (lf 14430134419) (lf 14430134419)) (node (lf 139104664576213) (lf 1130533262801600592) (lf 139104664576213) (lf 139104664576213)) (lf 112163272884240)) (node (node (lf 1098981675319574692) (lf 7822338313941447966760) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 106994141370981130044981282) (lf 786496) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 16712130793) (lf 936825693675880460) (lf 16712130793) (lf 16712130793)) (lf 98962489499700))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1135014320561684532) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1499191) (lf 9371864816135868874792) (lf 1499191) (lf 1499191)) (node (lf 1876131) (lf 116554675683392) (lf 1876131) (lf 1876131)) (node (lf 1153058410315284712) (lf 9395699724) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 94567463469188) (lf 1597536) (lf 94567463469188) (lf 94567463469188)) (node (lf 138551150149804) (lf 9150503889449974857772) (lf 138551150149804) (lf 138551150149804)) (node (lf 132506789404873) (lf 14362083414) (lf 132506789404873) (lf 132506789404873)) (node (lf 3195157) (lf 1062940778772758566) (lf 3195157) (lf 3195157))) (node (node (lf 8412526040113757855906) (lf 918829986595848208) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57729796874249) (lf 139649654702126) (lf 57729796874249) (lf 57729796874249)) (node (lf 13503521126143666995246) (lf 137999849668630) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3318163) (lf 1153056758496673872) (lf 3318163) (lf 3318163))) (node (node (lf 11068532865973856059404) (lf 136347495694352) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1531287650685304900) (lf 9298276004821570879540) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 139104933028021) (lf 1130537662458789992) (lf 139104933028021) (lf 139104933028021)) (lf 116561319460880))) (node (node (node (lf 1409359877) (lf 1135014320695902262) (lf 1409359877) (lf 1409359877)) (node (lf 135252682399922) (lf 1116985074618466344) (lf 135252682399922) (lf 135252682399922)) (node (lf 7315693637) (lf 1144052852273938496) (lf 7315693637) (lf 7315693637)) (node (lf 9445872513900345000124) (lf 114358739402766) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1204243) (lf 1117009266760155220) (lf 1204243) (lf 1204243)) (node (lf 1441187619047702584) (lf 1080958476085887020) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 9150634525732254580904) (lf 9371909876321398472788) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3211559) (lf 108864805060676) (lf 3211559) (lf 3211559))) (node (node (lf 127005338443943) (lf 1135006070465789968) (lf 127005338443943) (lf 127005338443943)) (node (lf 59928820162573) (lf 9372026949020989390894) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129856946257) (lf 1130512369261789222) (lf 62129856946257) (lf 62129856946257)) (lf 3309929)) (node (node (lf 61026049810471) (lf 9297933724652820332584) (lf 61026049810471) (lf 61026049810471)) (node (lf 14430150857) (lf 7822338321638029361206) (lf 14430150857) (lf 14430150857)) (node (lf 69827109511255) (lf 114354578161672) (lf 69827109511255) (lf 69827109511255)) (lf 107213658783784))) (node (node (node (lf 2617434119) (lf 139648916504640) (lf 2617434119) (lf 2617434119)) (node (lf 516157) (lf 98967589650476) (lf 516157) (lf 516157)) (node (lf 7047274567) (lf 1080973869248675912) (lf 7047274567) (lf 7047274567)) (node (lf 141304359002361) (lf 11140382742) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 19059408916) (lf 1117024657037197347) (lf 19059408916) (lf 19059408916)) (node (lf 97926681115943859833552900) (lf 9371756733043346669614) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 68727060930605) (lf 1135043453861691488) (lf 68727060930605) (lf 68727060930605)) (node (lf 3506485) (lf 17181802604) (lf 3506485) (lf 3506485))) (node (node (lf 57727112241161) (lf 6442975248) (lf 57727112241161) (lf 57727112241161)) (node (lf 130305886822541) (lf 1135006070465888308) (lf 130305886822541) (lf 130305886822541)) (node (lf 9445818464107210014928) (lf 16846323828) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3342711)) (node (node (lf 1466419) (lf 9297969753449839362088) (lf 1466419) (lf 1466419)) (node (lf 1810635) (lf 8855401025763917086774) (lf 1810635) (lf 1810635)) (node (lf 140204310421687) (lf 15972810760) (lf 140204310421687) (lf 140204310421687)) (lf 963864884029186092))) (node (node (node (lf 11476770955) (lf 112156629106755) (lf 11476770955) (lf 11476770955)) (node (lf 2056363) (lf 9297978762848117375020) (lf 2056363) (lf 2056363)) (node (lf 15503777959) (lf 963882476886474828) (lf 15503777959) (lf 15503777959)) (node (lf 3318163) (lf 8707610890496253411364) (lf 3318163) (lf 3318163))) (node (node (lf 29140078338053) (lf 783720896249823248) (lf 29140078338053) (lf 29140078338053)) (node (lf 127008023044231) (lf 1135002771931004974) (lf 127008023044231) (lf 127008023044231)) (node (lf 139104396091565) (lf 138005219033096) (lf 139104396091565) (lf 139104396091565)) (node (lf 3547567) (lf 140753863868472) (lf 3547567) (lf 3547567))) (node (node (lf 3154485291) (lf 1080976068271767568) (lf 3154485291) (lf 3154485291)) (node (lf 132505178579145) (lf 136351522422836) (lf 132505178579145) (lf 132505178579145)) (node (lf 68727329415221) (lf 1130533261996294212) (lf 68727329415221) (lf 68727329415221)) (lf 3408255)) (node (node (lf 31339638464533) (lf 1134999473396121640) (lf 31339638464533) (lf 31339638464533)) (node (lf 8523604055) (lf 1117002666804314176) (lf 8523604055) (lf 8523604055)) (node (lf 66528306077753) (lf 1098992666072973320) (lf 66528306077753) (lf 66528306077753)) (lf 819754099167117364)))) (node (node (node (node (lf 1335429) (lf 900827140072210486) (lf 1335429) (lf 1335429)) (node (lf 65424767508503) (lf 131952670539816) (lf 65424767508503) (lf 65424767508503)) (node (lf 1892515) (lf 1144030862041055296) (lf 1892515) (lf 1892515)) (node (lf 2089211) (lf 127552744914956) (lf 2089211) (lf 2089211))) (node (node (lf 1171471) (lf 16643981379) (lf 1171471) (lf 1171471)) (node (lf 8523358271) (lf 11543511084) (lf 8523358271) (lf 8523358271)) (node (lf 128108608430249) (lf 139652339056726) (lf 128108608430249) (lf 128108608430249)) (node (lf 3277079) (lf 1153035864956862502) (lf 3277079) (lf 3277079))) (node (node (lf 1368103) (lf 1116988373152940048) (lf 1368103) (lf 1368103)) (node (lf 14027399367) (lf 9150539919346505515054) (lf 14027399367) (lf 14027399367)) (node (lf 140203907735783) (lf 138004279394326) (lf 140203907735783) (lf 140203907735783)) (node (lf 3473761) (lf 1153056760912593012) (lf 3473761) (lf 3473761))) (node (node (lf 103915460010125) (lf 1135043453861691408) (lf 103915460010125) (lf 103915460010125)) (node (lf 14832804037) (lf 918834384642506806) (lf 14832804037) (lf 14832804037)) (node (lf 139104664461493) (lf 140754334613612) (lf 139104664461493) (lf 139104664461493)) (lf 138551552344080))) (node (node (node (lf 4630618117) (lf 524323) (lf 4630618117) (lf 4630618117)) (node (lf 35737953558581) (lf 6641611587432091074604) (lf 35737953558581) (lf 35737953558581)) (node (lf 16443580645) (lf 9298077857433082495048) (lf 16443580645) (lf 16443580645)) (node (lf 14093884496544902529118) (lf 458772) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14094319763) (lf 117660831187030) (lf 14094319763) (lf 14094319763)) (node (lf 565315) (lf 9150666019036560490540) (lf 565315) (lf 565315)) (node (lf 7315742763) (lf 1144030862041153620) (lf 7315742763) (lf 7315742763)) (node (lf 3375401) (lf 114362497499206) (lf 3375401) (lf 3375401))) (node (node (lf 127005875364007) (lf 918834384642424848) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912724082885) (lf 7527091336166825705524) (lf 114912724082885) (lf 114912724082885)) (node (lf 1657386792662138960) (lf 1130534359494672422) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 3244397)) (node (node (lf 11142328842320922066958) (lf 95668786282536) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1761481) (lf 9371864823832450269238) (lf 1761481) (lf 1761481)) (node (lf 69826975031351) (lf 90163711868936) (lf 69826975031351) (lf 69826975031351)) (lf 819749701120606252))) (node (node (node (lf 13355835527) (lf 963880284506996808) (lf 13355835527) (lf 13355835527)) (node (lf 1007679) (lf 8855247897879028072492) (lf 1007679) (lf 1007679)) (node (lf 7986798663) (lf 9298276015816687157320) (lf 7986798663) (lf 7986798663)) (node (lf 1157564759124410608) (lf 13288128534) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 14899724430) (lf 1144052856904466556) (lf 14899724430) (lf 14899724430)) (node (lf 125908377247941) (lf 7822239238048180518958) (lf 125908377247941) (lf 125908377247941)) (node (lf 110016824881924623630434348) (lf 9372081032898448162936) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3309881) (lf 891820483057057848) (lf 3309881) (lf 3309881))) (node (node (lf 57728185999369) (lf 139646432968720) (lf 57728185999369) (lf 57728185999369)) (node (lf 8707854109071898132620) (lf 8855337974269622157364) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1153054011731804368) (lf 138001863180344) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3539321)) (node (node (lf 12282405043) (lf 7527091329569755938856) (lf 12282405043) (lf 12282405043)) (node (lf 2056415) (lf 1116992771199860790) (lf 2056415) (lf 2056415)) (node (lf 140204310192311) (lf 108856349229064) (lf 140204310192311) (lf 140204310192311)) (lf 1116999921515298860))) (node (node (node (lf 909820592747806859) (lf 1135019269370642508) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 4362575917) (lf 94564442964012) (lf 4362575917) (lf 4362575917)) (node (lf 62129454243881) (lf 1117004865827766348) (lf 62129454243881) (lf 62129454243881)) (node (lf 3449251) (lf 17181212708) (lf 3449251) (lf 3449251))) (node (node (lf 88255274414891845003001860) (lf 900814488306286608) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8486466154191170060422) (lf 9150485876150976970798) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 130307497500845) (lf 1130531059214909452) (lf 130307497500845) (lf 130307497500845)) (node (lf 3293509) (lf 8560226106682844512324) (lf 3293509) (lf 3293509))) (node (node (lf 11611234443) (lf 14227767312) (lf 11611234443) (lf 11611234443)) (node (lf 131955422757064) (lf 9150539922645040398388) (lf 131955422757064) (lf 131955422757064)) (node (lf 66528306044981) (lf 140754334285892) (lf 66528306044981) (lf 66528306044981)) (lf 94568939282476)) (node (node (lf 93089501971846011145191444) (lf 7822320299542938452008) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 193520556818512) (lf 954875276826345536) (lf 193520556818512) (lf 193520556818512)) (node (lf 1693419988264484920) (lf 140753863868424) (lf 1693419988264484920) (lf 1693419988264484920)) (lf 13087703092)))) (node (node (node (node (lf 1335431) (lf 963870381587324982) (lf 1335431) (lf 1335431)) (node (lf 65424633159703) (lf 954855486422417448) (lf 65424633159703) (lf 65424633159703)) (node (lf 1990851) (lf 131948912312384) (lf 1990851) (lf 1990851)) (node (lf 1711436586065756268) (lf 17181016076) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 95667109314694) (lf 17046986878) (lf 95667109314694) (lf 95667109314694)) (node (lf 12819292335) (lf 139649520484396) (lf 12819292335) (lf 12819292335)) (node (lf 136904835899561) (lf 17046683744) (lf 136904835899561) (lf 136904835899561)) (node (lf 3391773) (lf 13288128568) (lf 3391773) (lf 3391773))) (node (node (lf 30239724199943) (lf 98960341893136) (lf 30239724199943) (lf 30239724199943)) (node (lf 1044949476249747652) (lf 8855401021365870575662) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 140203773452463) (lf 138005219033110) (lf 140203773452463) (lf 140203773452463)) (lf 3162467)) (node (node (lf 846771849111306380) (lf 6715389554328785485864) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1761367) (lf 1080963973643763766) (lf 1761367) (lf 1761367)) (node (lf 9298276040563618513076) (lf 140754334679156) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 810740302842593320))) (node (node (node (lf 11074117765) (lf 116561319460928) (lf 11074117765) (lf 11074117765)) (node (lf 66524816023607) (lf 8855220876281263800364) (lf 66524816023607) (lf 66524816023607)) (node (lf 15906676933) (lf 131954818023496) (lf 15906676933) (lf 15906676933)) (node (lf 141304358953199) (lf 114354578456596) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10182981059645083369476) (lf 1135024762163740739) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1614019) (lf 6715425586424339398702) (lf 1614019) (lf 1614019)) (node (lf 16040943819) (lf 9372081013107238862932) (lf 16040943819) (lf 16040943819)) (node (lf 3309867) (lf 129756331606096) (lf 3309867) (lf 3309867))) (node (node (lf 8486322021408760414342) (lf 1080963973643681808) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 112713566560397) (lf 819754094670823476) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192107217) (lf 1007672) (lf 132507192107217) (lf 132507192107217)) (lf 3375473)) (node (node (lf 131403384971407) (lf 6715425583125804515368) (lf 131403384971407) (lf 131403384971407)) (node (lf 2040021) (lf 136351656640566) (lf 2040021) (lf 2040021)) (node (lf 140204444672243) (lf 891803990382395400) (lf 140204444672243) (lf 140204444672243)) (lf 900827139401121836))) (node (node (node (lf 40133315338247) (lf 1144024269602144328) (lf 40133315338247) (lf 40133315338247)) (node (lf 1548467) (lf 819749694476828716) (lf 1548467) (lf 1548467)) (node (lf 16577798375) (lf 13690994764) (lf 16577798375) (lf 16577798375)) (node (lf 141304157634800) (lf 2097174) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 352291) (lf 92363272028176) (lf 352291) (lf 352291)) (node (lf 8412634141899923931268) (lf 9150404811357684154414) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132507057873069) (lf 2056200) (lf 132507057873069) (lf 132507057873069)) (node (lf 3506491) (lf 936857579513495608) (lf 3506491) (lf 3506491))) (node (node (lf 128104447402149) (lf 109957605818384) (lf 128104447402149) (lf 128104447402149)) (node (lf 53331750395977) (lf 918833286473154612) (lf 53331750395977) (lf 53331750395977)) (node (lf 16443662547) (lf 138005084799032) (lf 16443662547) (lf 16443662547)) (lf 3391869)) (node (node (lf 16308953267) (lf 9150404808059149271080) (lf 16308953267) (lf 16308953267)) (node (lf 1126021967398977738) (lf 9372026953419035902006) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 9372063017957968232630) (lf 134148203675656) (lf 9372063017957968232630) (lf 9372063017957968232630)) (lf 819750794189783086))) (node (node (node (lf 1140957189) (lf 14228414548) (lf 1140957189) (lf 1140957189)) (node (lf 499765) (lf 109962706092076) (lf 499765) (lf 499765)) (node (lf 66527500509225) (lf 9372062994310682837068) (lf 66527500509225) (lf 66527500509225)) (node (lf 3178761) (lf 140748494667812) (lf 3178761) (lf 3178761))) (node (node (lf 125905692598437) (lf 94564442800144) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729259987013) (lf 9150503890549486485550) (lf 57729259987013) (lf 57729259987013)) (node (lf 8855504637150434525356) (lf 1007636) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3293511) (lf 8560226107782356140102) (lf 3293511) (lf 3293511))) (node (node (lf 8633859947400709554314) (lf 16643981328) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16309199059) (lf 9150548929844295155764) (lf 16309199059) (lf 16309199059)) (node (lf 112434528969722038816768052) (lf 1130538759688732742) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 10939269136)) (node (node (lf 134702322573477) (lf 9150485872852442087464) (lf 134702322573477) (lf 134702322573477)) (node (lf 23623114832) (lf 1144026463994478656) (lf 23623114832) (lf 23623114832)) (node (lf 16712130805) (lf 9395404812) (lf 16712130805) (lf 16712130805)) (lf 963869282075697204)))) (node (node (node (node (lf 1597579) (lf 1080963977066709046) (lf 1597579) (lf 1597579)) (node (lf 135801968418983) (lf 9371900844932887904296) (lf 135801968418983) (lf 135801968418983)) (node (lf 7315726437) (lf 1117024657037197376) (lf 7315726437) (lf 7315726437)) (node (lf 141304224719085) (lf 7674728317161321299980) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 44531361882121) (lf 963886874261880899) (lf 44531361882121) (lf 44531361882121)) (node (lf 17114325167) (lf 9298113870836938735660) (lf 17114325167) (lf 17114325167)) (node (lf 136904835670185) (lf 138555109113976) (lf 136904835670185) (lf 136904835670185)) (node (lf 3522845) (lf 15972810808) (lf 3522845) (lf 3522845))) (node (node (lf 88859811120682653817520134) (lf 954862082686615568) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1053954476615417994) (lf 1116988373153349678) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1144046262788341934) (lf 1130537657895387172) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3342691)) (node (node (lf 8707709974640019669132) (lf 7895981175048344272936) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16577650899) (lf 900819987475267638) (lf 16577650899) (lf 16577650899)) (node (lf 9298276040562678857908) (lf 1044912086343319560) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 918841537642201128))) (node (node (node (lf 1105927) (lf 131952334995520) (lf 1105927) (lf 1105927)) (node (lf 66524279119913) (lf 6715425585324827770924) (lf 66524279119913) (lf 66524279119913)) (node (lf 15369543845) (lf 954873078608461896) (lf 15369543845) (lf 15369543845)) (node (lf 9445881521099734106302) (lf 936857579513495572) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1252047979033059346) (lf 136352529055840) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 1613893) (lf 810743596881182766) (lf 1613893) (lf 1613893)) (node (lf 1941613) (lf 9372026971011221946454) (lf 1941613) (lf 1941613)) (node (lf 3359023) (lf 17181573200) (lf 3359023) (lf 3359023))) (node (node (lf 22542605918217) (lf 109955995140112) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912724033677) (lf 12080119860) (lf 114912724033677) (lf 114912724033677)) (node (lf 141303419347177) (lf 16846028880) (lf 141303419347177) (lf 141303419347177)) (lf 3178869)) (node (node (lf 1071952929991475342) (lf 7822230227550390878248) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1007711) (lf 8855392018564662329398) (lf 1007711) (lf 1007711)) (node (lf 140204444672183) (lf 13153894408) (lf 140204444672183) (lf 140204444672183)) (lf 11543273516))) (node (node (node (lf 9740205152082650513412) (lf 963882476215304259) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1564843) (lf 7822239236948668891180) (lf 1564843) (lf 1564843)) (node (lf 16040911047) (lf 139651667968076) (lf 16040911047) (lf 16040911047)) (node (lf 3219847) (lf 140751447654422) (lf 3219847) (lf 3219847))) (node (node (lf 1400995) (lf 1080956277062172688) (lf 1400995) (lf 1400995)) (node (lf 12027664485213765386246) (lf 11677466670) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 139104396091621) (lf 138002668584968) (lf 139104396091621) (lf 139104396091621)) (node (lf 3440961) (lf 1098992666072973368) (lf 3440961) (lf 3440961))) (node (node (lf 127554691580068) (lf 1144024264971190288) (lf 127554691580068) (lf 127554691580068)) (node (lf 62128917192777) (lf 116560312827956) (lf 62128917192777) (lf 62128917192777)) (node (lf 16309182643) (lf 17181925432) (lf 16309182643) (lf 16309182643)) (lf 3506557)) (node (node (lf 31339638579237) (lf 11274813480) (lf 31339638579237) (lf 31339638579237)) (node (lf 138553297895628) (lf 918844280247222336) (lf 138553297895628) (lf 138553297895628)) (node (lf 2039929) (lf 140750642249736) (lf 2039929) (lf 2039929)) (lf 11677491246))) (node (node (node (lf 3020005381) (lf 14362894422) (lf 3020005381) (lf 3020005381)) (node (lf 1024061) (lf 9371846803936382615596) (lf 1024061) (lf 1024061)) (node (lf 108807751456828358694338600) (lf 131955623329876) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3326217) (lf 127554489745446) (lf 3326217) (lf 3326217))) (node (node (lf 99517413499013) (lf 1144008871808172048) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259986953) (lf 11677728814) (lf 57729259986953) (lf 57729259986953)) (node (lf 1957999) (lf 138004279394324) (lf 1957999) (lf 1957999)) (node (lf 3539285) (lf 1153049061915164752) (lf 3539285) (lf 3539285))) (node (node (lf 59926403915789) (lf 1080980466318344208) (lf 59926403915789) (lf 59926403915789)) (node (lf 16309182611) (lf 1135006070466150452) (lf 16309182611) (lf 16309182611)) (node (lf 139104664576181) (lf 1130537660848177232) (lf 139104664576181) (lf 139104664576181)) (lf 548880)) (node (node (lf 134153036538034) (lf 918826689403387944) (lf 134153036538034) (lf 134153036538034)) (node (lf 1892581) (lf 16107044928) (lf 1892581) (lf 1892581)) (node (lf 141303956283625) (lf 1044912086343385100) (lf 141303956283625) (lf 141303956283625)) (lf 107214464090164))))) (node (node (node (node (node (lf 1106053) (lf 1144013272338382900) (lf 1106053) (lf 1106053)) (node (lf 31339772796967) (lf 116559507521576) (lf 31339772796967) (lf 31339772796967)) (node (lf 1925351) (lf 1080980466318344256) (lf 1925351) (lf 1925351)) (node (lf 1024123) (lf 107761535320076) (lf 1024123) (lf 1024123))) (node (node (lf 112159649513604) (lf 16107462768) (lf 112159649513604) (lf 112159649513604)) (node (lf 1564735) (lf 9298077842039919706156) (lf 1564735) (lf 1564735)) (node (lf 132506789404841) (lf 131955757547606) (lf 132506789404841) (lf 132506789404841)) (node (lf 3277077) (lf 1107976775717552166) (lf 3277077) (lf 3277077))) (node (node (lf 8412490009117514285188) (lf 11677319184) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 114912455614661) (lf 7896161322331974303790) (lf 114912455614661) (lf 114912455614661)) (node (lf 13503584176538450182190) (lf 2056214) (lf 13503584176538450182190) (lf 13503584176538450182190)) (node (lf 3375457) (lf 1153055660595642472) (lf 3375457) (lf 3375457))) (node (node (lf 11068532865973856010252) (lf 138546787385360) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1531287650685304852) (lf 9372062981116543303732) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 136905641205941) (lf 1130538761970434152) (lf 136905641205941) (lf 136905641205941)) (lf 10939531280))) (node (node (node (lf 4630585349) (lf 1144021519950659638) (lf 4630585349) (lf 4630585349)) (node (lf 135252212596902) (lf 1144006672785342504) (lf 135252212596902) (lf 135252212596902)) (node (lf 7852564549) (lf 112163608428616) (lf 7852564549) (lf 7852564549)) (node (lf 9445872513899808129212) (lf 17181032462) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1543675923) (lf 1135023665269669972) (lf 1543675923) (lf 1543675923)) (node (lf 175926223028284) (lf 1116987273641721900) (lf 175926223028284) (lf 175926223028284)) (node (lf 9150666052579047833768) (lf 1080980466318442580) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3260711) (lf 114362363281476) (lf 3260711) (lf 3260711))) (node (node (lf 100616656707719) (lf 1144013269854748688) (lf 100616656707719) (lf 100616656707719)) (node (lf 59928551661581) (lf 9372062977818008420398) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129856913489) (lf 1130517866820010022) (lf 62129856913489) (lf 62129856913489)) (lf 3342697)) (node (node (lf 61026049810447) (lf 9371720700947792756776) (lf 61026049810447) (lf 61026049810447)) (node (lf 16711868629) (lf 918834385984782390) (lf 16711868629) (lf 16711868629)) (node (lf 69827109511223) (lf 91262015422472) (lf 69827109511223) (lf 69827109511223)) (lf 1144006675268616232))) (node (node (node (lf 4764917767) (lf 918844288233209928) (lf 4764917767) (lf 4764917767)) (node (lf 499755) (lf 7822230229749414133804) (lf 499755) (lf 499755)) (node (lf 7047274535) (lf 1117002666804510792) (lf 7047274535) (lf 7047274535)) (node (lf 141304359002353) (lf 91263223513110) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 19059408908) (lf 1135043456478969976) (lf 19059408908) (lf 19059408908)) (node (lf 117111747322053) (lf 7379517380278345973806) (lf 117111747322053) (lf 117111747322053)) (node (lf 62129722466349) (lf 1144050653250650208) (lf 62129722466349) (lf 62129722466349)) (node (lf 3359031) (lf 17181818990) (lf 3359031) (lf 3359031))) (node (node (lf 31338833158153) (lf 131948912050192) (lf 31338833158153) (lf 31338833158153)) (node (lf 8707854109071898132676) (lf 1144013269854847028) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1153054011731837160) (lf 16846340214) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3408249)) (node (node (lf 3691421747) (lf 9371756729744811786280) (lf 3691421747) (lf 3691421747)) (node (lf 2056413) (lf 9150548930943806783542) (lf 2056413) (lf 2056413)) (node (lf 135805995245751) (lf 16375513096) (lf 135805995245751) (lf 135805995245751)) (lf 94568939520044))) (node (node (node (lf 13624254603) (lf 112163273048140) (lf 13624254603) (lf 13624254603)) (node (lf 1126004373065187498) (lf 9371765739143089799212) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 9076870068535266164902) (lf 9150548943038434689100) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326211) (lf 11006312484) (lf 3326211) (lf 3326211))) (node (node (lf 55528894341157) (lf 810742494416699408) (lf 55528894341157) (lf 55528894341157)) (node (lf 1035945575462789314) (lf 7527172397661583638574) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 132507057627309) (lf 17181925384) (lf 132507057627309) (lf 132507057627309)) (node (lf 3178821) (lf 140753998102584) (lf 3178821) (lf 3178821))) (node (node (lf 7181033515) (lf 1117004865827602448) (lf 7181033515) (lf 7181033515)) (node (lf 14027423944) (lf 138550545711156) (lf 14027423944) (lf 14027423944)) (node (lf 68727597867109) (lf 1130534361507938372) (lf 68727597867109) (lf 68727597867109)) (lf 3441023)) (node (node (lf 64325255864357) (lf 1144006672785080360) (lf 64325255864357) (lf 64325255864357)) (node (lf 17114587351) (lf 1135017065582231616) (lf 17114587351) (lf 17114587351)) (node (lf 1693419988264583272) (lf 140751447654408) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 98966985769012)))) (node (node (node (node (lf 1597573) (lf 12215148598) (lf 1597573) (lf 1597573)) (node (lf 30239992635415) (lf 136350717116456) (lf 30239992635415) (lf 30239992635415)) (node (lf 1990891) (lf 117654187327552) (lf 1990891) (lf 1990891)) (node (lf 2056435) (lf 129751768203276) (lf 2056435) (lf 2056435))) (node (node (lf 25839664226311) (lf 16644595832) (lf 25839664226311) (lf 25839664226311)) (node (lf 4228309039) (lf 131952938975276) (lf 4228309039) (lf 4228309039)) (node (lf 136905372803301) (lf 16107044960) (lf 136905372803301) (lf 136905372803301)) (node (lf 3293463) (lf 1153049059096592422) (lf 3293463) (lf 3293463))) (node (node (lf 30239724216359) (lf 1135002771930857488) (lf 30239724216359) (lf 30239724216359)) (node (lf 15638012103) (lf 9298113871936450363438) (lf 15638012103) (lf 15638012103)) (node (lf 132507192058031) (lf 138004547862550) (lf 132507192058031) (lf 132507192058031)) (lf 3490145)) (node (node (lf 130304812884133) (lf 1144050653250650128) (lf 130304812884133) (lf 130304812884133)) (node (lf 16443482325) (lf 12214337590) (lf 16443482325) (lf 16443482325)) (node (lf 139104664330421) (lf 1130537662861443182) (lf 139104664330421) (lf 139104664330421)) (lf 139651063988240))) (node (node (node (lf 2483200005) (lf 1335360) (lf 2483200005) (lf 2483200005)) (node (lf 31339772813353) (lf 6715398563727063498796) (lf 31339772813353) (lf 31339772813353)) (node (lf 15638241477) (lf 116561655005256) (lf 15638241477) (lf 15638241477)) (node (lf 14093884496544902529086) (lf 13959299092) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 3556941843) (lf 1080981565829988419) (lf 3556941843) (lf 3556941843)) (node (lf 581699) (lf 9372026947921477763116) (lf 581699) (lf 581699)) (node (lf 16040960235) (lf 9150666041026793046100) (lf 16040960235) (lf 16040960235)) (node (lf 3457321) (lf 127556637229126) (lf 3457321) (lf 3457321))) (node (node (lf 6715398561535624495238) (lf 12214255632) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 130306155323595) (lf 100067638165556) (lf 130306155323595) (lf 130306155323595)) (node (lf 1657386792527921232) (lf 1130537658029604902) (lf 1657386792527921232) (lf 1657386792527921232)) (lf 3342701)) (node (node (lf 11142328850567594852366) (lf 783718700582027304) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 2040023) (lf 116560447045686) (lf 2040023) (lf 2040023)) (node (lf 65427854778423) (lf 1062939679260966920) (lf 65427854778423) (lf 65427854778423)) (lf 94568939257900))) (node (node (node (lf 13356032135) (lf 1080973869248479267) (lf 13356032135) (lf 13356032135)) (node (lf 417835) (lf 9150395803058917769260) (lf 417835) (lf 417835)) (node (lf 7986798631) (lf 9372081006510169096264) (lf 7986798631) (lf 7986798631)) (node (lf 141304291885304) (lf 13959299094) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 1335331) (lf 774711497837576208) (lf 1335331) (lf 1335331)) (node (lf 117111747289221) (lf 7896026214343152943150) (lf 117111747289221) (lf 117111747289221)) (node (lf 110016824881924623227781164) (lf 16844488712) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3359035) (lf 936856480001851448) (lf 3359035) (lf 3359035))) (node (node (lf 10920724715757726105608) (lf 918844280247222288) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 8707854107422429315212) (lf 9150485879449511854132) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1153054011597586640) (lf 138001997414456) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 3187075)) (node (node (lf 12148170899) (lf 7822239234749645635624) (lf 12148170899) (lf 12148170899)) (node (lf 1728715) (lf 1135007169977778230) (lf 1728715) (lf 1728715)) (node (lf 135805189939383) (lf 114354578456584) (lf 135805189939383) (lf 135805189939383)) (lf 1135014320024813612))) (node (node (node (lf 1155085) (lf 1144026466477916236) (lf 1155085) (lf 1155085)) (node (lf 532541) (lf 1116987273641459756) (lf 532541) (lf 532541)) (node (lf 66528037642313) (lf 1135019264605683788) (lf 66528037642313) (lf 66528037642313)) (node (lf 3482023) (lf 1062939679261130788) (lf 3482023) (lf 3482023))) (node (node (lf 88255274414894044026257412) (lf 918828887084204048) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1035945575395639430) (lf 112161863598126) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 139104127393965) (lf 1130537656284774412) (lf 139104127393965) (lf 139104127393965)) (node (lf 3342661) (lf 9002947964452679057476) (lf 3342661) (lf 3342661))) (node (node (lf 15772000427) (lf 14362001424) (lf 15772000427) (lf 15772000427)) (node (lf 1728595) (lf 9298113875234985246772) (lf 1728595) (lf 1728595)) (node (lf 66528305913909) (lf 1130517868967493702) (lf 66528305913909) (lf 66528305913909)) (lf 107213926793232)) (node (node (lf 93091568025198314593337380) (lf 7896107275837910876200) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 193520556818512) (lf 112156629106752) (lf 193520556818512) (lf 193520556818512)) (node (lf 1693419988130267192) (lf 140753998102536) (lf 1693419988130267192) (lf 1693419988130267192)) (lf 954862087988478004)))) (node (node (node (node (lf 1597575) (lf 963877534855512118) (lf 1597575) (lf 1597575)) (node (lf 93694038668630720082395158) (lf 8855392010868080934952) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1990819) (lf 136347495694400) (lf 1990819) (lf 1990819)) (node (lf 14020088513050675347516) (lf 936825693676175372) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 9346855575561) (lf 17046683715) (lf 9346855575561) (lf 9346855575561)) (node (lf 1564855) (lf 954857685445673004) (lf 1564855) (lf 1564855)) (node (lf 136905372803273) (lf 136355548954736) (lf 136905372803273) (lf 136905372803273)) (node (lf 3440925) (lf 13959299128) (lf 3440925) (lf 3440925))) (node (node (lf 56628540203047) (lf 900818886352863248) (lf 56628540203047) (lf 56628540203047)) (node (lf 1663051) (lf 9150548926545760272430) (lf 1663051) (lf 1663051)) (node (lf 1144046262788374758) (lf 17181925398) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3195235)) (node (node (lf 1062952877763674276) (lf 774711499179786280) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 65426780905495) (lf 1116992771199598646) (lf 65426780905495) (lf 65426780905495)) (node (lf 9298276040563618382004) (lf 140754334695542) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 92369916002344))) (node (node (node (lf 13221601413) (lf 117653516083264) (lf 13221601413) (lf 13221601413)) (node (lf 66524279136297) (lf 9150368781461153497132) (lf 66524279136297) (lf 66524279136297)) (node (lf 15906676901) (lf 136352864600136) (lf 15906676901) (lf 15906676901)) (node (lf 141304358887647) (lf 134148203675668) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 47832446984199) (lf 1144031961552699459) (lf 47832446984199) (lf 47832446984199)) (node (lf 1630403) (lf 7527082325669036064814) (lf 1630403) (lf 1630403)) (node (lf 16040943787) (lf 1117010363385905238) (lf 16040943787) (lf 16040943787)) (node (lf 3326251) (lf 130855843250256) (lf 3326251) (lf 3326251))) (node (node (lf 8486322024707295297670) (lf 1116992771199516688) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130305886871693) (lf 8855256909476329340980) (lf 130305886871693) (lf 130305886871693)) (node (lf 141303419363561) (lf 2056248) (lf 141303419363561) (lf 141303419363561)) (lf 3408241)) (node (node (lf 131403384938639) (lf 810740296198815784) (lf 131403384938639) (lf 131403384938639)) (node (lf 2040009) (lf 138550679928886) (lf 2040009) (lf 2040009)) (node (lf 136905775538359) (lf 1062940778772611080) (lf 136905775538359) (lf 136905775538359)) (lf 918828892922937388))) (node (node (node (lf 40133315338245) (lf 13690830915) (lf 40133315338245) (lf 40133315338245)) (node (lf 1548459) (lf 7379517379178834346028) (lf 1548459) (lf 1548459)) (node (lf 15638257863) (lf 131955086458956) (lf 15638257863) (lf 15638257863)) (node (lf 3162371) (lf 114354578456598) (lf 3162371) (lf 3162371))) (node (node (lf 417827) (lf 900812289282998288) (lf 417827) (lf 417827)) (node (lf 8412670170696942895236) (lf 9297978763947629002798) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 139104127639757) (lf 16844783624) (lf 139104127639757) (lf 139104127639757)) (node (lf 3350935) (lf 1044943972181000248) (lf 3350935) (lf 3350935))) (node (node (lf 11342758052) (lf 1080973869248479248) (lf 11342758052) (lf 11342758052)) (node (lf 62128917192781) (lf 8855355988668131672116) (lf 62128917192781) (lf 62128917192781)) (node (lf 16443662515) (lf 135248185573432) (lf 16443662515) (lf 16443662515)) (lf 3416479)) (node (node (lf 16308920467) (lf 9297978760649094119464) (lf 16308920467) (lf 16308920467)) (node (lf 14832804045) (lf 9298276005921082507318) (lf 14832804045) (lf 14832804045)) (node (lf 9150697582724241866934) (lf 135247849521160) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 95668450885678))) (node (node (node (lf 3020038157) (lf 14227767363) (lf 3020038157) (lf 3020038157)) (node (lf 8389107765) (lf 8855337969871575646252) (lf 8389107765) (lf 8389107765)) (node (lf 108807751488355205487820872) (lf 9372081008709192351820) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3211529) (lf 8707908128071660404772) (lf 3211529) (lf 3211529))) (node (node (lf 99517145063557) (lf 1080958476085461008) (lf 99517145063557) (lf 99517145063557)) (node (lf 40136939708425) (lf 9371864819434403758126) (lf 40136939708425) (lf 40136939708425)) (node (lf 9298240007368015970476) (lf 2056212) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3457357) (lf 9002947965552190685254) (lf 3457357) (lf 3457357))) (node (node (lf 1417261) (lf 16912449552) (lf 1417261) (lf 1417261)) (node (lf 14295916691) (lf 9371909858729212428340) (lf 14295916691) (lf 14295916691)) (node (lf 139104933028083) (lf 140754334302278) (lf 139104933028083) (lf 139104933028083)) (lf 13086752784)) (node (node (lf 134702859460773) (lf 9298059825442386935848) (lf 134702859460773) (lf 134702859460773)) (node (lf 843877) (lf 14227767360) (lf 843877) (lf 843877)) (node (lf 141303956300009) (lf 76969572204556) (lf 141303956300009) (lf 141303956300009)) (lf 98962489376803)))) (node (node (node (node (lf 1597587) (lf 1116992774085738550) (lf 1597587) (lf 1597587)) (node (lf 135802505322663) (lf 963862685677174824) (lf 135802505322663) (lf 135802505322663)) (node (lf 7852597349) (lf 1144046255204073536) (lf 7852597349) (lf 7852597349)) (node (lf 141304224653533) (lf 9002947933666353479692) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1225023080250851340) (lf 116559172075604) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 2089151) (lf 963864884700430380) (lf 2089151) (lf 2089151)) (node (lf 9150666052579048063176) (lf 139654620758136) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3178789) (lf 16375513144) (lf 3178789) (lf 3178789))) (node (node (lf 88859811120685952352403462) (lf 98962489376784) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1679437) (lf 1135002771931267118) (lf 1679437) (lf 1679437)) (node (lf 1144045712696983726) (lf 16845684774) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3178857)) (node (node (lf 1062952877763625100) (lf 774711501327269928) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14967038151) (lf 9150485880549023481910) (lf 14967038151) (lf 14967038151)) (node (lf 2023543) (lf 9529573384) (lf 2023543) (lf 2023543)) (lf 11275624488))) (node (node (node (lf 1543577607) (lf 136350381572160) (lf 1543577607) (lf 1543577607)) (node (lf 66524816023593) (lf 810742495222071340) (lf 66524816023593) (lf 66524816023593)) (node (lf 1892455) (lf 8855392028460266979400) (lf 1892455) (lf 1892455)) (node (lf 9445881521099733975230) (lf 1098992666072973332) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10256777044238822162438) (lf 138549404860512) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 97926090784102505085681668) (lf 8855247898978539700270) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 68727060930667) (lf 1117024657037197408) (lf 68727060930667) (lf 68727060930667)) (node (lf 3408175) (lf 130857453863016) (lf 3408175) (lf 3408175))) (node (node (lf 57727112241189) (lf 112155286831120) (lf 57727112241189) (lf 57727112241189)) (node (lf 130306960662733) (lf 954862082686713908) (lf 130306960662733) (lf 130306960662733)) (node (lf 132507057856721) (lf 16846225512) (lf 132507057856721) (lf 132507057856721)) (lf 3309941)) (node (node (lf 1071961176664260750) (lf 7896017203845363302440) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1558312547588390986) (lf 9150539923744552026166) (lf 1558312547588390986) (lf 1558312547588390986)) (node (lf 136905775440055) (lf 13288128520) (lf 136905775440055) (lf 136905775440055)) (lf 13087637548))) (node (node (node (lf 1006739467) (lf 963882483530252364) (lf 1006739467) (lf 1006739467)) (node (lf 2056383) (lf 7896026213243641315372) (lf 2056383) (lf 2056383)) (node (lf 16040911015) (lf 954875277631717452) (lf 16040911015) (lf 16040911015)) (node (lf 3227907) (lf 140753058463766) (lf 3227907) (lf 3227907))) (node (node (lf 1466531) (lf 1116985074618007568) (lf 1466531) (lf 1466531)) (node (lf 12027736542807803314182) (lf 954858784151830574) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 132507057823949) (lf 138004279394312) (lf 132507057823949) (lf 132507057823949)) (node (lf 3473729) (lf 140751447654456) (lf 3473729) (lf 3473729))) (node (node (lf 15570641062) (lf 13690830864) (lf 15570641062) (lf 15570641062)) (node (lf 53331750363153) (lf 117659824472116) (lf 53331750363153) (lf 53331750363153)) (node (lf 9224480056519836713138) (lf 1130512371275055172) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3539325)) (node (node (lf 31339638579221) (lf 92365419708456) (lf 31339638579221) (lf 31339638579221)) (node (lf 1826911) (lf 13422362688) (lf 1826911) (lf 1826911)) (node (lf 66528440393833) (lf 936857579513495560) (lf 66528440393833) (lf 66528440393833)) (lf 963865983540813870))) (node (node (node (lf 5167751181) (lf 786467) (lf 5167751181) (lf 5167751181)) (node (lf 12685058221) (lf 112161729380396) (lf 12685058221) (lf 12685058221)) (node (lf 108807751488355205487591464) (lf 136353669906516) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3408145) (lf 134151559610406) (lf 3408145) (lf 3408145))) (node (node (lf 125906229502117) (lf 810743593928343568) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874309) (lf 131953073193006) (lf 57729796874309) (lf 57729796874309)) (node (lf 69826572574767) (lf 138004547862548) (lf 69826572574767) (lf 69826572574767)) (node (lf 3359063) (lf 1153051260938453072) (lf 3359063) (lf 3359063))) (node (node (lf 11068316684945203691532) (lf 1117009263874179088) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8929188018558074372242) (lf 1144013269855109172) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 134706483601589) (lf 140754334384208) (lf 134706483601589) (lf 134706483601589)) (lf 1597456)) (node (node (lf 134152566751396) (lf 8855355982071061905448) (lf 134152566751396) (lf 134152566751396)) (node (lf 1925349) (lf 16643981376) (lf 1925349) (lf 1925349)) (node (lf 17249018101) (lf 90169349013516) (lf 17249018101) (lf 17249018101)) (lf 1116991671687872547))))) (node (node (node (node (node (lf 1138821) (lf 1144021519816441908) (lf 1138821) (lf 1138821)) (node (lf 31339772698647) (lf 117659019165736) (lf 31339772698647) (lf 31339772698647)) (node (lf 1990887) (lf 1117009263874179136) (lf 1990887) (lf 1990887)) (node (lf 1040507) (lf 108861046964236) (lf 1040507) (lf 1040507))) (node (node (lf 112161729912970) (lf 16107044931) (lf 112161729912970) (lf 112161729912970)) (node (lf 4362592311) (lf 116559775957036) (lf 4362592311) (lf 4362592311)) (node (lf 136904835915977) (lf 136353804124246) (lf 136904835915977) (lf 136904835915977)) (node (lf 3162391) (lf 140748628885542) (lf 3162391) (lf 3162391))) (node (node (lf 8412526037914533249156) (lf 954858784151683088) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13490512069) (lf 954858784957300782) (lf 13490512069) (lf 13490512069)) (node (lf 140203907735787) (lf 16844783638) (lf 140203907735787) (lf 140203907735787)) (node (lf 3408225) (lf 1153056760107286632) (lf 3408225) (lf 3408225))) (node (node (lf 130303739125925) (lf 1135039055815114768) (lf 130303739125925) (lf 130303739125925)) (node (lf 14295916741) (lf 9372080995515052818484) (lf 14295916741) (lf 14295916741)) (node (lf 136905641074869) (lf 140754334580840) (lf 136905641074869) (lf 136905641074869)) (lf 13087014928))) (node (node (node (lf 1409392645) (lf 109964249595968) (lf 1409392645) (lf 1409392645)) (node (lf 135252682399910) (lf 9150666016837537234984) (lf 135252682399910) (lf 135252682399910)) (node (lf 6778560549) (lf 8855355999663247949896) (lf 6778560549) (lf 6778560549)) (node (lf 9335178535360133824700) (lf 882783596854050830) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 3422724115) (lf 1144030864524427348) (lf 3422724115) (lf 3422724115)) (node (lf 175926223028280) (lf 1135001672419639340) (lf 175926223028280) (lf 175926223028280)) (node (lf 9150666052578913616040) (lf 1117009263874277460) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3309863) (lf 127556503011396) (lf 3309863) (lf 3309863))) (node (node (lf 127005875314855) (lf 100059853537296) (lf 127005875314855) (lf 127005875314855)) (node (lf 12249124497688531386436) (lf 9372080992216517935150) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 62129722695761) (lf 1130531060959739942) (lf 62129722695761) (lf 62129722695761)) (lf 3178861)) (node (node (lf 11142112669538808283150) (lf 6715398561528040243240) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1761493) (lf 8855355989767643299894) (lf 1761493) (lf 1761493)) (node (lf 66528440148023) (lf 108856348950536) (lf 66528440148023) (lf 66528440148023)) (lf 1144021519011135528))) (node (node (node (lf 4765048839) (lf 13423108168) (lf 4765048839) (lf 4765048839)) (node (lf 516147) (lf 7896017206044386557996) (lf 516147) (lf 516147)) (node (lf 7986864231) (lf 1144024264971386952) (lf 7986864231) (lf 7986864231)) (node (lf 141304358969585) (lf 891803990382395414) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 156134677839884) (lf 1144050657881211000) (lf 156134677839884) (lf 156134677839884)) (node (lf 125907840344261) (lf 7527091332868290822190) (lf 125907840344261) (lf 125907840344261)) (node (lf 68726792233005) (lf 1144052852273938528) (lf 68726792233005) (lf 68726792233005)) (node (lf 3424567) (lf 17181868148) (lf 3424567) (lf 3424567))) (node (node (lf 57728185999397) (lf 136347495432208) (lf 57728185999397) (lf 57728185999397)) (node (lf 8117504253868195217548) (lf 109963242962996) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1085498367919587536) (lf 2097275) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3424633)) (node (node (lf 3691405331) (lf 819747495453573160) (lf 3691405331) (lf 3691405331)) (node (lf 1827027) (lf 9371909859828724056118) (lf 1827027) (lf 1827027)) (node (lf 140204310323415) (lf 2097160) (lf 140204310323415) (lf 140204310323415)) (lf 107213927219244))) (node (node (node (lf 11476787339) (lf 1080976071694614604) (lf 11476787339) (lf 11476787339)) (node (lf 1548349) (lf 900814488306450476) (lf 1548349) (lf 1548349)) (node (lf 1908841) (lf 9371909871923351961676) (lf 1908841) (lf 1908841)) (node (lf 3350935) (lf 114360215797796) (lf 3350935) (lf 3350935))) (node (node (lf 88253503491431971867082756) (lf 819749693805658128) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 963880284776317062) (lf 109962840309806) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 139104127590605) (lf 9396248588) (lf 139104127590605) (lf 139104127590605)) (node (lf 3195205) (lf 7674737355146901635140) (lf 3195205) (lf 3195205))) (node (node (lf 90068884478223274941366282) (lf 1135019264605519888) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16107839692) (lf 139650057355316) (lf 16107839692) (lf 16107839692)) (node (lf 68727597867093) (lf 1130537660042870852) (lf 68727597867093) (lf 68727597867093)) (lf 3506559)) (node (node (lf 64325255864341) (lf 7527172394363048755240) (lf 64325255864341) (lf 64325255864341)) (node (lf 1827031) (lf 1144024264971190336) (lf 1827031) (lf 1827031)) (node (lf 13872496543863466164280) (lf 1062977062656868360) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 918841538447507508)))) (node (node (node (node (lf 1138823) (lf 12214362166) (lf 1138823) (lf 1138823)) (node (lf 65424633258023) (lf 138549740404776) (lf 65424633258023) (lf 65424633258023)) (node (lf 1925315) (lf 1080981565829988416) (lf 1925315) (lf 1925315)) (node (lf 2056427) (lf 130851279847436) (lf 2056427) (lf 2056427))) (node (node (lf 11745222795) (lf 16912449603) (lf 11745222795) (lf 11745222795)) (node (lf 8523341879) (lf 136350985551916) (lf 8523341879) (lf 8523341879)) (node (lf 132506789388489) (lf 16643981408) (lf 132506789388489) (lf 132506789388489)) (node (lf 3326231) (lf 1153056755678101542) (lf 3326231) (lf 3326231))) (node (node (lf 30239321546759) (lf 1144009971319816208) (lf 30239321546759) (lf 30239321546759)) (node (lf 14027399365) (lf 9371900848231422787630) (lf 14027399365) (lf 14027399365)) (node (lf 140203907735727) (lf 138004682096662) (lf 140203907735727) (lf 140203907735727)) (lf 3514795)) (node (node (lf 130303739076749) (lf 1144052852273938448) (lf 130303739076749) (lf 130303739076749)) (node (lf 16443416773) (lf 954863182198341686) (lf 16443416773) (lf 16443416773)) (node (lf 134705544077493) (lf 1130538762373087342) (lf 134705544077493) (lf 134705544077493)) (lf 774711505823563816))) (node (node (node (lf 4630683653) (lf 548928) (lf 4630683653) (lf 4630683653)) (node (lf 66524279136309) (lf 95669054717996) (lf 66524279136309) (lf 66524279136309)) (node (lf 15638241445) (lf 117661166649416) (lf 15638241445) (lf 15638241445)) (node (lf 14093884496544902398014) (lf 16375513108) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 3556941829) (lf 1117010363385823299) (lf 3556941829) (lf 3556941829)) (node (lf 614467) (lf 9372062976718496792620) (lf 614467) (lf 614467)) (node (lf 15906726091) (lf 9298276022413756923988) (lf 15906726091) (lf 15906726091)) (node (lf 3162411) (lf 17181491270) (lf 3162411) (lf 3162411))) (node (node (lf 8486322024707362447522) (lf 954863182198259728) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 114912724082829) (lf 7822239241346715402292) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507192107241) (lf 1130538757541249062) (lf 132507192107241) (lf 132507192107241)) (lf 3211631)) (node (node (lf 11142328850567594819598) (lf 9297942731852075089960) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16711852233) (lf 117659958689846) (lf 16711852233) (lf 16711852233)) (node (lf 113039213253971786519593014) (lf 140748494503944) (lf 113039213253971786519593014) (lf 113039213253971786519593014)) (lf 107213926957100))) (node (node (node (lf 108862792384647) (lf 1117002671837872200) (lf 108862792384647) (lf 108862792384647)) (node (lf 11585104751533025017898) (lf 9297969755648862617644) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 6912794663) (lf 116561923440716) (lf 6912794663) (lf 6912794663)) (node (lf 141304291885296) (lf 15838576662) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 303139) (lf 810740295393411088) (lf 303139) (lf 303139)) (node (lf 8412670172896167502018) (lf 819750796135940142) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 139104396091627) (lf 16844505096) (lf 139104396091627) (lf 139104396091627)) (node (lf 3391803) (lf 1044942872669356088) (lf 3391803) (lf 3391803))) (node (node (lf 10920940896786378440712) (lf 13422362640) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 8707854109071898083468) (lf 9371846808334429126708) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7986913395) (lf 138004279394360) (lf 7986913395) (lf 7986913395)) (lf 3219847)) (node (node (lf 16308936883) (lf 7896026211044618059816) (lf 16308936883) (lf 16308936883)) (node (lf 2056403) (lf 1144014369366736950) (lf 2056403) (lf 2056403)) (node (lf 9372063017957968363734) (lf 127550328602632) (lf 9372063017957968363734) (lf 9372063017957968363734)) (lf 1144021519279570988))) (node (node (node (lf 1140957195) (lf 1144026468625399884) (lf 1140957195) (lf 1140957195)) (node (lf 8389140541) (lf 1135001672419377196) (lf 8389140541) (lf 8389140541)) (node (lf 66528037642281) (lf 1144026463994642508) (lf 66528037642281) (lf 66528037642281)) (node (lf 3514795) (lf 1098968476816965668) (lf 3514795) (lf 3514795))) (node (node (lf 99517413531813) (lf 11543085072) (lf 99517413531813) (lf 99517413531813)) (node (lf 1646665) (lf 918829987938271278) (lf 1646665) (lf 1646665)) (node (lf 9298240007368016167116) (lf 140754333827084) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3162439) (lf 1153035866970128452) (lf 3162439) (lf 3162439))) (node (node (lf 11745452171) (lf 786448) (lf 11745452171) (lf 11745452171)) (node (lf 5839167571) (lf 9371900851529957670964) (lf 5839167571) (lf 5839167571)) (node (lf 68727329300533) (lf 1130531063107223622) (lf 68727329300533) (lf 68727329300533)) (lf 98960543219728)) (node (node (lf 93091568025198314593337364) (lf 900812290893873192) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 23623114846) (lf 1080976068271767616) (lf 23623114846) (lf 23623114846)) (node (lf 141303956300021) (lf 78074720927756) (lf 141303956300021) (lf 141303956300021)) (lf 954870335466537012)))) (node (node (node (node (lf 1204363) (lf 100066497658934) (lf 1204363) (lf 1204363)) (node (lf 93696104730989123407855654) (lf 9150539916047970631720) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8929278100447367282850) (lf 138546787385408) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1711436586065756220) (lf 1098955282677432332) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 44531361898509) (lf 17047249022) (lf 44531361898509) (lf 44531361898509)) (node (lf 17114325175) (lf 8855392013067104190508) (lf 17114325175) (lf 17114325175)) (node (lf 136905372803241) (lf 138554572243056) (lf 136905372803241) (lf 136905372803241)) (node (lf 3473693) (lf 15570108472) (lf 3473693) (lf 3473693))) (node (node (lf 88858040197222780681601030) (lf 918833285130780688) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15772262603) (lf 9371909855430677545006) (lf 15772262603) (lf 15772262603)) (node (lf 1080995317913796782) (lf 16845668388) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3228003)) (node (node (lf 1062944631225090188) (lf 7379472340983537303592) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12618104422856248672326) (lf 1135007169977516086) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 9150688575524852891828) (lf 76967156219912) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 918826688060915747))) (node (node (node (lf 13221798021) (lf 10939531328) (lf 13221798021) (lf 13221798021)) (node (lf 35737953542185) (lf 9297942734051098345516) (lf 35737953542185) (lf 35737953542185)) (node (lf 16443547845) (lf 138551887888456) (lf 16443547845) (lf 16443547845)) (node (lf 140204310388927) (lf 891820483057057812) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1252030384766599174) (lf 1144031966183538774) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 1663171) (lf 98967723868206) (lf 1663171) (lf 1663171)) (node (lf 15772246187) (lf 1135024762163822678) (lf 15772246187) (lf 15772246187)) (node (lf 3391789) (lf 134154378182736) (lf 3391789) (lf 3391789))) (node (node (lf 1384489) (lf 1135007169977434128) (lf 1384489) (lf 1384489)) (node (lf 121510062301381) (lf 9297978767246163886132) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507192074449) (lf 16845930564) (lf 132507192074449) (lf 132507192074449)) (lf 3457393)) (node (node (lf 855780147877691534) (lf 7379508369780556333096) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 136353804878024) (lf 139650191573046) (lf 136353804878024) (lf 136353804878024)) (node (lf 140204444672231) (lf 140748628738056) (lf 140204444672231) (lf 140204444672231)) (lf 918841537910636588))) (node (node (node (lf 40134926016521) (lf 13691805772) (lf 40134926016521) (lf 40134926016521)) (node (lf 2056381) (lf 7527091331768779194412) (lf 2056381) (lf 2056381)) (node (lf 15638257831) (lf 136353133035596) (lf 15638257831) (lf 15638257831)) (node (lf 3187075) (lf 17180327958) (lf 3187075) (lf 3187075))) (node (node (lf 1351843) (lf 918826688060915728) (lf 1351843) (lf 1351843)) (node (lf 8412670172895966150788) (lf 9371765740242601426990) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 139104127639725) (lf 138001863180296) (lf 139104127639725) (lf 139104127639725)) (node (lf 3375425) (lf 140750776483896) (lf 3375425) (lf 3375425))) (node (node (lf 127554691580068) (lf 1117002666804314128) (lf 127554691580068) (lf 127554691580068)) (node (lf 53331750395921) (lf 9150503893848021368884) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577880275) (lf 138005219033144) (lf 16577880275) (lf 16577880275)) (lf 3441021)) (node (node (lf 8929043885775664726162) (lf 9371765736944066543656) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16980353237) (lf 9372062982216054931510) (lf 16980353237) (lf 16980353237)) (node (lf 9372063017957162926262) (lf 17180327944) (lf 9372063017957162926262) (lf 9372063017957162926262)) (lf 900815587817930787))) (node (node (node (lf 5167521805) (lf 14228676692) (lf 5167521805) (lf 5167521805)) (node (lf 499757) (lf 9150485875051465343020) (lf 499757) (lf 499757)) (node (lf 108807751488355205487820840) (lf 117661971955796) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3260681) (lf 11140530214) (lf 3260681) (lf 3260681))) (node (node (lf 125906229469349) (lf 1116987273641295888) (lf 125906229469349) (lf 125906229469349)) (node (lf 57729796874311) (lf 116559910174766) (lf 57729796874311) (lf 57729796874311)) (node (lf 9298226494919463764140) (lf 16844783636) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3391829) (lf 1153035867104346182) (lf 3391829) (lf 3391829))) (node (node (lf 24741897609229) (lf 17046683664) (lf 24741897609229) (lf 24741897609229)) (node (lf 16309215443) (lf 1080962874132398132) (lf 16309215443) (lf 16309215443)) (node (lf 136905641320629) (lf 1130531063778312272) (lf 136905641320629) (lf 136905641320629)) (lf 109964249595920)) (node (node (lf 103366241173668) (lf 9371846801737359360040) (lf 103366241173668) (lf 103366241173668)) (node (lf 876645) (lf 14362001472) (lf 876645) (lf 876645)) (node (lf 17249018103) (lf 882782497342128140) (lf 17249018103) (lf 17249018103)) (lf 98966986031156)))) (node (node (node (node (lf 7158066364012550996100) (lf 1116999922186387510) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 104465887019174) (lf 9150548923247225389096) (lf 104465887019174) (lf 104465887019174)) (node (lf 7047258181) (lf 1135043453861691456) (lf 7047258181) (lf 7047258181)) (node (lf 9445872513900345131228) (lf 1153035863212032012) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1225023080250851336) (lf 116554675683395) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1441187619047702584) (lf 9150548925446248644652) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 9150666052579048063144) (lf 139654889193596) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3326245) (lf 16509747256) (lf 3326245) (lf 3326245))) (node (node (lf 100617059377319) (lf 1080962874132037648) (lf 100617059377319) (lf 100617059377319)) (node (lf 59928820162629) (lf 1144009971320225838) (lf 59928820162629) (lf 59928820162629)) (node (lf 1974385) (lf 137999849816102) (lf 1974385) (lf 1974385)) (lf 3211625)) (node (node (lf 1433647) (lf 8855211866882985787432) (lf 1433647) (lf 1433647)) (node (lf 16577650887) (lf 9298059833138968330294) (lf 16577650887) (lf 16577650887)) (node (lf 69827109511283) (lf 107756703088648) (lf 69827109511283) (lf 69827109511283)) (lf 954870334661230632))) (node (node (node (lf 2617319431) (lf 138549404860480) (lf 2617319431) (lf 2617319431)) (node (lf 11511056563710617616424) (lf 7379508371979579588652) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 7449944167) (lf 9371900862525073948744) (lf 7449944167) (lf 7449944167)) (node (lf 9445881521099197104318) (lf 140751447654420) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1252047979033059334) (lf 138551552344160) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 97926681079912863791333380) (lf 9150395804158429397038) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 68726792478765) (lf 1135039055815114848) (lf 68726792478765) (lf 68726792478765)) (node (lf 3391797) (lf 17181769832) (lf 3391797) (lf 3391797))) (node (node (lf 31338833174537) (lf 524304) (lf 31338833174537) (lf 31338833174537)) (node (lf 121510062301325) (lf 98962489475124) (lf 121510062301325) (lf 121510062301325)) (node (lf 141303419347153) (lf 16846258284) (lf 141303419347153) (lf 141303419347153)) (lf 3162487)) (node (node (lf 1071961176664227982) (lf 810740298346299432) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1827037) (lf 9298113876334496874550) (lf 1827037) (lf 1827037)) (node (lf 136905775308983) (lf 13959299080) (lf 136905775308983) (lf 136905775308983)) (lf 954857689941966892))) (node (node (node (lf 2885787659) (lf 112156629106723) (lf 2885787659) (lf 2885787659)) (node (lf 1466539) (lf 819749696624312364) (lf 1466539) (lf 1466539)) (node (lf 16577781959) (lf 9150539935839179931724) (lf 16577781959) (lf 16577781959)) (node (lf 3260675) (lf 140753863868438) (lf 3260675) (lf 3260675))) (node (node (lf 1351717) (lf 1134999473395925008) (lf 1351717) (lf 1351717)) (node (lf 98531217821732469624815622) (lf 95663954591790) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132507057823917) (lf 138004682096648) (lf 132507057823917) (lf 132507057823917)) (node (lf 3506497) (lf 1062977062656868408) (lf 3506497) (lf 3506497))) (node (node (lf 15570641060) (lf 954875276826345488) (lf 15570641060) (lf 15570641060)) (node (lf 62127843385361) (lf 12080382004) (lf 62127843385361) (lf 62127843385361)) (node (lf 2007157) (lf 1130517868833275972) (lf 2007157) (lf 2007157)) (lf 3359103)) (node (node (lf 29140480991253) (lf 1080956277062369320) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510338135) (lf 954873077803057216) (lf 6510338135) (lf 6510338135)) (node (lf 66528440393785) (lf 140750776483848) (lf 66528440393785) (lf 66528440393785)) (lf 95663954616366))) (node (node (node (lf 112711552835723) (lf 1335392) (lf 112711552835723) (lf 112711552835723)) (node (lf 16980091061) (lf 7896125292435443646508) (lf 16980091061) (lf 16980091061)) (node (lf 108807751488355205353373736) (lf 138552693194836) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3457297) (lf 135251071254566) (lf 3457297) (lf 3457297))) (node (node (lf 125906229436549) (lf 819750793317302288) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535120437257) (lf 136351119769646) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826438324271) (lf 138005084798996) (lf 69826438324271) (lf 69826438324271)) (node (lf 3359067) (lf 1153052360450097232) (lf 3359067) (lf 3359067))) (node (node (lf 11068532865973856059428) (lf 1135023662652096528) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1744981) (lf 9150666023434607001652) (lf 1744981) (lf 1744981)) (node (lf 139104933028069) (lf 1130533264412213352) (lf 139104933028069) (lf 139104933028069)) (lf 116553869975568)) (node (node (lf 1098981675319574692) (lf 9150503887250951602216) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1990885) (lf 16912449600) (lf 1990885) (lf 1990885)) (node (lf 16712114409) (lf 9002749775282748817420) (lf 16712114409) (lf 16712114409)) (lf 1116991674574110772))))))
set_option maxRecDepth 524288 in
private def p29901 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb0615582c0a077034408d503984fe099281bc459203540d631985cea03310c480c50338046016a15fc2ab083e0afa818c04b05d93dd60268f74a05f3d5c7fa47258e4a19ea398c0430e611aa609f803f089a177c3544fa787c23e9a3a7c1e70bbe0902394c74f0e5140b621283810ae5090609f820904823f72815c041014a02f61098395017a4052366c7610d9a093a814c5510b9d409e0f3838101653d8e06c8f628d533f742a785b10e2a1aa2812c5bf04490b5615982d48d0f1d343434743856600d43a14fdd81a23f72811c4a9099140461568213200e405480886f2a043010402d474386860b4a10ec5b3082d086e10d821d04c91c5636a87428dd71d3c38a83f88267036409946638cc61baa216c455061210b42514fdd889a3f7280fc4ad09e5407615580250581406e2568516a033154430d8590a02f05c4132501581a2113c08d5013800a005421b838f05a9404638186a6a01f0f241a242bf804a0afa806c41b08f5402e23d82dd0dde1c72804c5d10a22105a7c0c04d1f013ca61598f289ffb084c7fe500788960e5416f50059fea010433cc72300b6089e3818678844b089412c8226a00710ac2ff84a29ffb03447fe500181a208240a0811b1faa11f27ffc5170a3a191c31e4fd781a204fc08c8fd700b53ff6222804302350b9615a82e48e6303440528207023602f605e86a58d4a1a2e398868a85d3012c174420181ea07f6100825303f93d8e0268f629ff73fec5a1827914793fee137826904d6293a39fc3c5077e0a5c31e45af8b763e722cdc441083a153c23a871d0e9a1cfc2d7459581ae00cc08044f98b360ffc2ca44f589f20ff427a4ff98c0a01e47da84c703061d6435cc7390d713fde2b4856d18113fd6221847a9fe710ec0844ff180c2020a7f7c5510b253fb6149821e9fd70dec1e94fe986c20d6462947258daa1c922ebc60b0c1219322e9c5d3080e175a75aceb31d6a14847584fe7812605ac030819a8d8f1d243634fe5832a06740b580849fc701840424fe186e615727e6cfcd1d613f7e06d816b003d3f76104811a8027004c20b42dd855a0b727edc1cb04c93f6606c845d082d3f5e79386729fab3c9c38e4fd386060bdc66c4fd186c2236267fcd5303c633fa7e7c3830eae1be63a486f88e6b181439a4fcd9d6e177475c4fcb882e18342ab83d29f93114424f4fc7849e1b5c3b086cc8ea70a2415046698ea619a438383ee9f8b09b415147478eae17a4335c66b0e8d37de15582be805300a40188df68ddf1d343774fc384122722074c0cf01d1185630286148d43183435046c98556107c17e82be8d43154c1e9424184821a843a686c89f8316343114fbf87ce032a044c3e9053a18fa043c087000e02227decfaf07dd3eee1ea82c5068d3ee630583e50b9618f27c7c2891f1d3ede2c48579082d3ed613c84c70c313ece13783df1f630fc47d7c2a51f5b1c3438786de9f5718241eb85810c4d3ea626087348c4b0f64312465b8c12188c31285510862105a32cc0030cb619627d3c3f10c623e9678f87049f470a6c3204fa1885a0b3a7cfc42f02a612827cec2970c753e6622d8f989f37145c256819a9f330c2c7c14f97870e0e2c1e94f9583a609927c9c3d506953e460e582209f1f09bc15246418c16190239ec43306820b3a341c74f0d05198e331873c9ef710ec01b82d28d3f11547c146678cce1a7a01dc09b007a00ec7264e4b856a0b9a01dc03d007e010401d8e4b007a01047bd4f83856a0ba2725ce4b056a3e0a7c6c45b08c606e27c0c2b51f013e2e0f984390aaa16627c4c0f1003d3e1e21a84f28c2718143094f85895a145209ac60b026a117423086409f07392c7218f8188c60ba27bfc0d902693df62b386690ea6185a7bdc30b1c953de60b481bc85db0ad41764f779ebe0fc27bac2b508c60bb27b9c643182d3dc6634864518d93dbe0598f6d8dd21a1639886848e571d043954f6b8aa216427b4cf69197e13945534f6989c213b45514f678a7e14ec7584f658c121892373c74f0dcd3d8e23181328dfb1c143b086fc9ec31a4c38346b78eaa1ada7afcf210e0d3d7627384169eb70f641a64f598d821d2434a463b8c1618ea7abc6e70e9e1c7a7aac4ad09e11cce39985289ea71b043a487569ea305a40dc4f4f82d213ac0798194894f0fec2e844a5894a0fec2534f4d880e103428a4f4b87f60ff428a4f498cde1d6a7a3c06d09763d023afc4590ba11cce3af87610e651cde79984c30eb214a4336c66d0e6d3cce13b8f329e8b3c7c3a84f3d84e63cf27a1c0db01ba09927a0c16903313cfe304828109da189a30bc6050c2d3cf630285690c2d086614382189e771b64349c7550d251abe79682a08caf195c35781669e7303bc13e81928d7f1b643aa86be9e6f0adc15c83d29e6b020407d819a9e67130c30c4f3183963cbe0b4827d04c93cb679086d8958b0a241438ac49e5718cc74f4219838a0862794c43705a93c9e3a686a08a3701b404e45198a32101428d4f258ed21b8615086718ce21b82389c6570e260fe235dc7610d753c8e07a815a8e6b14a430c87351e431d543a94f1f8ec21d7a78ec2a51e371d7c3b086d69e330a2478bc26d1e2b0a9403a8f138dbe0314337c66f0d313c4603a80c51e1f027434987550cf90aa61548a8300ee23da154c07500fa2592153c2a904860a9a786c3170689) (ReplayFast.packedGroup 6 0x9dc03a80c4a20b0a743284eeb86d20d226f0ceeb1bc20bd4779501f8a66407a881c2ff05fa37a2880ceef1bb60c0c77850ff80960e820dfc5b907ca18f20ddc1bf04b606ea87ecf770e0143ee2708344a1f3047c1124b9d8a1e43da5a6c5cb04452ca65ce8b4d04662ca25cec23904562e7287bc29b0c7d43d635d81a6a1e70de405550f1809204b237cc6f90ead43be36081eca1db3a6430d8e9ca1d710d408250e98aae0df23a3c7472069040e21a8102a1cf16ec31e50e5821a069a871c11f0371422e1f0908aa1c3131c30a4f538ae23d4a86fc6470a1e16ba86ec49702bd436e2c186228df31be41c250d982523fb2368c6610da1435e2e185c921ab137c2698416a14b0f8c85250d38abe40d2868c28b0c5d433e11b8752a19b09d42b88616a19705a414d81bc854308dc15050c982c2086a863c7610449431607781f6a18713f431850c1839607ea85fc43305a942f63578616a177049410f50b9854242de7968618a16b11bc2f54f5384ea3d4c30b50b388ba04ba858c50f053606e402481bca15f3c7c31850ad83a242ae1ba80aaa15304ec73d50a78d361bea3a5c6710e9542962d1862ea14712ec30c50a181de427c30d8194a13f03bc0fc509d8abe07ea84dc10d042d391e024801e8e6713f43994189831209940eb83ff1c8d42662718f64a12f1b541f547338e6618c284ac6a10b2d1b0e13a8571016207bc36186c10cde1d5c063861500da12ec0cc4f539ea607ba849c5670c2d42462b390348ecb17a4335876487130e241e9508f8b5618ba845c5a50c5d0ca68458328a11b115c097508b8dea1a5a844c4390205391e20684ee9b67047c0db4da7885e040a080c10302020fec00281309b4b391c6d38047008a36926d3ce471b66010c6d34e47807a00fc0208e469fab10ac7ea50398b2e16440e590389eff01247bf50878d7a06b27eac4510a6a17ec24f453780963f52250c537094142161d582eca0230e04808476180921d8211fc207047d420e0198104a1031b5c152439d88760e7283fc153020d41f62aa81d6a0f7178c0118740a0f310ec01b82d6a0ef1b641515075896a05ca839c40d07fa165a1cec03705a90e661ce839907a5418e0a99062a0e310ac2fd849ca0df109c6fb506d862e12e2835c1cb044541a6343869ca0cf10e4083506584fa3d02333c42f020903ae376866701d540262289008a0c7115c2179061826604c408386d30209417e21d8106a0bb10ec082434f888a050c08c434986920f0c1a747158c661c52817c4e50a8d3c4620f902f1e213dfe0da845d1efd1d860da8760a0b70a5411150598bb2415e1bd85590155415605280b6a0a715d420b424f8d72093a828c3ef0d6a1c1a827c1cb03ed41362308130a097074c01650498ec618c2823c171082d402e221841f2015411618f86c8a0870a5c132501988b60bb280ac41d0bc611ea788c02b1e21404621282c0a01314d424e500788a617c4814500584be087a23fc91912e608e449f447d879a0d1a1fac47f07ea11f23a6c5e10e9940062ea85cf052a3fe61f480ca9faf0c640354fc18d16000a7dac5ff07213ea6799841f005e1c7c37382c09e67107c23c4f1186421b2238acf4d0e291d8622e81308eab1a1400142eb88c60baa3a7c45920111d3622290008e9300fc7eb474185f6401239cc6051f511cde30287368e3709dc7884719888a4112120c03f048102f602380bc8e2f09e47fc459b8bba166a09ac0d902691aa610486a88e1f00fc3a7470d808e4042381c2ad200d1c063028fb481db18247e040cf819e03b2073c0cf01cd03ae06780ea857b0aac15e42c385560b0a10cc22b04310476068811c822f034408b42df855a0b7a08cc0d1023118b6303862c8c5f181c317462b8c0e18aa37fc6051e650b6e15682da85c30ab417046198c0a1862318c6070c611b8e2f790188d371b8c34d46818dc61a0236ac70f0e19197e36a865e8ccb1b54332467b8daa19ea330c7030cc11bce38186f28d1b1c0c34646f58e721bd2356c7390d5919fe39c867e8d831d2436046b58eaa1ad2359c7550d650ef63b083bc8d8b1d8436246b18e821ac232ac74d0ca90fe638d83f88da31c641fc46cf8e2e0fe21dec6ff07791ad638083bc849f1b4412746b38d9e093a0b3c6b302cd1ac635881668cbf1ad40b340038cbe000a32ec65d0005195632a80028cc3198400146658cca000a7f9c04720290ba615a82e89fc3035c7f9402d8c1a3f82014c02d0051189630486248e7b0acc39e4fa185663e827cfc4571f3d1576306855c82e7036c0b946398c1618e231ec60b0c7918fe305863e82630364098412f81b204ba18dc2b70635042606b8108820f035c083410381ae040a082c0d7020904b606c812c85a30acc16842d785660b5a25cc60f0971188e30486228c431824310461f8c12187a175c2b505d5075e06e81d686fb0ae41be410181ae0402313c6090c4d40d613d861685a70acc16942cf85660b3a7dcc2971f71022630580889ef70acc7bd4f3f87b23cfa0cec6510b02193a08dc44501a2410c08d4197832e09540ce42e7856a0e4c1734fd588b63e0a798c4ad09dd1d0e21987428da70a4c79846998d32093c38786d28e2b116481a468f9faa11e22d8c5b10e2a1a3a822c1410bc23f74821cfd508f541061c187070def1d5437b503f804a016a81ecf3b053d)) (q (ReplayFast.packedGroup 6 0x97c12a81fa8e73461c5af922705de1ce418e83b50ca649349218419058e491c8bd924f24964942923c2c708320c741779246a487194c2888513244e13c492185c30aa2493c928cec31d42130c52f82331549493e65e8bc904663b8c1d8856719494936329916ea49710d4075c42901d549260e7855ca48f10e421580ea8cc7198c8085245850e0a92837c7c50f8e105a075ce6b1d423aa475f906f0062051c0755243910621fc20b473989f6489c13792431fd21ce454084c30e69490e6348717154548be9178088a4830d34187834aa47f18648e6d1cd0eb9489e91380890ca648ee91d8088a47b16140fe523b8bee47ba91ccf2d22e541860b4827d1ea206f4832819501b2018402480ef01f641847978409246b073400f5227a44e05a413e923509d648de07e8194a46b144428992338536182c4419228a4631444289829b0c160fa479b9228a45f0ed4329522d885607f2915c5850c0548a613e8f2f1e86073c20b52278a22144c14d860b244e13bc21880fd03f9489e0b4827d032a035c07e8f2f039e220c20b514184f24504883522584f2131c30c875b0cde44a2911c8b911764492910c55f03fd47a62e491e8a43f06e490b81bc82e70c5c18c8172a08f3d0c8238264a43b00cc7f852118512484290dc28723a948661378aa514be2a5414386af22cd485e0248132a42b3cec1535213874e30320acc0ef02b148461438acea41f004c20b801b012548360e78264a417458462e520987fe0fec2ea5207a35207fa902c2651e8605b420b520381fa065a900c16b012547fe36c86932325155e2ab8416a3fb0d9c75d5037a2de40dc04451fb86ce3fa475d51f9849a06a28fbc06702e547d68838aa2a3e745bc8a58088a3e311640b68516a3df0fa414e8640a3db144c20b51eba3763e3a8f4c5c3082d479e11e91daa3cb08f41198b33023e26fa8f1c16d20d947862dd875523bf16ec87c51dd850e1aba8edd1bb054d476628784990a8d475e0369192a3ab0a8c8e9c6d923a31a4c8b051cf8a2208728e3c51120d9461e60c8cc716fa09bc8c383b5198a471c3498f21212632ac1ea91be8e2f09bc38087170eba09248e6c6710549472e14a8264a39345a40fb51af82da12e28c3ccc718320ed46629187235e471e36c91c6a38712648ce51af8976306413791aea30f3064662826f2386461c8e3c2a71f1e08f41198b1f144a2f3c8e2c11f039645b28c3c6d90d263c848498cab206a45842af8c6f06c60b148c351c3998a470c2b383b11955470e6608c1904de1bfc81a8aa90eb61d7413e866f0ce203147c7806d1e822c7a8e0c4c10c3146fe8b08c6ea37b0a1c78a51bb8db246e63499106a36f03dc0af51b5a20e2aa28d9d1970a891bfe37f91b19e92441a8d7cf210c3146b67c78b1ea357105c8d2812b044146a612f819aa34f037c0c051a58b6a16f420b51a3835a468635d86d6a0b7072c82d519f862a1ad28cec0ef02bd466e13e80fd233305a40ca51978a12143420b473385221cca7d3c6071f4d1a3e2fe868ea28f11148a350b984de42e211fc13f047d3c4617b8f10a0170bcc80550c38522430a16ec04105b92d3614b8b4ca2270f64889509f84fa427a0b3c0d302cd197e069865e8caf034c32b46b181a61ac28cac2772251423e147908ea2d709fc8b5519384f60312837c03120dd40460179010a1c309e4870507f885e41fa381c0450e05042621a8108a0bb00dc82e42eb809a0baa7f0c0371fc1464614d851302463d428c7c35507e146361518f3b22514276790909d2069462e13f858d03f5462608f8feca11f0f8c8475187868a46161e68390a30709ac14f518187c20fba8bfd17d082e18340e78f2e9c8f0734723517d824614347a8517b852a072c8b6818f044606d42dd8653011145e61ef83eea2ef143c8bac6470111083e78f862d041e1b328b9c231054d1d561f4829d0c82431c0c7405d80ba009c3aa517187de3e967d2862e9b670a4c6d9516f87d20a7431e516d852a087a8b5c5830c4145a612f825301de0652723c1b9037a0184723516784de424a8b2c4e50331458e2768624a2c301dc062421d8b6e08728afc29d07d2022431e850b04393fe62eb8d7c831f0a747fc41098066063c084515d86620d041e9434f807e0d3a8adc46102654536229914ca2b30e7c2e95157895a116c28a468f8c36192a08cc68f0231046e103811aa2ab16043114339867213ba009c0150025454e09081b6a2a3107c6fb514f8b960e82182c305229d3dde7bb8618a29f0ce47bd514d8bf2128a816c033229908a62e582288cc7198c816514d886a063c082514b88b2145a16ec2f505b945261d89078a28f106c0a18478a28b09ec30c51438d721b728a0c69b0eba18623aac755016544fe2278730a27b16fc111513b8c86188a89cc94d00fa23aa89bc865082d44d62ba855c89ef103427b513380820b7a898c4ad1fb144be256863ea25b10ac2ff849ca2570e7c11140ed87ae09fc076512980fa0312893c11f02b9449626884dd082d448e0918464a2430a8c363c6c70db5447e15982b70689447626d84cf082d446e2bd858b082d44661f0908b222f3e941f75115880e0fec2cb511389c20d32888c11f1fda057412f85350371422e147908aa21f441c886cf6107dd442e88391099ec20fc2340c3f3013a06163408710830306141228180a20f) (ReplayFast.packedGroup 6 0x1a4c790919322c240d430c805f08424a3a2b2cf8f0dba1ab436c8f210dae3c7c102826f15461ce42b290d303fa037c92c83ad1762423c50e810d1882287411891c2a4b32f3c6238a25046204348e1c0570299159610285648e7309f40778738954708148e183b50acb18443269080840b08142b29259039645b4934810b031e13ec04587a395461e8c92f52598aca4a72929c2331d4115969528564a1eb09bc95482a48acb0fa414e928d0ac92ba62ea81cf03ed159614e83e9040a43d493084fb242218440ec862901d609bc2b28b1915d20d7c15286dd0cfe19b404f852b00ae119c0ac89aca41f46c406150f5811247bc30892670ca515962b28f8f09f6484436b86d90d761a4c79081ad02c243d28ebc0ef033543d613e826f2147428c92c5081a3fe3a822b2c29d07d24844102826f0c2247bc04481350ca60a942f786d7242209f4137860503fa07ec07781c324a6488a102c56509f608140e5916d0216063c0458afb0f470a240d791a11f1d081690887a30aca13ec1378bb1040a3c545184fff8db20a92102c26f0c0a4a5454586910d26058c35d86cd0db206a4102829e8f4709f4951856524322bec14e860b2422142c28384fb04de1e8c7df82a504fa3d0c36b86d90d761a4c0d6816104ca073c90791d721e91e8e908826f21020a7413e860b1e860fa493092110a16141c27d86bb035a058413281cf24e23ffc948859d0f4648f420b47a3903249ec3d1523d81fa48f2938c1cf0a1617548b7853124e115962b292ab24d3072c8f7916d0b92170c08580d9031e49a40458afb23d709bc1448fbb1f1e1b5c36c86bb1e4242748e881a70c2e186412a8a810abe12ec83681fd01ee47aa955d2a50ac94aa684e86d8a54f191c2d752a584fa4a8e0e587168acb159494e52a1a20e28c294fd10714bd4a76908929b84de4a6615292978db21a4c94ad10715154a4e90882a48e7307dc0fe91690abe1ce293dc6c50d760434118927aa523125c0ac456587d20a7404481350c8e1592946c08b01951596908826f054a1b647908619242209bc152851f0aca2ec413782a50dae18149468c8f049a08cc91145658db23c84349827d02ea2c6c81a919322c24a2c2b2806f251f12ac32f872d09914a3613782a504fa4a2e36c86d70c0a4274944c1c30d99068e12681a3042d4a1e53586ff18254a160e68f2ea5070a743058f2f039a0fa404491ef0ca617bc94080cb248f0244923528181f607f293fce8b1cb6081c76e527d9c4243c473b5269a2da49a40984717852e182c8b68265031e05ac2cdc049012513767a4903481d72d7c8c380eb09ba1c5c2cd52558d721a5a926cc8f04662ec290cc08b031d166e1da859b242209bc15286d90d26441c90c459ba49a166c92a51ffa4fa47fc511527d847a08c45e5527ba13649e612681a6a4ef45846295275a2c22e92939d16115dd495692a853b24e3484413782a524df1b6492ec69304fa497292ac29d07d204d490891c304de0a9436c8693205e458492b502f86c640ba2cdd21104de0a9436c8f210d261b5c35d91c304fa0a741f4851f05de13ec93086330a6214d40c7808b0b3649540d6816124b1494607d8fe28b3739dc74b8e9f1c92084c2cd9034a49b470c9298ea0a4473a6c73b81a30d9947ae837841702c61f8287ac27d09be03f40cd4fbb85123e3c0b190f50dad1c5e0e5916d052e088c2e4818f009204c424c919d0b8603641da80930036019c0348061244646f47dd8717249a0d8c892834920da47aa926cf1915dd3eee1378a311f1e1b6479091d122ce2a0454a83631f75488e24c8507236e3f628f5c2c723d146f658d91eb154945062c881faa0c3466c83044dd89ba0ed4075918716be143c14d826f23de488c90c924d237a1c5c5d28363220e450434984bb0db24764153823d13a1493613791bd1795486652f8aa504660ec490c522382d23d4423091c3243d47fe11989d0a3cf097c0dc44dd876a03ac8c384dd16bd46c679d82a48c6f126489344dd89ba46c426e86370396459c8b6811f0762479c5094f558db20a9a31bc7170a1e47bc2e185c9039622e445d8c6b24460d8c8b6818f0362151c8e3848f23d1137628791ef0b8617248f88aa51eaa18dc54084dd058e0d8c1a491d900da267411e91ff054d3d561378f550eb619bc8b051f183960a6c3058f2e8f8f143c04447398976185231bc29b0c161f143e38a8120de449492591c681d72d7c8c38739076a194c044865304de493431b9211054a1b6479091f1238249bc0759250a4df09f41379211054a1b6484e8459039e0eac2ea51f184de484415286d91e4232f48b383b1194918de92686370ca6182c0e5926f23e249c43ae86711f1e28c438b84c301d63b0a938c26f238203ac76184c3154a3d568b383b1152903ae17784f51eaa106421a82c701d547c60e5827d23e20992937cb191f1e1b6434991f524db09f484e522f946248bc52f526b87aa3cda09ac13524d301240c752678b7609f41379211054a1b64790869324cb428c92e526381de07f2930cf7f0195497e37f8a3095472a8c58c828902c63e3c8d081a8a4bb496492dc25f213949668eb8198a4af2e94577922f13f549564d68231159d494e5d88231141148be08682311ced1ce68c38739245d493e65e86ff1549492e12f8255208d491e047801ea487024409081c0a44f))) (q (q (ReplayFast.packedGroup 6 0x544073919122d213b426b84e9226d05461f4827d05363d0c942858d07ae4a040fe8f37248e03f491890ca81cf0a9c36c869304da05a413e815101ce28720a8c26d054e1b6434991610dba1ab40b48f6913f62194905846f018a030c036815104fa42320a8c0df01f607cc83c8151248e025471483811c4d3da60b4827d01cf3cfc27680e6826b09f40ba8c691ed23cfc073c1f322f5018e38b80e700be4a0c031921104da46c409a8ea09ee30f649384063a42209b415286d90d264a847b8921104da0a9436e866d0db21a4c36b8063026b04d4119929e826b441c55240638ca619441f4829d23ea04d4031929e8343189c0fe84bb234d018e13f81551cee34cc07a8f9b1c06020c7f880631c4209940d092889f3739dc6998f9b1b72026c29584fb1c9208349114f9b88ce05727b8d21104da0a9436c86930ca235647b89107245d3dc6883899c9ab30a741f4813481cf1c5c02f827d01ce331c5e78cc50ca2458c119826d18de474c1534ae980ee3c3a073d08101de04dc1368f7104fa484402f808922de0fa414e926108b219548b180e710be218c6358a1d06b201dc34b867f013a022c7df8ae890c708cc8d8927490bf2f241198cbc81cf09b4908829f0dae1b64349916124e649d442f8863018a039c7434655979a494c66140e7822639cc6ac827d02ea0764036806f00e6039c34e8655038e1b340b08f9aa1033dc4840508d8336186c0fe4f71a42209b415286d90d26194c7b880ef211a09b492bc2a50db21a4c93b508d84fa13b4846917ba4b2066a846c25f03ed3dc61369211054a1b6434991610dae194c02f91ff22f63dc450e89fb24ae11bc846517ba3fe09b492c917aa11b423474b517b89da34cc13e921103320584366818f176243c4723ce77041a392238bc05f2506391c0e5917b0e2e1b4c3e38cc7198a2aa413f926d00ea021c8c48a25047a380a941c60b0c12331a38bd17b1c8e072c38b92830c1209fc9468297011209940c7850723ed4a0e38b805f1c8e072c13692688e2f45ec72381cb04fa1c5c30484e30c4249942bd858b00251c5e13e805f0e2e391a8bdce470396017c2eb928322f61b4c64886451552441c34986d9054e08f48c48a24a2f7017c13681cb22f649a4322928d963e4a2e78c8aa8a4d3331c58e8aa70512058c15286d70d7647c68b6818f0216022c0d3517b80be09b40e5827d22f6191458f8289054a1b64349916118de3cfc0fb857b0b1603bc009d16d052a0994111846102da004c098517b84fa1c5e0e58717198d391e5d891f100be0a1c723917b192209fc93687c7198a2aa46378233237f09b48c6517b850e09f43e38cc5237e08cc9344e47850e47c402f85d704da4a0c11982a30db21a4c8b08e4722f646d2941ccc50c8a330a723c27d05323cbc7a181cf2506191427188c118de466c7a091970102391a941c29902d2331c636850f216213940dc91ef22d2456a938c26d22c2441c540526d89c21892934c26d207947c6908805f24da47c45e68bcf04fe191413682a50db21a4c883927524d2297a936ccc5198609b413f8645054a1b643499107143a2a94934c4e50c49499e1369160a3e308cc8f88ea0a37f331c271862504da46fa8f8c05f23e14996077827d09c6472292cc06d018947c6649917b8c8a32425cdc4fb0b3a47ba50ed16118d508162d28c8e80bf081413791c30c222e6c1028a1d00be47c48bd92378dfe33028f8d17b1551470e1459298a1c31bfc5e447598eb24382723c25904be391a50ec205238628728f5c39d23af0f041e6834ca3870a2c94d518785323efa50ec05f143a47145cd50f5892e1512623c1cd21552e6e102826f252a1a5c349869b0d721b643ae82a504920a1c52f903500ea157c0be80df03f92a8e14391b0943b081402f8a1d1926143c9538a09252a1a4c36c82a7047a323a50eca1d144a2f3c8da8f3b22e528768bb91ff252e0a9a39ac0dd2469083e143903c840b08141458a1c840b017c1028735198218440ec80eb188e0d7c327826f15462f3c14382a5041e1b62551c6d306d235f254ec6191e92464a39ac2050c220764075805f143a45ec143829b0c1605a413e826f0c222f2440b881917364a0c1af8f2f09f6144c28881cf0e6a105c25d9236943b09bc15286d900be083e79086932326186403684bb20c90816649805f0a1e0a6c7a880d90c164a140b490cb04fa067c551828723e220648f792471e5e118407d81cf21aa065202fc05f041e081492f8b18840b017c10286111f1e1b6434986d71e3e0a24327820f1d4247d48da84fd153a18b494f820b1ca51596790869304fa4992107c20f051609bc15286d924da09bc14582a50db23c84349827d04be428a107c205163e3e3c36c8f210d2609f41378565213a464c30c825f00da12ec8eb8a1c80bf0814107805f04de43d414582a50db21a4c9508a9d84de0a2c15286d71e3e072c14a916d02160364111859d08c218bc31683dd07c613ec065808b00923eec0988a9d0b8a47aa87acb1f1f1e1b6434991b480bf147c102826f21ea2c7c145805ea1eb159410750d38c1e05b41324c4184fa03f42c281f88acb0a2413e81cb21e9083e2b2929c8353083c0d44aa38a3e09bc02f4a1d9f1e1b7435686d91e4218440ec918724b240d406f87398abe07f22b2d2110a3e09bc2b2805f854a09f40ba86d92516) (ReplayFast.packedGroup 6 0x4af60b1817ca5771b3466052b987aa0d1295bc5cb20d54ad61468291179d4ace23085d0a563072c5a644dd89ba441a957c10b02a943868708a5e8c2b1a6c30a52ada3ee099231dc50b0c75391e2838e46a5570fa479b527188a249c2954c4610c053c4e1368f13054542a67a88e6188a2055a09ec13d1cd242a46e0413d827a050c0a48e60a54f120c2a347218e561c82952c60922de02241f4845900c5472604a8db8a0f3148474b4db181de09f48e44da99b8e3a0409d8e6a827b36a409e8db085af0b5c83c803503254a8e204840f0a293af613e858b09d218826e1c12f2166115c6e18e9b02963af294ec27b22c14a6e2d28ee4a53309ec061528d84f6464c9469274a52b1ac432e529184f6464c939928d80da4592945cea11d0204fc6e34bc19796168c5e04e7ba42e063a6eec2f31bb92a7613d8a9c8c2b1d7430a4205840a371a711c7511e3e423a098c1cb026211841114def9cf6052c6d84d9d9b3a37bc04d8e22a513334c69a814b1a79025e6ce8d99012e36fa941c485082d49de69a8d1d027e334a7e4cfc9093e49c62298640a4d3084c72452619ab6361c0a58ce4a49b11840248130a4671d840c75231893e3f24229863aa45f11b4295522186fa0f4a90dc291214947fe03583c90195004e0098bf8a3f716ec110456584f615928fac1cb043d47c60ca82650c1a43528eac5fb03f9469e3068416a337434c20b91a5024e08827b4c29b1ed145a62dd916ea25f0f8c861508d85323cba840c4df2335418614c850f1c4e487a191c3230c313896910903490c71b647c740e784de185a010c5cb0c81004e009802104da470a009c0e70026160c79f802104da0a2c92b44cd8b0609fc86044cb89c619248b542059c260254712401381ce182410286d301ce09fc10281cb03ee03bc0fd858b0af6182400943f7899a0fdc2654205840a05a4073827f00420a2c83080ef03fa065430d84ed1d4209b443191a6a0c3081407380210c5247fc840816904fe1824271919b032a419406b80fb05323cbc0e781f31e7e4184042801b232d0816073827f004218a410280ef03ee45a4328828b04fe458c8ea908d225d47565e58acf174a09b48b088630ea73cec3a9512f851644bc119826d234f0a9479d8a1ca2d3138c8b4508d84fe03bc0fb81c300da32dc276908d00ee2e92846d1a7046642328d3c2a70db21a4c8d3826d24e5469e15386d90d261b5c145826d0d8a3c7c3038a1d0d9a16948bdc1a30c59457e635913784da4752102c20523fe44be15386d921ef1a4c850c26d0189423603b8c6a840b47fc07380210c520814840c6511d4108168ff806d09c632dc5d88afb054e037c36e86ad040a02545049037821a0532102c6d705162824102927a9c8f13448364cc18d22441a65bc27d235207da0d0c0ef032d017e65b83a7195100860108cc101ce017c723827f0b0606848608bce8343160c7238aa903421b647b8c26b2489068603a827f0d261adc7b881a080bf008466080e71c8e017c94190370da62f3a81bc5831e7e31bc551c26d15464582723c27f0b06190c8b58623077e0f6487b850f1c8e160c13f86430c460efc87b85110a2645ac27492329ed3144c28892289983008402f8cc103963da47cdc58304fe07ea7b4ccc71ebb0a5c79cc5bb04453306908802101ce330458f928b04da160c79f865518dd330607380210c8645ac66090369c8f07f40fd843504b244bc2794cc181ce0084321916b099e136c2c1827f0c460efc0fe81fb01ae096431e888304391c5e2c280f703f90726044850722bd039e02f8c908043017c94187170042072c0738293192209fc0e486d31c8e2aa4660826d00ea441c34b82650d7205840c184bb098a18946374e47839609fc0a841c98042072c02f871701ce324413f92830ca20546149916d04ca06c40c740e780421c5c02f928301ce07249468151039609fc14b808922de099425a914a8393017c94187170042039c0a8827f22c6072458f8c6f1c5309b41448655a36245820e4c15104fe072c8b68089031e43143b041518ca20a5c0e5827f22da09940c780670b35039e01081cb00be4a0c6638b1d052e09b41449269054a09f436b82650d7605848f840639e6e196a010d24d00be4a0c38b806301ce3a849268020807703d40fb4021854e1b6434986d70ca609fc328829b04da3dc432a8d33004200ec132929f02c20a1c0c786cd0362391a01dc3e91e6e09fc14d8f4304be073c713803b09aa3d7201dc25f04fe189c8e381f302a100861f48f371a660a9c36c869304da1b5c13f829b1e8638a413281fb03ee4a7c0b081710abe162c82e8105050e446c8768e91004200cc366843d0a260aac2118e031b7203540e381c91d3601bc01d84a90da138a613f829b04be073c713921f0a22105c88d84e70c4d389e14d851303722f2623091ee90bf186c0fd46558d2649c20a8c27f05363d0c1f48f372236144c09191ef08a6056a073c05f25061c5c03180e702a2195413e916323f6217a32ac27d00be4a0c38b806301ce05448b1865506ce3fa474a465584da2f2490d8c6882a3017c941871700c6039c32a413589ae13a420b40e78ca619440b4827d01ce47fc8c88f39214245a406e81cf09da135c30d84e9082e4a0400d808481cf09b4328829b250a194c0b4827d00be0a9c36c8f2f1e861a4c0e79161026a)) (q (ReplayFast.packedGroup 6 0x2f3a34ccb910d322b7a355c7a304f61aac36c90a323261a6c3ae90cd054e4c52851d2f700ea4b6452f47a3a146191c3d1512184f64c2a877c1d1248d1e8e24b87a2a1c307448c450a3892e45a43d1c6ab0db2449c13d8bf90da246b2355c693220e1aaa396c289230511ae504872d08d6137492782391e7a3cb4153928688d71cb43d190a3250e438414381c50d8611aa1bac37506e6075a851d2870456438204bc1b3012d1e8e14a90a307d216ec0c7864121f20894045928709f6042c3d150a384f648dc8e19286a05f1a4434b86cd0d72076e12681db02f93f1e13c86052575199605680af0cc91d562dd8754825304a40db4f53806610bc0834f45810201fc856801e99833cf46474aa58cbe4c5a0d7ce130b2a39aa0d5c1af049206aa44fcf3d1e8a42923efc2cb25c11cb60098a490dfe2dda355c65f261d083e34d875d1e7901465048c910026370c0288b3317221aac153410fa2420862028c20f00260a0c087825504ce4c2498180131b8607143028175033e1b0c39686530fbe4a740619193015a02bc0379315050e4b6436b86d90dba1b3479086ad01a640d402886188fbf1a4c36c92d926291cb60e286c30c0a05d40cf851f20c219343ef929d232601bc98a828725b21b5c36c86cd1e4240d439686188fbf1a4c36c92d92522300a396c56f251d043e648820f00260a0c133810f26051aae36c86931e42197c79e930c834b0a7c7968f3c821f05d40098dc30e5a043c5c89211053e1b643498f2124ea464c32f8619206a01b45dc84bb0abe4b8498d8196821f1cb430280131b8607140d28d591cee0344087810d0fbe2b7c908829f0dae1b6436686931e42030c8c98619015a02bc03784ab252906960098dc30e5a0714361864d113e04340d286910d561d44851489f95be2c1c58f9211053e1b5c78f908f074a2c42396c01323922cca107ca09041e324232fc2730162030a107c0131b8640bc1078b33172209d415386d90d263c8494f92752326433481a861902d201b45dc855f09764c7232ec6931e422a92235c3b3152a300c96d91068223486404e40518ac615bc25586b10cbe1cb426480510766227a028c6cf0cba11ac0888051029d1b0e0588f52841f40bc98086c30026370c13d820f19824a1c94b92d899834a840e2827b0c0a4184323816109ba0a1c7e392d889bb29ac26e8c14841f004c6e192a104f619348778571198246d41078c189f8b1b6496c4cc1851e4c843b48f1f0ce233047e28a6aa643423c1d6931f87663282950c27b00262cfc52491bb25b11b0e0098dc302d2004c13d8f470db24b6459f81c50d86300c94890610766194a948c3b30c993d1e13d86931e423d1a8e0d29d1e924702552d1071e7a2a9293ecaa9198a13762b484dca4bf159c26e4f47a3263d1c30c502fa05e32420d2c28d1a6649f404581a4a147433413a80c3206a07a41da814d0766015c61d502f8c0a004c6e1902f16662b3c5c8827524220a8c78c86d70db2297c3498f2103c3030c8c990350c32078403684bb0d9a05840cc502f8026370c30291c904ea071481792d51ab239dc0868b1915be497c90882a30dae1b6436686931e420584851502fa392071413a80131b861814948828d021a49f473b808b025e04b485981a51b724bc422b800f000a1b5c02b8083010a3e3c8178be0a523181456f921105461b5c36c86cd0d26058494892a0a393004c6e18b3f1576484413782a3021a1b6493e8693011647248c9531da5c2066c98dc2cd0596041a98cd313191d4c5e1d98caaa62b0ecc6015313876631e282fc03720bd4c4634a86c103d54c3e1d98a94a61b2ee41d98bcaa6171a4c79080c303ce40d291cc00903ad1afe14f86bf03d943be13a81c521de29ac91c9034a1df038487791068d3307140b18279220e0a343028698a613004c5af50efa1de1a52983c42b0b254c1613790bca603004c98093038026370c7505301937e27744e88e2184563a826e1cdc3166608dc5c84dc3845a08c459f41a5821a08b40e28e211cee370c0d286cc9eb33d640f752ff8766166230ac27b0c2a464a97ec199032a00cc83352fb8032002c0424cb98c8a1f1a5e0ccb917822f3a65cd2f9198a169c65c52f98b4a16ac65a52f780ea29aa0bfc26b02fd4bd60db84ad25e7048c28a52f19c0647268e48e20a3db14448f652ef88ba14523b2c5a50ec94bb60db81bd25463f62975c0c91e6e491a974c3671c123fa67f48c8ca5cf174c77252e58036003404152e384fe16341eb8626a5c30f548c2834ca5bf323496ec35f18614b6e79d91829b6f05046db52d9850e0a7a916c42f245948de91b8aa8a5af103420285d4a5ab193c75052d3886213c2968c0ff03f94b3e23085d4a553120495444d18a8a152c2688364a59b036c06c81b8a5973a64732817b1c0548360fb92c30209405e3079016a27718349065075806607f26cec1bd036e1174099409984fe160c89d409780ce41d204ac0971b3a025404c8e08a5930f6431284d52549129e2a884a70b214b1e13582a4a58b069c085821e8d4307ec96186a10b2144f614a913c90c32184432801ea1074b0c84181f6a1cf0a5c87352c383ee10e40fd50bb852a42ea8e5c1cb23954b0603c84c703014afe1ec84e10c4d495692a818283530a4435d81a88da30a2c1524115822a044c368517b851a3c7c362917b0d99) (ReplayFast.packedGroup 6 0xe9c5b44c0d8ea23f1c13682a50db23c846064c69847244846614c0d991e3cf4648475180262cfc60a8c171e7a1af43a88c031e3e486c909405f80be077c5fc801304da0a9436c8b5f0d26197c98946bf838a08ac35f4aa58d26197a3b1d3150d7b197c7a490cc80bf324c57d805f052a018c0098fc70d7a19245fc87631f7e409404583a702162a945bb826d09fa0a948d081aa954b09a415286d70db21aec34981ab09fa197c6524769876a0d9235ec6bd00c51d8e7e380130ec62ddc5b8826d1e3a44ba3b1cfc704d20a9436b86d91e3e1a4c8b0865f0ec6067479f8c69225e318a3b1cca5225e328235ecfc700be0a04009916322aa2fe435e8e2916a51af613482a50db21a4c316c65f2415017e0098aa50ed2017c57d45b184f61d8a02fc64f1f8e017a220c0f102bd017e24b8013181a11045bd8c1704e60a9436b86d91e3e1a4c318865f07c6017a220c203002611048248295167e218c8908fbf204a1af40459052888309ec2ed8e491d2e2fe47c786d70db23c7c3498f210c6218b4061903507c61104052854f0b6202ea606c50109fe3244606801317f241267c786d922422d7a606c4970bb6018c74b851f02ea09ec5fc8f8f0db21a4c790929d206a186421084770e431c842644863967e303489083e320911da614a80630026218c24b91c323622c7455d87e115be09cc14583ad231a2c442a283e309f618c43b1c7630ed21b8689086e0997f09cc7508cbf0da146c624b8fc723860a540098ea12392151427d91b10b3a18b43b187690ce2473c5bd8c1704e60a928e7c0131f1e448459f51c989ca46d48c651c381ae03640ab51b580360034432808500ee384a8d8c603044a088c1d9812703a616641fe851ca31b134c26f91a50c06088c1d981d30b31218e0098863163a2aec56f82730da24b5465fd1210db1218e00992d510c613f428c8ec490c7218c5bb4aa5998e2c7c5be8c191f1e1b643498aa490c732fc609912110c545561eb91549eb302c47ac517b81e202040cb51298126032a888c1d10445414e08581aaa073181c2d2917a80c7018c5454e1985161aae11c82a28cbb138430f41db845608cc5bc40638cba018c0ed801317f238643218b5f0d56476a768c239179539ce143828b179d044634b867f022138ae31990f89a8f0a4c888465d83b62fe432e818300262d7c647823923b5197613b8d471925018e0318a08818316f410e406380c603045fc8bb1050e09dc009865d16a646c4894465d97620a1c13b822b231a314a071c2b3056e4b9488940c183b6018c03a80c101c6386432e8e7322de16740098e2b24a62de2715c287038a08ac8c18e030dae1b1410b810b1c56063a739c01316662f2c710c2391d4119760098b3f1722197460a40e387b201d430480130b7a39cc07183e9011245bc79b85130a2216cc20b801900161fdc40b80830456380a071c0131762038c7108b7c9ce716f441c883701c6306404491cf22dd38660718c928d4709dc6a345bd87b246d2071c2771a8e2fe2031c0c100ea038c2de811f03b60d0c149811f0c1245b487c80dd04a6097c0e98db303720324284850d00c60f5c0ae84910a5e40e431045bd810e4ba21a1c49702b9045e60c82391989039627d81c081c7030408f807503b6004c4418b5f01c645b487c80dd04a616f4647823917f1038e5af88830526047c0cf905307b20c7410186091c323a1c8b68e5704a6097c0e980430c4a188c08b84e702120d0c35190391ce63b44373837f01ca038c1615053823e45b487c80dd04a616f62de9052a37b08bc6474e2b9c563fc28dac4e7235b15fc30f4021852e0082829c3d90c4a188c26a84e720a507be058856d03dd421e22a8416818303045454e2b80660552060c0c115f506a62c0861e818303040ed81a90c8a022427d8bf9051248640b191b9210d06a67e38f1717f1030698481a903b6030456f90a300ea38aa851c23904562c6c56781838c8645a2060c1a901820a244ee8c13031e022c883816300ea09dc34886970d7619fc35c809d02fa060c29180df255e06aa715ce03031e3fc40308cf3800a024a060c16300ea09dc06091070d2e1ae40be81e319e503060b182771a66380c06086bd0db20a944ee818f01163fc40d38033255d06a600981a9167e3c6455d424f852a3efa0d4c24f0ca22bec1388163220e3f1c34886931e3e1b641528c13183213f4303912f03521b346068b91038644f2127c271049e2b7c58f8d4785163c52127c1631f8e351c88341dd83c60774127817c9a8f01d46a34cf39c5633cc8174d479a8e3a84817c271205d3f1e144829118311e8e2a891150ba11a661eb859683bf4ad4567828f163d030613b86930d6e1acc06081df02f919761178ea083b7076c648446b8ab248e20edca0903b611aa26ec64722d1076e009828304f6076c26e8b3f14922de488386931e321b6455d86d1054e0a648f28b7d0466182c28787a31665137632e81db0d321374355c23904562f2a34cc65d03b61a6414e84dd047246f488887c68cbb076c3558a6b0cba3d523d1d1e702a11aae88386930db20a9c26e469984f649f426e865d0db21b420edc01316be09ec3d186ab235a01d488386970d72428c8bb86992422076c1158fc702c62b3a851c7a30d56428c8d6ca5f045629aa851c27b220e1a4c34d86d90eba433498a86d10456)))) (q (q (q (ReplayFast.packedGroup 6 0x47c6d981d11ea23f8c923853907b2447a084c05f0532018c0b480a90c12099403280130ca2458c34c84d709d2042428482d7053218241328fe306ce3fa458880351cce38fc77786231e020e041eb8f548a130a6408f8f511cc21452054c06d00ca017c14c806302d2004c32680a922fa1a440c491b30ebe3de40db85090c2a03cc7ec8c0d0ab21874798cb3317962e4411c828b1e25185614c8013031246cc8be8169233247c425d90d50c2a156430ecfbf0c391d7e0098691031246cc14c81690ebe03cc0788d15a05646c4923475f80261a440c491b302d20a648be806d233247c425d90d509ca156c2ac8fe30c2a414c0af84991f0203241d0861c8c2b2ccc5e58bcd0ad218520c4c169053245f46d98883031203cc07890ef1819062614c917d02d246648f881d321a902a6032864d00be0a640318169234202a43af919922a6466400991b3053219348d0816903123d3c04084d9248e3f1c83e90a9082d1d7e009806300be01943268299234202a48d980f30ebe3de47a6874f1943032c1f3861d1761303614c9017234e09923afc06301e2004c02f80650c9a0a648d080a9236605a481592471ea23f1c3af8bcf80be0a640318f5101e619345d8815d08a212741d5861da5f23b22054c299023e3d447a580a301e20204798919881470a6408f8f51254605a46d98091011e303400f80a31a29019602f829900c605a4032860904ca3d0c5e78f410326138c26b80f1181a02a416bcf7925e606da054c013053205a430482651e9213a426b84e309da3d0c047924706360d9c7f48fc70152105c09184891ea2455c22c861d22aa3c0c7458e5b1df63bdc16b870d05e63bba606c29902d2047c6d981d11ea24a8c9234bcf853218247a1816904ca004c5e78f49194219246064ca180260a640b48bcf231a3de40db81231942135c28a4ca182d20a643048265194217f48e4c62723870efc065518d979e0a640b4860904ca004c8c68f511e9a075c0048fe322c63cfc2fd815ca31b023c009829902d218241328f491e86048c815919909da135c27483671fd23f8c20b831b1622399c01a855b2386187630e918ca38745547808eef1c7e0e047aac1e916d12f3e14c86091e8605a4132811f1b6607447a890531fc6491c8b1864925450196031805f053205a40098bcf236601947a0819301ae03c47aa917d092e43543068fc704ca491c2ac85551ef214c43014f5580c6017c0b48f4105323d548a9d2f51ef13d56327806300be05a40c98f410026466c0b4829901ae03c49238fc70c9e03cc83e84d91ea2454c20b40658026018c02f8bcf23663d543488064a3671fec41c88bf103209cc1458f47045641da348c0d725f613948cc406582d22f3c14c8013181a46cc7bc81b709f614c4090919901e603c48cb860d1f8e099400f855b00fe01941d983db07a60f745af80bb0d221a6c78f875d0c620a3c31651b3853205a4047809121ba03cc078902b003e46c67a88fc7232d40ae048808f053205a407980f1010a007c7e3907c981b125c14c917d02d230327aac05f0532018c009864f234240ac3fd8839117e20647a3822b1ea946866a48f42a057193c815919b86ce3fa475d418985323f8c1b38fe9001203c46be8189233140ae327805f0532018c0b480131e9e40ac7bc81b71e9a44c4091919902a644be06583e70bb244ba815c05f00c605a40408f4f0532491c7e3907d2055463606483d2a057017c14c80631ea20244327801322a6193c1d682ed0bb244bc24d836925be379471f8e8b1e063bdc8158e5aa2a7122422c912fa5fe180a68ac299202e099428a8d3108b2116c6ca8d75017a345283ec169024606d420b84d920d93f1e30681d504c92f3e14c8169023e3d444418fc71e82064c25680d701e62f3a824c28b0b6218c27e3c1691b6602440478299023e3d448298fe31e9e0d0c9518f4d20923f1a829c0f102a9412620584110a293f1e00f81d123353d26209801d03ad32868b191990c4203c483e80170109303660690d5021247c42ac85550c05303624b8c0d053205a48cc854501e603c48cb80850c1a005c132907d0ab2180a606c29902d23d3c2728f412366020403f860d04ca07549239153003d2f3e8d290f89623155483e92ed00123f8a34cd1990c423d9407985550d311d461f18c828c5b2f348668bb883bf09a470c41a5844a088c092825f1e8a066208bc26d054902ee139862c80bf2824031801300be02ec0ef81a50ea22f3c5be8c19022e09b414f86d90d26458463784ed1e7e157c35f80df24b2065a3a8c01317f22d7c0ef8afb04d20a9436b8269191e08e45d880bf838a40e205dc05f002602ec55d8b1f16362b7c1368e1905161b5c36c8f1f0d26429432f8b11074e2c1a05dc05f0ea219343288fc717f2324c031801301763034134925681772d7c271851f04d20a9436b8f1f063a18441018175191e08e490d8e991c920fdc3938687000302fc00080ba8ea3017c0318013034a0a048b1875115762c7c58d8adf15de09cc8e98e188ea3018c0d28fc70502458c0098751167e30365a9865584da19523a8cfc70502458c139925717f1069602f8013034a2aec58f8b1b15be2c741368f3d1e5a38620d2c0131f8e1d445be8cc51832045c663826d03491d463a88fc7002609b415286d70db23c7c7908c0d16f62de490d909116e2) (ReplayFast.packedGroup 6 0x18b631683b10a6d0d7e3298763182d062612882531e7103ae02f806301760a04314801316322aec59f8b7b051203ac0c4801306be2f3c3fc435f80262d245bb835f18db0da475d4c63853e457c36c86931e42458479e8c6c979f35641a14b1b81e6065a58cc06300be02ec5fc828104ce2c649088c68963345a47e38ea10512287611c8b1a8ff30424750475181e6057a087c22b021d16c61ea834d179e0d2a0f0c0f302ad0696248928281772fe402f8063002606945af826d03c202ec93990a3242902ee0f0826d05121d4432182a50dae1b6434991610176287411c85b11ab22e940e28c630feb34cc79592228b6308e41368289054a1b64349916110ca02ec36d866b0dae1aec71585b08ea30a240f0826d0ea20f5c05d86930db20a7c1158bb104da0a2434986d9053e08e48b48c8e83c309b40f0927315de2c74349869b0db21d741ba87f50c8e156c58c47f5a2d24a4a1bacb1d1e7a2c6a0f0c28904da0a9436c81e10d26458463641a5834a4c220c4c0130c522dec0758b4904061fe43fa826d054a1b643498dc71ca638c40c4805500a6029482a806f1f81069602f8bf904da018c00981a51ab248446528acf04564b6436c81e10d262c7432f8374994b32945fc81a52422017c6ac826d00c6004c15286d90d26197c710837587d2182c1ec8f371e7e157c14e8f4302ba49c40aa80df0d7e2ee47db831706ea434a710c26d24220a9436c8d590fc238820f0c60503c1388636b8d3303c22f340e292230c663d520f0c6d91e421a4c0f086d6994b018c8b18bf9034a48441368c69854a1b6475087e1845644845e641a580be182c14e8f4317f2018c7108c690fc2329485182a70db21a4c0d2865f160d329663487e1163a1af45838ca50b3a16ec58d8f31847236ce2b48746994b182c14e8f4323de0894111812504be074c7a2819909d644c2634c60b053a3d0c1f4826d05120a9436b86d90d761a4c32f8c6909da3cfc1ec81830c8a157c79b81a50b6232946538633194208e42158f3098d309b414482a50dae1aec36c829d0c16063c2d8808b0b7618cc6d98c691a66488c86486cc9c432fe402f806322d23fac7108b1a9fd745a48b182891f8f09b41528ea118d21b62609c013167e09cc8b0869b0eba156c79e8c130c8e30527acc43509dd39861398e609eab39dc9348e9e9e6343b483c8e9a834b3cfc27691630b1232840d24e619eb2197a715c29d0c163d0c73083d71c56189a768c5a70bd13b16034831a98c7169c1d38c629d8741a405c4e6189ae13a48f44e2b8abe32fa2d8c18f011616c23a8c29d0c163d0c3a88f649b6709340e192c4802f005c00880929a2b0b3401c4cbf8b3a17a2650c63323c647a22d8d1ef0b620892606c5bb0c812f3e16283688ebf1d7c1324b119e9e41f2431ce2b01511d7e7a481691c4e02248b785110ab2105c0eb8f4f01e6005c004808503251d4626b92a486670f541e9833307211a662b68ca88d2312ec0cb437586ea0f4a30ecf4304ca06547a4855901e6105a30ad26b114116c608584fb0355156e13d91c08a1302040c9405f80be324a1bdc55b06f2075a02fc05f14110cfe14084ed25fa3cfa0edc4e325fa1882084c109167e076c59941098212076c7684109982a08bc5c840f183a60882054c11f05263d42051c817067d01961bd855c80bf017c03181690146019414082530532004c08480d7031a03cc07885b10c9a185427d88830a1236cc30e8fbf0ea202a230acf5102a615122d8c06300ca04240c580f101ae017c0b48253053216c40db8121110647fc065801f078e02aa2d8c0a3092e16c40ae42d78bee0b5a2d8c05f0026018c03282530502028c08480d701e2462424b818b01e606340da8547067e18541d685b08c2b491c05590ab076a0f041e6836505aa0d3219fcb3310322f3492386bd21562ee2084c05f00c6028c03282810c2a1934084819702be14f40c8cdc71c26026c75d41098026094c14091890c9a0a648be825700da064479881090c3a0cfc0aa45098a12465a30ec28f0c9a0a647bc8fbf09f6174c97c8ee503b6218c60b433f81b206d40af80c90a921264248836520fa020419f832f1fd6491a30ad0dd014516c614787fb107222fc45585b1211d1426923837b01550b5e2fe855c8313464c5bd40a996662e448248bcc8147017c031806504a60a0405191891762004c0544109882620e445d85d103b64a6a054d2d5237a2d7a051c05f00c601941408253053205a405180f3231202a47bc81b70246054c7a681088153017c03180650502193c12980a3231202a40c48bb10c9e057424d836925be49fa0c4c18d0502004c0da81530c9e4b545af8ec31d7e3b1411585211825028e03180650502193c05141098c9e004c89740a980262ccc5c88cbf1799028e0af849b06d24b7c75d406580be0a640318169002601940548f410326035c07980f1014645f4271864d031246cc86a8c0d1f8e15649238ca08147018c02f80a91e82019432880a309da466a051c06300be05a40548f410532454c009806300be019432881690152064c07880d7014646cc0798299248e3f1c0848f510e9e2f3a084c0f301ae41f48cd40a980ca017c14c806302d2004c054860904ca3d0c08484e323321a6407980f105ae3d242848f79232e15548e4450981e203cc14c81691a290b5e271829902d2)) (q (ReplayFast.packedGroup 6 0x1960ea8064a2831c1c8bc50af87c242bc1f7512f85160a241438ad6a1e309dc0624a6f84ee29ba73ccdbf027639e2877cea51b7e0bd475550ed871e07ea86ed25b0331432663482229dab003c00280829b97118c20b4dc99b920bcc6e54ea79d4e0bd47564ecf9d9e0bd476a42d7839e0b5a715ce2b05a142ee1f08fb09b8309b47d84dbb9b8236ec1798dbca12f09fc3134767a12e1d9a7d2cfa507e142be8578704a1530f8486850a39d2a36fc73c8eb90d523ada84dc3e105163ec2844c3f320fb3eb4153504381ae410a83cc27d032a49440cc506985163e9a098c0490261415612f81cb243d29be13d8a6e805b073c0164fcba0aa3d247e5900aa0ab255c4ad91191251414e27192e2a05f4a24817504980da4282821c0db032940be69c8cd31a7a38bc69b502b84de1b42805c96906a6256a717c04120152b661bc8ad8826304c48784ca19c5e328446a4feb9ef60b3c21b81fc9fd336fc09f8e789f970d4c88c892a9e933d244ab4c118b4a16ac6084fc797e601dc4a54e2b806e38aa7e0c27f2236189a7b9c3e122e11a867a786a09eab0f641a24f4f839a3d3a27bc3ff09ed3d3e13081cf24413cb606b8f2c9e930d4c4b24f4581ea00e256cc1cd0155235e8ca88d6871b2b648b08900805b15f40164389871a0e2279cc27d24093cb606c81549e5710c42c8443388660b3a078c2970b8603c2792d16711bd39ee8f486409cc3182c0e590429c5f0d741a988d69c5709f401a92069c4310fc23c4def9c4237bc73b4e219c4237040a08db89c43050c09f8e969b8701248fa4d339e8648d41324d159e5a0a9a679c40707f61642660c26f239a039a357d16704de1aba652c28715a52b961ae835715c932861ab89e698d70a3484d4c6983f61544631d2c32281304e36a83f2979f09ac13788f896ef0a1c497439787be0e5a58ec4130812175258cd1951e764b1a588c28b1e4a42923fcc29d0ff106a61eb81a8943b0f5c7db86228d3302c4988865e8d2309ec3498f212326186403686908b2b15b47304493847a3a82235c4390b250dd61ba869916f50dd62b48492826b370c4e889bf04562772087c0170fc1017e143810e80a3017c09b859501120a7402892331d023a8409b8139028239ac50e8ebe80a31654044916f08b20a7402f8137002604d430591691b8639ec0288611050215fc1ba846b106f39dc41b8e6480a316548b48050917f001c679405180be04dc028446b88d622fc10e4a1d885e48c2235c3fd21a611ac08345579e6e155c1e948bf801a041a2bfc4e90afe1882431d247229520e60f281e31c5d20de09d8db88ff3182c7a192c88feb03d40aa47e18ab2075a3b1c0e113b91d7e086823523f2426a352c58703f5077681781dd018d16562ca8c928c2b0a2c32a459580262d7c09a861500c61d7c1b38594823b1a9408e475f80be08dc5fc461597f20a2c13482a50db2324479086bd1e7a4c622cacfe91db904d6009813516bd06be84481030b2a3f849704135826a004c02f8a8b01c201d40d744938ace2da21afc1c51cc104d609b805e81d709a41358a48817709bc30c40a388be3f2a031c28122c5017e50480eb0176018c02f80a309260a6c009886302122fe413681351972143c5bd8bcd23de3d442ce810b0c5904d600988630c1605a414d835f092604241ba86530502099409a861506ce3fa474a413582d2182c14d828104ca46448f790cb1ea215640478b1103ae002404281351e8118561408f3f1e9e15548f6449380263dcc136864316f6477c5e6822b25b21b6434983b30cbe32a2051c05f01d602ec031829b0c16184424986150ca6143c8f790cb01524b347a8859d0216004c084826f01462de459992d90db21a4c7908f4722c21864849825316a612ec5b490ab07aa45ec97540a384de18440b480130c5a2f2c79e875b0cde4a3493a825309ca45ec051462d838a0a1c96c86c7042d187635e8c788c2b4c2435e9312892718448c8829b02d2182c0098b3f107220dc60982750d7a2fb460183b30ca630542878d471c8e139479e856923de432c5c881090c3a1d5c3ad81c504a61b0433790ab03da464c92380df00da3452075c06300be02ec075860b05360dd4044851122de18548c4849304a622fc8b191b48c2b004c031805f017603ac305829b06ea18541408c908c2b0a6c0b4860b0ebd124e08f91e901e605521bacf43050222f21afc8bf1e920626140826481d74c2402f80bb0f8e1af41f4860b2336185443f806300be02ec3088bf904de004c044916f01d6062412991890ff103ae044916f22d216cc0758c69050e205c40c91ec83130a6c0b4860b04ca3d3c2ac91ec81d703cc249815e817702ec50440bd80d216c205dc01316be03ac03180bb0502099c128825300be004c05e8647031235640848bf924220a8c36c8f2106ea0d7c5e68f55038a0a8c36b859d0fe90d7e009810924220a8c36c8f211981062685d916d044603645fc8647031222fc58e8cc321ae0a2411c82a518c61b64650869301e6197c0cb8f45195106260c486d91f1e287415341898d263c848b091931e7a18640368c6b117612ec0cb80f3194102f6075806301760a04133805f0ca606246ac835f24220a9436c86931e421f843b191ef1d3e39dc031828104ce017c06180ad031e392405e82130c5a3a4a3b1c2810bee194a1afc28106bd) (ReplayFast.packedGroup 6 0xbfc6b6853d88ee35d2250c4510941113621d82e705de11341ce849b0e1a11de304860b08ed126e17083d1078a0d1c816834488ef18042a0864a889b10ec17782e104ae098423b84a5089a3d4c876843b05c20bbc23b84a5089a40b417383d1078a0d142a0870c889b0b841e883c5089a41741a3853d069911de21d82e1078a0f3c23b905f1f6911de12b82610d491136131825722c910ee21d82e705de0b8412b826123822b4c82f443b85ce0bbc170830520be0e7424d83058ba233641798cd686073f4c66d82fb1ad90b9e66982e7089a0bbc181867508ee0c140a5814308763e04690443b81ae10ec6678d1e88ef11dc1ce82e120be126e12b826121d911de2ed860d0c1611dc6918d6888ef17846a54339971201347cc4305856a0b64170860f07a20f2c1e280d71a6e417421d905f238e3dec1ce8175199e028c0ec843d08b60c741bf86a7060a363c1c78d8d0a9e15cc39d8f271ffa343a182d1c7087a10ec18284770936147c19c43059ef60c74170905d02ea1c7c38e87291e4e0c14254852109910c1669d83cb056a035c1e2860f07a210ec05183051d823ff468646a7903e34ac25485210e42126a33ac44d05b20bbc305841b0cea357c347c9871ac61a3c6b54675873a0e3c5f1444d85ce0c0466942e787ea0b9c66e43f581ae10bc68442e785de09066a782e10c1a0974304860b04c2342c1758d27043e04fc10389d707ea361422682e70482176c2ef85a31b06273c21c83a70b21090609f860905c227544e98241076607644e690670ae2360a1fac60d0c161a9a175cf6322560baa170c2e107ea0bbc7c08d4c87eb19d469c8d0319a60b840a9813701ae118c6678435087234f46b883f4978700f437943f59a6a350c68285e3007a2f0c1fa4d719a7e183c305851f0a4214546a04d039a6e19d417080d71a05198e6c18d611b0a33ec2a786629a9b19d469c4d31804a4112681c43b1a0534be21a8d3e9a0734e4667c60f0c1a0ad46e547418a2a14e4672467599a60b840a98d3d05c204dc307860d08860bec33a82b30876471c7ec84611a6a1d0480a8ccf0bc2340c6c84ccfa01a0fd428f8ccf0673183c3048d3f067234ea667c5251a811d061708675238e118417d871d0dde35143818d048ceb333c69b8d43083e009402081370c1a182421c86f30e8219d42ed86e70b220dfc6894ccf9a6e04dc17d80411786333a694c60d0c1634a2667c41d08863fd479990150bb6147c6674d2988c2173a692c2f32021348e22f839f0b9d344e20f830120392f8e20d841d1b1235ec1828d709713183c131825d0c16116c29b81b70a392ca65948b89167208bc5f14d098c1e183415a90869a0710ec3068609071e16442fe8d94999f214c6ad4bc78c12182c2ed864a97871c8c11386f295a743b41ce42e7800a33ec173873090970e3c2c8481f9a4a348469183051a51205601f87188d4f117c35346f3860240fa08dc03f056a183c306860b01ae471c20b841908721bcc40a86a71a2636442f1811a902b183430588148de7183430586f3102b1a9c6c246f38c1a182c1808d690d4f0e7c2ec45d185f60c046ae449b8836148423b42e184c2097410f813707960f3c0ae85d1093610f4244848508a211541d082e110a63652170cda504ba098410f8d351a72098c12e81b90c160b846818d2b04160e5440a8bc709fa2f0a170cfdd0d4e1bcc1708d04902b2b4c56685a315ad1c366ba86a99ad60bd4672449b81ae098412e821f02ba10bc2e8860f0c1a0f2c1e791c7082e0ad41d0870d0bfe180424d884b1a5e34c46ba881505ea34246a58d67072a1aa240accd5199e08241ca88148e1b05741e583cf056a0e84130825d043e1c344258d2f103e34c66718d7305ea35a240fc60b103e08241098d069a5f334469182f51a411c3615a826104ba087c09b82ef09321c344298d3107960f3c15a83a10c163654104881f904a20542d1881e90a71824305864a8e1b347c6838d4d0e1a355a425c3cb079e0ad41d0826104ba087c305880b1096214c2d58d571a5e081c68945d18c1a182c22985f90ba1473e6ad85e11b29473622d8d40a39317dc6c351c78c1e183406b82b30876105a8e0cd6f1ac20bd466e4987883e10746b3496386aa13047bb44c7a382261c2638962a38313142618966a37b107c1798ff4888b111423d42e1808a0e5417051b58be23fba331c1e70cc511f61ea847d072104662228118a34f0a2c8d3424585120a9412281ac9ed313f47d34f2f84f2130c7bb4e838c163da273dc2931cf5398e36f86d507dd36d611992d88cf300940a584430cf23cca613c27d1e5e434c28b40cf83d238ca018c031019d2556613895506a6258a613c35d06ae309a09cce631b5a374409c8db49cc73a0c0a2813f1cc53a0e736813b1d053e961f08fa4929b0d6c1b0894c8df30dbc05886f8a36709f40779206a3630fac7af9034a34f09bc8c08f730e0e1c44790867101ce177c15150b784de130c85b92c6a343160c84b45298a5219b4385519b89c245c2060c643035245bc26a80c0a31b1384322861ea2f708e484451718c9206a28b4c26904722c428b1c4d520d9162627385890c4d1aae13486aa8df343342b886f8a2bf09cc0614ea785223dca751cea706020bec75151558ce20a9a8a9c29924851a3e29f868e94df09b4537457f850215fa0eac171238d))) (q (q (ReplayFast.packedGroup 6 0x40b4674802b22a20c741e7853f1a91011616f860f0c16050402284510a2a14d46a44045828234dc160831f06420114170805b205a14c4677405b9a6e0b0418f8d3e808b011424d83cf1afe016c307826304ba182c28a851908ba06da02dc2e10ec2347402d82bf8286334a0a0cd41008a126c69b82d902820b6c17382bf079e35fc292831318650f3e30786091eb10b6e022849b1a6e050416d8d3705c240b416082dd864233a2160c04509360b6417382c085b7011424d8d370282151a160c31318490506217860f0c1205042778d3f057f0c7c2918c54828310bc173860f0c1a035c28f82bf063e0c8469f82e1205a050215fcc55184a215c241841680b734dc022849b055a0b9c170860f0c1a182430580d719ea00bc02d8423057e10bc160831f13ce28043cd8797140637dc20b86e5087a121c2288453090627fc4fe8523097a363c2cf871285830afc217805b084633d4017804509360b9c17080d705b60b741bf82c10dda19ec8108cda85bb183430485ff0b210b6e307860d078a18241e783911af60b6c1c082dd14321e7c26084170906285215fc05b19ea00bc022849b05ce0b841e28609079e0afc21c83910896110c21d8d7b070228644fc84c11f5110ee8228f570875112e6bb8d83063e0e044fc42bf80b6108c67a802f008a126c15682e705c2183c30686090c16035c15f844b1aee0c7c500879b0f2e280c6fb89fd097a105c3728523087a3c9c6c087131fb211646938d850b523fca225c2bf00b6011424d82e105be0c7c29389fc85bf011469d42bf80b6108c25d8cf5005e0114173860d0c12147c15f844308f23ea438f837f07021b9c2a690451af617f42c842bf80b6011424d82d905ce0b846bb831f0626279a02dccf5008a126c173860f0c1a182402d8d79086a13bc28f82bf1aee110c7d4837f070235ec2c885fd1af9016e67a804509360b9c170844b09fa15cc02d82df070227ac3cf8d3f05c2183c306860901ae40b421a8ceb082e120c277405b85c20c844fc838100b6360a2b9c0450936112c27e8cf505c215cc19089f90702350a2b9ccf5008a112c27e846705b20b9c17082df07020c4c4f544fd8c1a182421c85910bb617f42ff8d871e22362c170902d19dd112e67a804509360b9c1e283cf072210e422582e105ce15cc27e8a0d075e27a22b9c3a313d113f617084fd140e182c2d18a1089fb351430590071a79112e1bf860f0c12110c7d4851f09de34fa21dc4430a4e3cca16fc2e11b1240b467642dd94021e6c4fc84170ace121c4ff42db8c1227ac4fa856713e618046be42bf8a7635f20a0c53b19dd016e6a982e10f36183c306825d04c2035c217841708ae114c1108d2d1b2208244e54045808a0504173805b05b633946ad8443202a1c7437782be85b7016c21d9260857f0b746b5405b8282011415f843b05ce0b6c2ed85f71ad2016c7178ce285b71074304860b0c96147c944844308f21c743778d3705ba334a02dcd570296338a022c2bf087636148e482bf087636146b0860d0c160b7c1fd85cf0726342c66e804505ce0094944805b0ce61bbc16d42df857e10ec6c281411a9e35842af82e10c1e183412b83c504c20f3c06b81fb072233ec08381e7070200344dd841719ba118409f8d26828313f43058141083e106c347414185be1c7c38e87230dce1bbc11381411ace338416ec44305b9050615f82e70282112c67c8cd708eb0104819444b88720b9c3068609089616441bf82c11a2600bc666444b8bfa17cc6ca42df88860b9c3068609089610e40a0847908f6147c2ed88530b220dfc6b58d01005e0b04376867b19ca010437941418872110c15f82e70c1a18240a08d571a9633dc2f9802f0b220dfc16086e50dde11d46948d070726011416f44759a3e050c66a41418296050466884390c1a182467185f30b220e9c694444b85ce354c225814b19c1112e23c847b0a3e176c4298d92857f13f469b82bf08764a2428f844b05ce3ccc38e86ef0e06341c1738cd30a3e010433c42bf85ce183c30584751a921a9415f8d650cea261c9778572857f1a94353847508760d4417382e10cc6182c304928913e246f44fb89f513de1c7c1f086e71f4e090c4b182be8d4b1a9c23a843b05ce0b846c08d4f0b3a09741308cdd0d4a349c110813f1f851a9e6a483b510a515ce69085731a951a96307860b25dd15ce023871888eb352427e843b08ea0fec42986750bb6261c2b986a505ce0b8494483b513e11a962908d3e8ae710ec173860f0c1213bc18e92891fea1c7c37382bf99a60afc69b44fd887634f223ac43b08ea13f42b98d870ceb17f442945738ae6198e2ce85d1978e473a2b9c43b05b240ba27ec2e101ae18343078417001a041c12b84a184c207ea23ac43b086a11d469f85211a7911d621d843909fa10d420c844b05ce12846bf8d631b1211d438f86e71a4a33f2250c43b0872128427ec5db10a6361c2ee8d92894310e420c859d08760b9c25086631a9d1286254844b055a11d438e86ef0e061284389854f1a21128646183b5109910ee188857305c210bc25082e704c60974305843b1f3e06e493b89f713e213f44d4457385c210bc2508d40889b30e427e8c32887715046a442e785de10ec2268f7b05ce15cc23b86a88ae715cc17c82f51abd15ce66d82f119ad0b9e177844d1ef60b9c21d8cd91aba) (ReplayFast.packedGroup 6 0x13bc441836707da00743298eef1c3e3bf4192886a8e430a0420784090a2e1c7c00d800d010a222427d8f41110612ec294471f89fa1bb495145298a520fca38ec02b03291c667778ef705e63bea386d10322011c0e13f90da8deb0c148e046ef86ce1bb61ec84b08dcf474438346c9803a232a354c84120d2232a353c02b04c6095c0ca46a584de3ef2350c88906c21df233ad1090cbd19ce4aa835512990fb61da852106d212c40c7808b0cea0f7c33c83ed05ba0f6427e43ed87da1c1c34986630eee209c136801d0e36458442887b30ce62112331c2b50566198c6f082f30d1f0bec6ec467b850e3eca33cc6010bf245ba33ac3ad10f519ce32180628cc70ad41598ee7067a3bca325c6f50e1511c614d84708ba33eb415145a9a20e1f32290c52109f9167e14482a481c7018c071457387ca0ad415c914e8a7b08cc1534527853a06fa292c7e7232a1ea2290c01500360fa414e8cb9225113f600e88908963182c95544a18502138c310449b8502426216cc3d905b10e1632f90a70709110e2218ecf1b9d121e2ce906a88f708e415344718a1e06f2237c4e32331112e0e58f5c8887372417d83011d9510ee328805088470a2c7b944138e0e3c8486643f5846e0a9a1e7c35707e10b9e96c82a30516209216cc2b7056643ea083c65f100d007600e82b505b2041c17f82f11b79041e08382e6867b0c046ee42e7803a0ad415990ee85b30acc0838ea5003a220c1ae877c820f0b6408388a105660ae41e782e710ca0f541c842e7820e0cf445d83f51e7a0b9a1fac1070eb619bc94e8786879f041c19e86110802104c2c981d905cd0f2e13e90c4867b0b6408383b31141041e16c835105660cf41f987070e221a4c79086712532464c81a914500da157c25d92e10f06441c3e081070f3e46cc3f781e7054e20ca083c35105b20cf41f987070d26464c0368f21228a12ec15990350abe4b843c1801d026e015c00686930f06441c3e08f21228a12ec81a9299080249743f7810703ce07a46d5433d803a0bbc1b242db81a6035435942d986a2220c1f987070d7a1fac790914509761a4c3be910724ba1ef2161c789221e1f2a00ec883003a212416d83cb067a0b0c15987070d263c8416c9193206a4514036855f09764b8443b43cb85860f2c38386931e42464c19291448797007416d8848867b00741f982c310921c1c16c83f4865301dc19442c385860ed442442c3803a0acc75282c3003a220c42491930d261c1c16dc3f107be0eac43d42c38efa01b444182c3067a01dc16d433d803a18442078401097614fc8a284ef0c961d6c19e860b0daa0fc41ee8f3685b7007444182db07960f5444683f304f61c1c790909310ed0f2e00e888305b6212430883b107b50b6e15b82b3069a21a416d833998261d6a16dc27b05660ae481a90930abe0e4442c42c385663aa200ec84905b609ec00e83b507960d4416188bb1efa0ce21e5c2df003a0ce41d888a0867300741d586110802104c1bf859111761d1438382b30ace359c19c401d803a0b7c38383ab064100761e587070e8a0f3c19083a900390f2e1a882b30d263c848c9914500da12ec1a483f504f6424c1da886885b7212416d835107960b0c1e787071e4245141598693232601b425d834907eb0ec442c43cf86420e8c43b42c3914221941ea82c287970b6c42482d90e0e1d141da801d86fe184420084130b2222341a8801d05860f141d583398ace1af41a882b5002a003415983210ff622ac18984670bca16742d185a703fa230440c9063052e3e42190c2e107dd007600e8015001a006c430917907562172175c28b05450b9e3c380130ff50b861ef887a85bf09ec3498f210646464a16ec85706aa222216dc321063e2a7216cc6931e424a641c0903485870adc159911f068e0b0625d806d15390afe1c082c2848312b425881bc82830fec20284f282370e0480881e71edd016e7518dba809b3ac40a38e94808b01145118cbd08e23112022c045144211b44f7404588de11cc621402b809a0ed4015804d008a0b8482f83d104ae0f2c1e2860900b60b14350405b80564524026c25700560e741c782e10942417a022c02b07560e9c1ce402b823600ac0268463210a3e02015cd37005601141738cd302360fd469e85271a621b9c38f8140808b34fc022802b05c240b416e8d36808b34dc08d83f51a7a334c012811b00560d4424d82e7083e1b2437686e70cf61c7c120805b079e011428f8e2080b7090402d8cd28483046c1fa8cd301ae34f469f8143086a333c68e4045856a183c30680d7086a473420b402b808a00ac1208cdd07ea3362120c02b1a7601141208d6f008a14f2120c02b1a760fd4185824080570afc69d802b008a3364307860b19be116c3a0402b8056046e0228d388233050c01f811880570afc69d802b08360c2c19c830b08ce0b9c170825d04c235440a582c105d6087c6878d2b1392082c08d42c188c6117c69588151b1d0afe69d802b0836119c1738521087e34dc669928908f21c8c1138bc31a0905068a38d1c8057011469c83f51a7a0ad4307860d0c16035c015845b082e145421a85391b1500ae06b802b014634bc66740a3857e3472015c02b1a6d016e5e18d0c805700ac20f82b505ce183c1e883cb078a035c6a08d3f087e10d423d8f330146147c2e8402b85ce0b8438f86e71a7e)) (q (ReplayFast.packedGroup 6 0x27c0c283f08f4f004c4a94085837a4b342f0400f801e0014042479f85122c623c6c17122c51e161ae83f28f0710ac7b547258b8e1704072464b84de48fa193c64b064d0e161f28638831b02c41c24187830e063413246f388a6156407242078416081c73f44459ca20824721441f80a21e12203c623077e18f47a1821c807f107c01f81430de61c942224405880a072c20383fb07d9055e22c8f65095a055a3a7c04b1c951d16256845b01c91d0e1a48fe11ccd017694c805d23251cee2a885ef0ba903062ea8e610b9d003600680c08e6b003473d46f5801a3ce2377c00d1f811bb600687348dcf00344314663801a34ca32dc00d1439183e00691ec8bc3003492345a9801a3a0a2c9c00d245115ce00690468963003492541c9801a072223bc00d23d1119e00690d6885b00348bf421d801a087220bc00d2261100600690d487db00348d543d1801a465a19dc00d23490c16006911c8607003489242e7801a446a130c00d0e9d09760068fde83d300347db4157801a196a072c00d082d007e006801e81470984305825d085a07a46a485f707a2039417380a308ce00ac0ab83031fa60cec18243d1843e45620f4c42d1a3a352421682e704c209741108d451a6a00ac23381570146178410489d30bfa11da072c42d05ce119c015815b05ce10b405189ef0c160b9c21680a313ee18244fa8d490056095c12e826107c20fbc38287071e3e3c84072859d0442272488c908f13e627b42fe83a503f215ca072c60b05ce10b405189f707c20fbc3828f1f03d2098c12e8ea70c5603944d443c587c21bb20f4c2e708ce10b4015815b0116028c6a482630c1a095c304826103ee26dc0f485fd0b2610c40ca8997096201b41e2835113de1a0446a43c585ce119c216802b02b6028c130825703ee26dc0f48d490bfa18243068593086210041e883c5068a34ec65089ee86770fb46a4802b04ae1824305826110a6100429f81f903d2270c4e28991137e12c41f0833b21fa26e2216cd490bae0b9c2338d491f024a242d4860f251200ac13082570bfa07e4131836906ca14fc0ca842d0dea0cec25881e9132110b6015826104ae10b2307c30313d116a617384670056057a096d04d044604b22b9c9b7219a27aa23bc02b04c2095c0fc81e9136510b60fc81e9136d0b9e69e8d490c1e183430482e70a4a11dc3008853034a00ac69a8d1703d2334c69d8145085906960068f2d034910b64db82ff05f234dc2168d3885cf00ac12b826103f217ec17345258bf64c1a0f4c02b03d2346468d81e719e107a667f81e503d233da290c429081112c60158d1719d205ec69f444d989a2d3c35e8c3e881314ec27844018c1a182421b884a87db00ac131825703261d0c3734321889a2b9a173c02b0c1a095c304826103ee4c1a170c3611f610b760068199032a01847c442c384be09540fb40f1801a03c48f642b9844a18cc2fb8650856f0f7c08342b58dbe1b548bc42a1847a0a9a083c26d1f79005613482a0801b220c0068783002a0ad41d988c6803b09b400dc28b1f790056418801d04da00343c1873b0e0a1c4478f8671002a232c3a290a91c320a542ce906b1005005600683a710f6182400683d71e6e0f7441887830e761c1478f85db0f360052006c00d0036041c44182b590620ace8c087110ce20a2c08b4107910622dc00e88cb002a16a438387110d2619c4083401591060054071cf6122f1006e006888310620ad415c83ad07ce0e842ce873b0e0a1c1c78f8693215200563c6883104da031488382b701c500364418831001a10242008521011212c41f6865307b20b7400a83ab0ae612741b583f30cc61c44405884f0ce214f200ac88307da00340c785210112194c00a801b0dde024c15982e105850ace15a82b306260eda161c88307da0c84384866b0e0e1a4c00691ef163a167429080890ca612c41ec883108121004233849f238a02a41618525047217aa083c831020e09b413f858303f607f40e5882505ce0a1c11887a701de4b1c3e7479b8b4643423cbc36121111cee39d83ee8f17192493646c985160f8435246a181da414c32840e38d92038c3e7865100c50ade03682b705661484364911301c516a61f783f30b521a823c4d1811f5a0baa3c3c36107e51e0e441800d0a42022425883ed07ae194a3bec6010c991de67b091808b7f16fc87c42eb84da0baa3bbc3e121851dd61b0876d85223da21e7c3e1079d1d16465908b104516a61f085a88e83052c0a38dae8e770f8444b472185ea3bda38fc17b1d651c761f0910e8ddb19a430c46e784c61c72354ce791ccd090e015819281c721bc03b878c801b220c27d800d0d5241a427d80e3001a1aa4376882907c23e9c1f882430dcd1bb683487748d531df4071835710ad003600685a98a42225a27ec3e10c550b660708dfc820f041c45440e3801a13f416c853901c513f6006852109fa13ec2d442f39bb60bcc6ef45a9803a1aa227ec00d06a20b6427e400da546003437684fc801b220c16e800c89df13bc2d48f070bbe3b822d4c5dd0bc63b92277cee31e161784782400d801a4a8c44183f30e0e1a4c25884ef07b200742d4878a89df0fcc383869309de1c7c88391950ef11c7e3db826d22c21db2277c7af232a20a2179c2f31bd1103e09f8730864b0e0471f400d881e4a8c200800d0566006c38f80850e42) (ReplayFast.packedGroup 6 0x1e7406b813d026e102c20191d5094503363f3879c81070064128800b01b21e7406b813d1022037411e8237045a1fec3ff401981ae03740fb800b0f3a006440687e68033035c06d80d90f3a04f440880190a76065429a85410a3e002c208840b0806033420a85f50bf612543248083046e102474a8e9d1cca3a6c73b8e9f0842038422484a90a9e1dac3d8906f0e260d4c39390228107006440886490452002a00cc811001603643ce80d7027a04dc205840301ba127c3f385f50bf608dc11881f9044a1f8a005c7730016202c162883f0016006440880d90f3a035c09e80db082a1f942928083032a094409d883d102a08ec4018e6e827703643ce80d7027a204406e85f504422062041c2c1107d0066162881101b21e7406b813d026e102c20180db0326065c128853b0c9e127c40285f504262022005c79d001600643d680830ee601d409d481ba092065a40cc22d0fcd19761ec865c902320443ce48038f3a0364401479d9e5a1e7240bc5b923dd205641e85690fc9204606b80d91b511c36880870d1df60c046f2480d846e08f43ff480581b203748fd480186c23cba3fbc0f323311fc68b0910715091fbe8b08c748fd70f6431347e981f61bb22dac45d036a406a23ac2f508e90cde2da81d304450cae16982d5066e0cac1c383d28fb30134733471f8e3e38223eac14b20f518b6134862c8d7f09a435f47cd851a49ea0c3c02b030d1e6e1f0879a857f00bc15f433d82962f0a17ec2fd06791ef60159062878719141e146f381ba1bca2c4c29b0f79109e1ec85888063109c01847c9885646d2258c25b09611f1626c91e283bb09dc0ee411581a20452216d08108591d7e146875e87db0a4c1f6462d845618b235fc2870d7d054630581508f7f10cc71547b984b2415202fc26900bd068e14681a28963098c25841c98c8e07223dac3e51f461e3439247ab87ca1c9431e47a58c8a49b23ccc361141517462e883ee831318240c4479385360992399c26d213511be13680b1241d107e140846e858b182416282811e860a1420f82c50502036c06b829910fe1e4c3e68799033612ec27687a50f561ed439986550fb11ed632a886c8f57195443347a590861f5441d873387c21cca3d0c26d241d1e6616287eb25f51e4e162828109c6410a3c7c26905c1107e162828110290b160058019010620b43c9878f07b20b1400987c50fee107c270861f00ea1e648cd88b90472380a3ccc55f0fee22741af87bf102d0b1641687930f1e0f643cc835106c20d74442884724da138413f861f06921fa42af82c510e61efc1af880c8f331e643c980d901ae3cb43f74799905a09ac38d909b0116063c44947938f2620b23cac3e122151e4e3cc860910fe1e547a1826704fe1e4c32187a5054a1b6436f86930daa1e1c3d047a581b20374143916d0fe2476c3d547a1a20e1f223ccc645105a1e4e449828b0f251e56142882d0f273c5c3dc479184e64582116c22d0fca08c43f1478f9e5a182406c80db01ae1ed46f98dfd02761e843ca878f0f320d5c38d808b0f4a094413f81b70f261e440f1881a8f4b3d0c40a82850f421e543c787a504d642ea3f8c837103a08ac3ff47ed86b22ba493345338a6606ea3e6c36111091e061ef86a487f315bc2b183f88b3309ec151c231054508a611487f70b321efc13687e3050e0a9436f86d5074a45e43f845998fee08a43ff87bf0fc614f436c86df1e421b548bc83a7103108a613687810fda16643fb88010ffe039c3ad875d234e1b54338880522f236d43f882290fc516663c08599109622f22ccc7ed080610542cc884104721f3411c826d114a3cf485e875b05160a1c36a88a7102245e411488988f9b02c471a478184da03644268781114a200432f86930db21c1c8bc88b110920a8c115902510411e063c087bf0fc60a1c13682a50dbe1b548bc83ad0fe11efe06c80dd22d91e0635e80d90f0244841158707102240948bc88988f031af413680d901ba1e0496c916d10211e0635e826d01b2037406b86d90d2645b43c08811220e1f343df484d917a1fdc425c6bd113921261458287119208a441048458b2a1a4c1239076908323143ff86bd114520de11c82330fc520ce39c8cc08f6b01d403b87b490630a2485b48298be607f2413c36f0319202e13e880a82ef1b5c36c86cd0d2605dc878482584de477430b48239ebe45e2261c4c30f5508a614a80d901ba08a240fc3d92319206e14491be90331fc4458856901cd2056305829d1e851d2e8f7853522dd1116151874b0bd5084e06c8207902a081c2228e48840f084c1038e76902b3a7c1038e509017037406b81f6900f18c429183f089872084261881a8fdf36a43c7413b81b2035c7008d99027637f23f6c7ed118a20042b688a48fdb1fbc3f685670ffd200e73e813b1b891fee2fa82208813104420180d901ae04f42048e988fdf15a42b888a28fd713b414090428fcf036406b88368f9f08ac15347cd8d223f123e5c1c50d850bc617887cb1c760bfc71b47cb85ea0be471c42f19b42367c1788da2845b08b411b88088c7f19447b243c3899e0f0c31f83bf07923d9412a84b88787094412d8f65078612e23e0c4771f390e162e3838486bf08ac1af47bd8a1e19023dbc94f0f670d741ad8970898f0d8454644c1898e23b447a84c111f11ebe0de8417036d1ea60078d9c830b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12ec13782a50db23c8436f86d50e5633042af827d21821a4c8c9806d034201bc36e86ad0dae108428f8605213a20cc0e180df0d9a12ac26487270cae1eac5d78a07013608c481b472b8a02321c8b38c7707621e146174501a47a072227fc54f0a0213fc39590228cd325b43348bf70fc6194c3d888050512200a402cab906b22c52401c26f054a1ffe36c8f210c1d1fee5a8835918c91ec613e87fb0f621b643498f21232602ec03684bb21b91fee13e860b053a45bc04484590182097c61347e397ee1f8c5fb87f305122ae435e83b316091fce4b6826f054a1b7c36a878719091f9e08a82168fc71f8c58982af162e1f94143844b15991f96137864b054a12ec93747e39f1e0a2436c864b097649722f0c5e107e11f7687483d28fab1f541f846cf953e169452e46b18d621b3a3edc14b1b6d1f56383869325391f4e03b807514fd1f4603b87b48c1b18347ca47c3815600623e0c0fd003d1cae39586ce8f77084c8b743f984fa066208bc11707f1017608b805c8ccb045c3324115822e0452001c11700051b3e08b86ce8dd7045c3754661822e198232cc1170cb11a9e14c84e504fa05a4840906522761a9c04080e1250a02123dacf0f2325196e214865a8f633e3c8158b168f5b05a414c860b07d245dc2c4850f1c4e09947a88559043617523d5d09b19151e9e84d8cba8f3f0a2458b477b8512058c8d191828ee71c1c388912122a91dc60e28c6a8edf0d5c62846fb86724242334cc850dfe2a22060d13b0181075e86980cb002e075a307cc871e7a2d722fdc3f107c2322a2f0cf470e0d16be1b08c8486fb00241be41ff84fe12ec30d81fe8b370d6c917445f81de413a222c28b1e3a430a200c47308890676031819d1e7d0ef6334909286e32a94383432981c206f2193c2890d490c8e13d909a85630a247de41ff83fe037c0bf42af880240aa156c2cd25c10aae322849a837f117c2d74117837e222c08b888105620abc15587ad20a10aae08b832711020ef4447882f04f6166c43a82ab101e36d411982870db21b7c85c88251e263c8436a84bb0abe01b41f98351064621549708f9305960c5c1738370822f045c41785e1055a0ef419388810ef61bf419483610116215438d8f3f0f750ab6156882e8bc320bc08b85e1064e221c42a8645197212843ed879f0f75178608b8327103e221a08bc82f055a20bc44083df022e21d41d3887885570c9c2e5837110e9045e2af82ab05621dcc1c186fb0dee19c4383853d077a22041ef8327022e0a242f087870c1e32e444345e1864e0a743b892b70edd0c9e3d38894837f1e9c0df8894855b09b444082b1055e1eac82841bf875a06fa103c2031ab2081a0dfc8810f621ed42ce8327037e0ab441a432791020ab440941bf84da06fc96c822b11021ed42ce82ad077a17842ed87a7110222cc3f986430bf645ac04c83d9097622b4193885a8bc31ec40df888104f617841ef8835248a204a3dac88105620abc8b78643111e18141de90508f630ef40c1888f0bc3181444082b1055e41421dec7b1110106fe36f86d50db21a4c44083b3037e223c8bc86430a4e022414e860b0bb61e9c44d865f0fe617ec2c1916b04fe0f640fe84ad080e03f42f041bf8dbe1b5436b888105620abc30283bd07be06fc44387870ef51ec61ef88788f5b181444747ab84963ef2219c28100c60b3c21984370c411e9e44082b1055e181c1f090508f3b0f5c041861e8bc3178442d45af85da012c0c7455d8b76439c1e3855d0e7e16bc285850701b646b400f455d83a644d204cc609013245ac13f858307820efc26d84cf080e04ec12c855d0c72142c06d477385620632320c2970b8619023b5c377249116560e2822f0b291d1614085c705ce035c27480fd240d0f0e28383c28e6b172c2c447258ca601420abc63302ad0c9e15582af06aa0c9c8c741bf8c8e0a740df8878874708e43cb43858a160e121b8c3e506e20a748f780cb07420e8c29b47138b12194a37ec29d1f7d1bbe4118f3c872f143c05442ad85620ab41cb86fd22f11b9e18b801e8cb749c424e460f8fa61f7495887d08bf722d43f98099115d0d6679e82391a290ca61ac8328831b15b40c645f5839644f2194c2ab055e0ca493345e1a32a1f0a2cdc2ab0562159c7e791668aaf03cc248815e8a4b093c8004521843a032a261c013128504fe7708de9027e3a3223bc4771de20bd477c447786020bec7744467879e10b67b08790883b05a407090f525f9105614690e486eb0dd45bc8ca70ae2330a208c41d0fa9102e0da80610b3510261448fb0880b09ac84d44038f4e2d22200c6df0daa1b5c78f828b07c2201c32543ed86c2442a1e8c4530bea1272005c00b0f550cee00587b4860b002c3e0430380161d12173c00b0e49055e005815685bb002c20242c580160b72078c00b01e10036005800c8583002c39a426180161bba11dc00b0dcd08b600585568453002c32d42218016183a10ec00b0bc1072600581c88427002c23b41f98016119a0f4c00b085904ee005821c8273002c20040e580160fb2070c00b07a10376005833a81b7002c18240d980160c0a06bc00b05cd033600582608107002c0f4401f8016039200cc01f0017036406e916d01ae1e7406c813d08220064066808304fe204413e852101b604e40058231047a207424a84c281b70334041881101b2) (ReplayFast.packedGroup 6 0x171c3f0872b00120b447f182fd033610a6217849c88333b4c6e682fb05ea3b647d08ecc81d32ca40744161804206d415c40e99c661e5c61e80b1169500a61b487b3075a014c37e85b507e61c4433887070d261c1435d808b053a0a041f38175117e0b447f180551ab211346d282fd05e21294938849d085210bc09b84191cce066c0148161054e03a40f1869d10c6215c7938233051206b40d38449207516d61cf883a889b2ca4153405580422d3415c825f0b6a0662029c7b306d20e4c32984f91e02396c398844d07e61c143838f1f0d263b7471f8de50bbe079c052805500a609bc42d80b9018a159c344806f0ffa1962226c73308991cc61b486531cb60e4c37e8fb9011221347bf8ef71d16113c76e8e3f1bca1cc4594486785aa3c32432c6430a4d1ece3d983611865218e55f8e2916ad218679f8f291ea9217649b853d1315006e27c885b04da21744308b8707c2006a430d1a70ace11341ae8f0090bb2e143648b8290b72dbc5b691a716d500ce0198fe290af499c55a48538cbe25f2421c7331086214c42b83f307de0d5c1dc818d18e521663c8915f01622faa42bc7070d26210c32f88528bbf3c0476e8e3f03ce2e0c5c385df21511cc602b8730906720cc42b865f170614f459b485784de3e3c84990cd157d20ce4198caf0a7a2efa419c0e71f1e20cc585485589c645c2429cb591c522b0a428cbdf16721af45f2484f98162d1435e8c22909b022429b86fc909710dc17e48498cbe244a423c94112fa14f449748459dc60a9c2b8470f9e023b747458f031c7e1c3c6f2484398c2302c7148b0e900b201403f8018908325c41aa895c907f04e4901801e8f27182c0b48792907b15046f7483ba3de14dc0c744b389663b1241bc2fd13b120d612f840b033120ce79e826f0ace36d459747618ec23e42417c199032e03f407d801f04ba3efc1bb90fe8ae320bc5a08c1f0ae2301a417cff71686159c59e482d86c20d5c5f74823853a134c26f82e7001614c48f748219232077c4b9481d9296263c4c691671301206688c8927234e24da40ac4b9003d204e6d4881289b313ac26c801e900b201400c481391c2234c36488de8fb71f6c09f48118b063cfa407cc6318d20ddc1d045cd8396173437a480d86c20d5c62a468f8bfa07ea17ecde105fa1a3c773480b86ba30e2404c3f30f0e0d5c6384807964a2c3c8b38b268a430d5c62d447785321482179c47705e5201612e8fd690070d741ab8c248fff37947778ef705ea2ca21e7c3e1079e0fc41b08c548ff73e0429b8f508fe70e842ce84228f7b327450887bd047a41f23f6cbfd21162e323f1c4e31e8107460e881888f871bb43e147d3983e44645cb47d186ae2fa23decc5b06ae0fca3d8c35718ad1eae11a8c6a8f4f08bc65f45af8b5e320a334ce1d1c360e046fc46578472211488345fb8bf61b62088c11119051076324828109c612842bf85750839183e3de81ba899315fc09d41118cd22fdc4b681110516183a088c66909922fdc088800112da322c3d28cb904ce2a2432b8f148cd3044400084c917ee1e543d382810f4a19a41f081068f4f0a043d28c8a8f2b3cfc20f8439050213847a0803302d21a9c14c9067031245f42aa80e10f8a007a3b7cf61079d13265fb896d0ede314426483f28bf71a4c9334111990625b408885fb181e16bc13687a68bf70444000896d06c22fdc2fd87ab0f2a322a2fdc36105021f441ec806309da19447d591a10e662dd42fd87b08fa30d84399836118ce499c2fdc6930e0e17ea3d8c65f1945044664287d1000225b45fb87b102221e7c64387870e0e1c443498671220e0a9c29e8a5d047208f452391c5133504461b087d3022242823cfc643011245bc2de879e8f632fdc3e8826d02d20004140896d0c121f7c3d884ed0fc61a4c36c82a7054a0a1c6438baf0472472c5ae47e3a14201b47a047df8c8615fc044879f22dd1f466428bf70fa225b23d8c7b118a11f4657c826d05120a9436f86d50f0d1ec690c87ec80071a2c00147ab8e662a823cfc5b304411cae27484d7003d1c9e09083428d9f1b3c55045e784361564967459384e60312264cf6124cd00060008c88895712ec8eb43978a562e6c2f3400180022fdc4b6801316e20d6435e931f196900065fb84ab12da00041cb84c90c1d0e5e1cb84c98516322a1cbc26f054a1b6436f8f470daa09f42fd872706ba132463b411da2420a9a000cbf7095625b41f4800122ee143c2c4811d0c1e0a1c1cb8baf0c82172406c81d50426321c2488a07047a476c54444918922449a1cbc7d321421a4c383876f07e504761f485890a1e45dc305829904de05a43d681bd1c4e09f4045811d1c8e1ffc15382a5050e164c1cb872b06b208dc50f472b96e608f44de411d8ff60d5c3e8400189562fdc0cf87f3050e1cac329916f011206fc0c781b51d023abc7298043089e04740004593978a48241ac859316611cae8f08bae895712ac641466985161e7a255cbf70cd225b4255860f0caf0a2457c460f9e2e2a22255c96d09560a141458289050e2c5c566860f09ba2012307c18f0c1609f48e58dc3240112ae1378cc10c960a942af84bb0db21a4c7908655232601b425586570c1e0ecc13782a50e4e1b7c36a918119451c9e35e8e6307c22dd232bc60f03922d7462886bd0fbe31da264c3b1185d12ae0ba86550c96)) (q (ReplayFast.packedGroup 6 0x157c2c5857b0ae2155414a85cd20d515c6850806d07de0fcc1dc835107060aec1a44555990231f48458bac8817460462d43cf89fe09b415284ff079e0c7420544ff85160a24581440b8dbe1b542059181193a0bc464f414f8752091413680090dfa0ce4958808b09f213fc152833910461b5c36c86dd0dbe1a4c37b8f210d5a1b54850806d034215541f983ef06a20d7404d83b906920aec1c1857122ce2c045da8a0f046604343e685dd029d15c61d58c348aab1aec57b8bad140a04343e68b9b035513fe27c826d1ffe11263498f2124ce315c627916718b10ea6122826d001217d4014912f054a00a436f86d507e61b7c36a835d23020ea461c440b8db23c8436b8f1f10e231fc6408af701ce02ec1f086312152108427f43cf84da0a9436c869324ce149c62d424584da002412283ad081619441e780630892165c2aa87071e42459c64b8571193d165e1368c95193a15c61b0909a879f20341b383cf1ff21b4a205c3ad048a09b4004840b256220341f987070e221a4c338926718ae36d45d0444998fe32041578c7a879f09b422483e105160f3c170870723a23152224cc5b15462eda122c26d001209f412283ad0892194403185550e2219c42b881cb052a43222b8d12f054915563c391811931149e1f08e62889309b400492b108921c4433882a509f30a1c1448ac888930fcc1d587b2848b091422487070d26499c4068c5515da1db462d444984da1124152828b1011112636c869324ce13e2122c24504da002495884490e0e1c44349867124ce149c6da859f158d149e2cf8af2848b09b400485f5048a44bc7d780090bea0914897865509f30f3c62d42458b721bf48f7808b09f613e422487050e0e1aec3499267048a2bb227cc6df0daa112640683f288673cfc2c5857b00a9102e14c816904fa182c37e8793250a0244047821d0fd2142219cc3e7053a191431e80891d7a141c173432f87b20982178c5671981087e3e282e682c3443432f405584420cea004c3ab001224fc1d6800900aa24643db83e702c21f3c4b98821125a1aac4bb82890042143c482416192321b64349865f074e25aa02ac16100120eb410f83a707e61c1c38886930ce2197c850884712fa01b402a81df1301087e4b9897506723cf20b0c00912310156140824f07ce3ee4322805481d30e3c775401b87ca1cd2004c3a700120eb400d880306ba2d1c6168bdd186a1af411c8c370f120a043d2880a80370eb400483e70036138c140803301d20fcc38287071e3e1a4c0b082f10fda0a541278017117e0cbc79f83d9043d0cbe42c8b3a85e3302c32f8b4481d3002400d80330502138c1d683e702c2210c79f83d901d20a541278017117e087e79482f1065e097c12e8049043d0bc6045837b069103a61d6801b001200cc0b088431e7e44541ec828109c60f9c3d182f1065e096c7df808b05d20e84074837b80da1a02197c195033210e4197909485e33cfc3d1911500660a0427183e705e222fc1748f2907420f347aa42f19f7e096c0cc82d180da0fcc87b870682c30a0432285b50f4a3ee421983650ffe3b72019c28105321e5420f87e300663efa00dc3ad0012147c0ba839309f20fcc384866b003615c442881610c9a213c7808e5f07c20d9418e84e51c8237ac78480a5007a02e4344872923620fda0b0c3e707261bf42da82d105e235640b4858920c2155c1738e4706ca0b3c0b042f185e23b1c2a08539107a05748f789e1136a1e9c4e342f19cb2378c71e8ef51db63a2402b913e82c3378c77a82f51dd9006e1f987110ce21c1c7908693075a00241f3801b06ca1394178837b05323efc3fd81610fe6102c22480e722ce15a442d4449970e197c659440b970a197c658416187ce0de40b0437b875a00241f987070d263c84388867100360d94178864d09ca20cc14a824f117e0dec834842309f616742a28223044a41fc12980491fcd0dee27c88071f1e21147188ec703ce2e1a178c4e507ce1bf4168883302d216240ea90610aae0b9a00dc3f30e2219c43838f210d260eb427c800905e219347808edd1c7e079c00d42f190461bf414e82d1106605a428790611ea2151c0a9881a85a3208c1f385cb00422d34112825310690ae6324806282c303a4040847681d347ac0cb4053a2421c1a014c6470a4d00261d383690f660eb401483f30e0e1a4c02980e9001219442198eef1bca1c3417a8ef71f020e7c22a912d0e1d00261b487b3075a00a4029816100c63ee400441618f660eb401483690b6a1bf41f987070d2603a4029828107ce058400480210572102c02a41619e7e13b488a907105fa0e747948035032d00263d983ad00520da41f3829d0b6a1bf41f987070d2603a40298281083205840b480090f2505863d98369117e0b4417e82f124e212742178e6703c62cea074cbdf0cbe2ce2029c65309f215c4780402986d21ecc1d6839300a600a432884331cb63bbc76e8e3f1bca0294017803d01721a2434586830cee409c19e8f011df644548964029875a014c1b487b30b6a00a42198fb91dee379477782f501d100a61b487b3075a014c37e85b505020f9c0148f3f222a41c41bd879302c21554074884b0b2d0dee83991150f660fcc388867106d222fc28b8f2900420bf4226402986d21ecc1d680530dfa16d414083e7005205a43c9816101d200261bd83a10b82) (ReplayFast.packedGroup 6 0x93c8fa8dc3025a03bc7f3400b801200f401886a709ca003c019827d081e1bf414e800b01fa3f9c025829d081e002c3538fb91ab20eac07e84e51b6207f46d4922d13b210dc179403d80661f4401883ad001e002413e803d02d242041718299227603841688f5109c604e41a2812b07c20fc43838f470fa500f601987d1075a002401e83f30e0a3c7c56d8c011d4e07a43f6403d87ce00c400780090c1602248b786fd067208ea018c033127e00c40a7800902d209f456c840b01f61422018c03306b6053c007800903b205d41c9836715b2102c07d8e5b1cce38fc05283ab067a3794777803d1d8600c211dc4b307b60e6c1e9414f806624fc019835b075a003c0a7806307e61c1478f83e7001209f40ec839307560da472d8de51dba38fc01e80a501721a34365823f1d163e0440781cb0fda35641a2414f8066003c1d68009105a0d9c11d814f0a323af477f83ab06420cf41dcc70d1bca3bbc24e84550e4108ee04486fd047622fc7f1816d095a0fe21a2cc0b18421bec611414f87723002007c3450012100435383450802053c0b4800904fa0eb42eb864d083e1f8c27180ef001e41e436982991b3910060a7840088170f9c23b44018ca2002432785830c120d141f38299250a0ea69408476829f0d140b4800907ca053c840858908e2087c4119078829f0eb41a28653001210cc0b486fd029e41e21a2c3a7006624fc1d583ad0752193400483451e7e162c2bd85d7006610041f987051e3e002420c8597081510662008418868b0d141d683a90c9a138c1d580330fa2002419e836517ba00cc00484191b620e7c17e922d08a6128a20cc3f30e0a3c7c82d840b8fda30021d4c033127e0eac1d48009068a0eb4019840107e61c2c33f840f09ca19141f2827d0dfa022c2da880f04be073c26985c70a3620fa200c35d17b90ea61a283ad0bae0024411844907510ee63e883e117d20fc43838693253a2ffa1cec2c900710d6e1b08bfa868b00241d686510ca61bf41ce83ad00660d6c4a2893d06aa0d121adc009075a194432986fd06b60e761d38f3f0b1622fc10f83ab0b6a0da4205435b875a00cc41683458756002432883a706ce4ac46ac86fd220a0f9c019833d117e3f8c2da834501de056c32d8cb6868b12946f7883685c70f945ce42d182d209f4832819520f2151400780fb0c1d066e13e8f34829f0f9426b84e90b520b9c7d14131850e0a2447f40598afa04e2019c00904fa0f9c56c8033074e01640b4829908ee44ec07d8081033613b427583ad08310166019814f001201641ad84e5075a0eac6d881310b3a108c4c6890f12b62384136823d05121002098c00906b600cc2728db107560eb402c83a707ce053c13e82e300c623641dc83a1101e0f041e682591f7e04c4409839d23ae0b441a243b9a0b644bc1d583ad1f020ee42af8cf3200604fc2438cc108e6262a1dccf8103f609647df804b0d3e13bc3ed878913190b8e00483ab01460eb4019835b09ca01641d383e70c9a0f6479f857b0b160b8c1d083cd0772404c7aa8f5b05a30d4416843b98aaa0ee4049839d0ae10b8e1d584e50732141c1718319012615522cbc2950b9915c603f8f5a8aab2b6413e8fbf100a096c79a450789ca007c7c187c5000a14e4433435b80b200cc1d3814f0a0e16741d683ab084619444c0898d1312256c031835b0df6263a283c009075a0eac328905b00c61edc1b48e5b1dba3c0c4b9820b103224e202cc00900660e9c1f3814f04fa4ac46ac80590052208c19c840f075616d46d8880f04be073c269859d05ce03f491681fd027a157c46e88df11a208cc3a344d384fa47bc28587c10329103e0b68e4680b300249588d590dfa00cc1d3814f07260eb445f83ab0b6a1edc1b4840b0b82171c26c80591cb63a2c71f8de51dba3bdc227840e88170f9c8b783a10ca60f34276886080b3194c31987c5065d00ce1d3800915b20f9c13e83ad00b2102c0b49081053211dc019913b08331644940440b87560d941d58059075a053c004840b0b3a0e7c21184d312b6402c4c0898d08321bec11e898f24ca2382269c40b073e0eac0048feb00b20eb40a786fd10460ce495885c10b8e22fc7f18db1107e0ff48a6848705fa3d2465083cf12ea0d4c11e82870d5e313a243cac512a2255c178895888170eac0048059075a053c1d4905b1f960fcc38886710e66102a1d4c00915b21bf48f788bf1fc6142c1d4444984fa1bf414e85c10b8e22fc83c8fe504be03f437a440b931a14f449c43cf92520d4c49543b984fa07dc7f382591f7d0ea6411829d07ce09f48f78507105d0cf616784370f7d01660048ad907ce053c1b3805908ee210407d83ab07e63fac38380390d26412202cc3ad029e00241c983ab0ce63fac1d48de51dba38fc72d8eef007a009405280b90d1619dc19e80591df604dc25243a98756194c32886fd256216d46ac88bf1fc60ea42e085c70e8a1cac0b683f887530f9c1c991ef07420f041d4861b21450ea665b909701de3f5417e8def11a9087e319821e84771bf48b78089002e22fc11d414f874e053a122c3b907dd07a614a8486829f002413e8245029e05a414c86a7210244ec07081bd20f2138c269882303d20eb422487bd0e0e46020a7c2450a3e09b400481750752053c27f83cf09c60a9430486d70db21b7c78f86930dee1b54933840b1e7e))) (q (q (ReplayFast.packedGroup 6 0x1bd41da8ae5225e0f7c6e045279e32290a193c26d0b3e1b7c36a83ad064745e408842af8646149c39a850707be0abc491832711f90abe1ef83610bea2b0413782af1f663ddc5618285050e12ec55985bb0eaa187c111818f044a094c12f804905891cd619185270e6a2394491883111f91cd619185270e6a2b0437f8a2a8e6b0a2439a90b714851cd67fd859f0db21a4c8838a4e8a4f149c31987350e6e04c43f2473784de141c1ef83611eee0fc425d925d0e0d1cd6293850712ea18cc1ef85f515aa1cc6143854e8beb0f7c2fa454f84da0b82293c5270e62153c225873511c604c485b47358a4e112c398854f06c21cd400083df1f6620041438a2c8e6b4ac42dc8817040e13ec39b8a2c8a9f243451b83610a9e442a398c52704da0a2439890b70e6a00041ef82e111dd1cd695885b9040e2962398c9750a4e17d42a7c54f07be00022fac36104da10222a7d2b10b72081c5da45278a4e153c1578a390dfe243a2a7c90d146e1a8c593452784da0a2415286d70db21b7c78f86930daa1ddc28190b70f0e23ea281cab1220e263a191c527156e0c8c31985070a0614045908ad1050e1e02281d12f0f022c9c14582b686470c8c4848a331e2e0a2c1438b2308962b42191c905064600a426e800107be13e408343239602140c00083df0646443c51c432385160c8a281c5f5225e0c8c78b8a3886470f84660864b20560c8c21086d706ba3c7c31890a90952111c2a78503076a1cbc3eb86ea8a4f149c387c70f0a0d1c8614481068a4f1cc44b882890e420a245e782a50a4e25da398c7010e6209b42cf86d90d26441c546473185121c8601482b700011c063808f1915251c3e13682b50b3d1c0613683e105611bee95881108deb1924373c3d90e051b2e2e485c301b2052231dc4b1037104060808dee8c3f0a5c2dd911082930d247c982cb0dcd051e35c8758828b187c0a48145028e379a0a4cdd102923b7a30fce6d1cea052c6d6425b84b64012274c3d709d104ee1ec864909c2187c2ba926d04a216f41e1813b0c76007a182c645078645bc04484590f39035632283c3060a0352346c9bf038a274231fc4bb0fd518d60a58e6889cf08d485a433b84fe468431f4319859a0caa160c3e909aa139c34682c122de088430d904a85cf0d241a582cd0632006202ac33b09aa139c02a82e70af61daa19dc3d9212e0754197858b0a260cea114c42707b218242888513044208a404183730c6a1fac8ae83908d1b13542738212893b139c197444984be073c3d740d5878619143ce808309b6035406d43858c8a0e1424e441987861914224873f0b921062203c26d0d1907be13981ee84b30a5c6064215880e09647cd416584f618140e280ad0ac6079c2b786b3042a059408a46af8ea6197a06ac2132095034e06980d50d9903ee07d801885470a24151469d88e6015c6cd46738ce60b92346c65f046e40f20eec07d03ba46fa05cc003017113a6140862725c64bf2215c28109d210ac313468b850213a43fb46738e9e19ca0e8c16905260742339c45b1f0206ea31cc56904724c122bfc00f1205112632283c308920c161fd83048833170c10980db08310c16285830481fb072c07e827d0ce513264b291071505126e1e1849b094215fc26483bf0c711a268ca8a668cb70a040e590d30cb518e62ba86390a16007a341c1cb0ce5135e8ca88f0880f09f430586430b0645ac2bf84d7080d19de32284a1078645bc044845901ad196e0e582970cb519ce7908e2481fb03bc13e82970396434c07e821323de1d840c7465ba13e035c2e481271f21177e0b785de848709f40b48243211918ce0e5829504fa434c319424d8c9203b20f5c24d03d519668ca88e88cab179c0dc42df85be25d231ec5ab1ee518ce62080dd20d518ae60885a31729183e1ef8c8a8be30a2c1438baa898b3ee400d86528493131412445cd84d609a4472424984d62c6412485cc8bbf0a4c7ed45dd8eca422a2ebc3e10ece18aa1aac35506ae24222e6d19500fa49521a9c35306ae253a2d4c35712e909e613c83bc8b33264438089c28b2f163c9684571a32a29922aec3570671155603b807d11f514863e8893e805f00bc813451b8f661eda28cc80d1081132632184c88a130a043f1441d89961072283c009022102663218098884b19142ae42dd8be21e0a15fc29305b909de21282be82ef09dc0bb44078c86101a275c2870b31021614c8084823700bc08d449d8c8a0f0c24e44d384de174224ec27f0892035c1e0862109b6036c173924880d701ac00c44878a4225da224c27f01ae188a219d19514e110a614492c6883309fc2c5862087cb369c01c432184e63fea180ca6f018900fe180803e80430f9401085cb0641100641e812c87f309ec1de439ba23224da1a2c1491cd50cf61e49240867326241aa8968859304bc85984570a8907961648312819f07940674321836a0892171ca1b22322732168c3bf201d0b1e12f80ab04b908fe1f2802084770d744f441e9829636fa0f0cf7f02b905561d58364829f05742148154828705740aa842f201104fe12e82c4825b3fa474a404b827e1f6c6eb81431d0d00f6024815c80670b1c1894031877e0f241a6400f86c20d5c578400b892e0782004c3a7001200cc49f4009807a00c427283ad00660024353800b001e2ff460091191719003e13e81cb052a) (ReplayFast.packedGroup 6 0x3022ecc7070d261c1478f91072326298c8478ab08b730a6413281b1025916de12f81cf044206e22d7c8d1211e238206bc299202e035c0fd448b8246122c0ae457f86ba202c38e8a72847708ec46c4565a32643c447c4561844247ba0bfc1b51792485a02cc05902fd149e048808f0532057c293815c8aab048c7914527836203d4331409981322632171c2e3142d148e0db8f4d1e96116c258424184824b4a282c16f1fad140664c836112ed132e1ff83fb0bb1131e1cd898a897f23ec256d10d232912ae8878a7c888b41b400f43f981b20d221e5c96712ca0ef44af438587f22faa13cc8e904f225020f0c1e10a950d6e3448bda86ab0fc47d8871104d619c447b853d11cd0ade375872f0a09081e1aa857e805309fc93640018052000456d41d787be443c52540298052000459d41c783ae47ca0d1d10f149d05b61b08b6082b311141ef85ae811b24641ae8b4680cf394c75783951d9101760df901923dd01665079091140900a61038001056e0164014811100ba176c13e806702da24fc2ed865324320d6c8bc87050d0201b403b827d171a2fa404684ed13b603bc8d483ca80bb2ff40148111042a2ffc2b2914080b3000415b80290222081c13e850100ce35641c2829d07d2016433b8bfd00ba249c46985a7031e022c8bc810d051a1c1435d86c524f21eaa02ec37f07be01741f7408d8b4e068a02ec7070d261c14362882b171a2ffc4ed85a70f56068c0e3808d00b9016607781591b6207f49388058870b1404014811117fa19dc1ef83ef0e0e3c845ff909117e9019e0e5905b1cc245b40c78067249a0494049420780020adc014811107be081a15ac2cb0655081e15a893e8053002401486fd011624fc5fd8a6906c21c6a014c02900120e141d38bfd17ea24fc534925f17fd00a69588009005221942dc8207124e294c5c986ff172d117e8c9914500da12aa222d10f098d10568878a8682db0a74044916f229611640b680c08677234c4ca89df1002278a15bc00106760ada106c3df221e083215bc2b7127d068e36286bb046a1d7c0d18414856f300414882b70012141c7b9859d20b618aa210d10f14a50cee000833b18010eee02b83b517cd0cee000833b02220eec3198b8d0b563a9a1ddc2b7127d0cee49f8009056f0f8415ad10f14d1003e13f800e84df08cc2ee420d8bb61b3c2d38a6483430f64276833a81fb09ac95e40e982d63f5a053c3b101d100060538001156d003e2c680ed257e1942000c001014e2412000c0a7001e000407e850715fe068433b811507e61c4433882a1053a14f44d5865b159106860d08651022a018c10683f28343138c8bc87050e0e1c4478f86930ce21e6c85082a100da06844d8420d8e0a1c1c78f86930f36499c57a41c3a212499a07ec0fd038628bc08a8f17221613e41ef86fa838709fc32287a5056d04561b08afc81fb17d45174001814e003c57f80010a0e070c1ef811504de0fbc38387110ce20a846da8f2101ce157c05d84bb0d2603f485089a700da46ca08ac27d04da45e43888671054236d44d7845f15a9000608a8a2f220e3c5c34984f90e0e4ac400041158bea04520ffd1071469070e13e91790e0a1c1c3888f1f0ce21e6c150853d164e26c456b80ef0d05045651b91a71471029e0538919014e09b429381078b3e0ad42834001a2f20002053c115014e003c3878421088a09fc144810707760f7c08888ef12e24ac437e826d02c62c64214892d0116257436b86d90dbe1fe435d86cd0d6e1b540d681a7038607fc1f98523041a393a222c27f053a0f0c1c28645011245bc28580c123ee063a210c289020e10661f08976864708cc46842f18b463dca08ac70f02290ade8b78089053a021c13f841907860e14904850b0182035c8fb8621203e025208ac0a705121c0415b838502290ade78c84c707e61c44338826d0b3d045615b8110814f003c19189750512029c3c08506814f25d41378289054a330436c86df1e421b544b991a705e215848bc8111064e063c958808b04de0a2415286d90d261b5c660864b084218143d090a1004e0e9c478892f02c612fc0388fbb0d9a029c08a436b8c9a4b9a193c3a710390c8e3878289001e09b415286d90d2604c40bf82f10646441c5434323851209b415286df0daa45e4157c3a7022105fe8838a8e8263441c5484099a20e2aba007c2af0132141c007817f11fa132c4088633042a240c09888ff121e0d5437a417f855e0264007891909962044319821504da141c1ef817f0812111419c417f8512141c499863d1311003e04c8507055e1c3c00783df04da05fc55e83610a9e426c1438ac303062aca0bfc6490572126c55a8ac30ef2499a007c3df099620443198215001e44bc2a7912f15a21bd45914099855e0264193890502fe239421486d70dbe3c7c36a8777124a2194191417f8b0609fc144826d054a1b5c36c81fd03f63c7c34986b701be073c3bb90a102fe190c044916f22d616dc2568435003d05fe47d855502c625a431f817e864f02641578327156e0d8428f836b04da426c39a436b84fe0daa39aca390beb13fc78b436b8c861fe475d83b506d50c9e144854f1e2e1dd41ef811110ca2a4a04cc2af0bea0c9c48488fd099a02641d6813111fe243c31e81108deb16ac7d245f5855e0c9c55b83ad022217d4519861f81c6441a2fac4cd0132)) (q (ReplayFast.packedGroup 6 0x1b9c0148201076a0da485f83f30e0e1adc25d82010532180434781fd04be073c0e680df003e087423b8123079207041a384fb22ae01b429482fd030229d2014c00f075a044401a8029007e121c290828b076a3dcc2d583ce807f04441ef83f10e0a3c7c01f85ae812b135c4af403f8b0600fc324916b1f36133c26d81cf003e1204954804a807f0d9c1da812d03fa3e7c0f48e94805300d401484870a420a2c0aa403b87be0fc438287070e223c7c3498671082a423c50d9173086500a601a800f0b06176c014824d0c921c0c8b58f9b076a133c39e84db039e0d9400f8eef09024aa477d8e8b007e3792014c3f3006a021c0078583075a0d9c34487110ce21c1c34983b50ce63fac0c8860105fa00a201ac00f0b060eb4088827f05321b9c95f83d9093a3e6c3f5825f039e07342248573019208741d781fd06fa417419683b50c0245e428d82fd0e0e1c443498671005223ac4ad8405127500a601481e9070500a68838996801f03b400780350222174c1ef802900760fbc2418452807703b400780350ba60254014811107be0fc401d8452812b0a64971858d040200b48c584db0cee097c3d7403b81da003c01a85d30052021c01d827f0c120edc04a84990a4d00ee13f860905320d9424c848b0a4e08148e18170805309fc01492bf093a1384325857b01c20d8c2a0878d0ce6448c197403584fe182414c83e71f7e2b6423b8091040200ec3fa857b04be149c9598123036a0eac0d2869f01b60e841e684b8801f00d4088800f08c610f6243852107be120c88b843c89070d5c255445582220f7c1f787050e0e1c4411884531e3e1a4c338835708aa423c8838a5688c7003c01a811107e608c4210c7110ce21c1c34987051e3e0f7c2298455211e1084150840514c1115604c82a1086710cc5f944538e0e1a4c3828f1f07be100421e84bf12d110f6847879b126910565d19267171d08d61ef841501320a8421082351da110561ef908f08421e6c5d942318e2219c438386930e0a3c7c2d781b1a20e0b8a007c03502220f7c076827f05324afc24e800f09c2157c2bd80e10f1a0cbc0d88351028a0d541a582bb076e120c1184355882a25f4497911913010d2e8bc836f208108c616883130692032c231921d027905160a29178836303b4270827f257e15ec24e80e10f1a0cbc2af800f005200d41db81b306c606c20aac3571e2e29f201ac035075605540f9c57f1f95055601a83ab066a2b642058087074e3fac01c80ff01da055414c8fbf07e61c1c38886930ce20d2c0e781f301c20fdc1b6841908020a9c1aa82310be20a2c2b844018cb224f20f4c1e91d610db61f987110ce20db41c143f78946115c09643839d9a38cc6e682a71db60e0402b8bde86db152c2a381e91ecd0d2e13f86090b710cd611d83f30e0e1c44349867105c6441c46b42e3932a264c29e89a0836705141f9403584fe03b495f829907ce0f64270849d0af603843c6801f006a06ca106c13d047506ce2a3845308ae11540dc83a104be0f34841834a8363151c22b8400828b1c1c34987051e3e083488388dd11c2422c468403581da09fc95f857b0abe00a41a88541006a16749598def041a0fcc38287071e3e1a4c883841911a64344470403581da00a42a0836306a209fc95f857b093a03843c6801f087a157c2708ad908160a647df808b074e0f9c1c9851f0c1218441f987070d2606cc7b181b1074209940f9814500da00d4340805b04df428449d420d932a26944c9826f134105161b683f30e0e1bdc3828f1f063a475c15d833507e61c1c37b820d028a0b8c3674335870626044be908b125d0b8e1f9870b0cfe027c340805722661bc439483f7259605ec31a420d87060b8a0d9cdef11b2441c4cc40ed8ca2168c08880ed0366082e2e9851906ce082a0d9c27f07b2188c2bd849d0c4a135400f812303660824245851a8413174c7818e8b1dba082410641b38af6127426a801f09160da2076c6510dbe168c32880ed04fe182414c83d90c4a188c2bd86eb0bde06cc047809101920df419a83310dea099433181f300711bd60d8928a8dd7194413f83d90c4615ec31285a30222174c07686eb01920df4196820b9dba396c781820b04190df613f86091e9e0f4c1be920c8dd7168c0d9c5d302220a640d9865100cd1b7e28c91fc8b47194415f83ab0a350afe1d58c6c83cb0d440f2851a841b2ecc2d1820d1271039607081cb057e039406c84b120d91b561b08974893b0fec1fe849c8d9f3a4c6de814b1d590dce1ea82cd0cb60e441b980d88d1309fc07692e310be05047c287b88d0741740fe460f87c2183a33bcc4704390ebe2c382cd20ea0ebc1b4847c8cb70b3483a92e08ac316142b046138c8645aa2b0c56104420222244c123091205722b9cf8d206111462bb81f50ae50d167838ef9072a39720ddcebf068a371a0dbc1bb036e114425845ef9fa21e6446d45618b0a15dc2f78560860f019400f404f8532032c02783c906160c1c1a345739f1615ca130c29904be179c2db41718a7e14e41308171037904c638387110d263c843388613026221744a4464b84fe138495f83d90b1615ec070878d0a8e1214130463f93b227d44f9916713d518868d889588beb012c3338da88bbb3c0c291ce5b072a3bda027c121009d030614c80c1011106ce7ba8523037503068b781b30a26) (ReplayFast.packedGroup 6 0xb4014820101da183c088802f076a0ecc1f783651fd61c5c91387050e0e3c7c349804f00763c047778e3f070201ac04a403b8c1e0fbc3838f210d260ed4051800f0c9e1df41a18673010a0bf40da85270a8e099c25d8619026500b6014820101da0444017800f053219342e98131041607f40168677244e03dc194402b805e003c01583ad0222183c2c3855f076a17f42ff83ef06ca3fac38287070e1a3c7c02781448057003c3268029005e021c01a81110ba6183c10583ef0e0a3c7c015848509320d94172804f0bb900ae007864d005200bc043815f005607d4293820508a500d61d383ab01da3fac7a24029807600bc01a83ad0c1e04441d9800f076a0fbc1b28feb244e1c1438881211e3e19c4027802900b600fc3008f01064a3bba02dc2991c963d8c172845b01220702027c4871006423c1e7403f810e00a417e866902de060201dc02f006a0eb430781110766003c2c2855f076a17f42ff83ef06ca0b3c38687070e2204843498f210ce20d6c0739173173d00d601a800f0c9a00bc0fe803f06ca00ec02780ff01d900fe1d581110c1e11541f78421028100ee1b2833503e63b746f283f702963bea018c4f5006100d62af800f0c9a00bc14c8035009e3efc1d38cf3007600fa027c1110ba610f4091403586a20d941f981b30756108408840318a320d9c77e8191098100be0278031040200d41d6860f063a003c1da83b30e2e0fbc16a805b00ca146c1b48f011dba38fc72d8eef014a09dc7b6802e80cb1c1c34981110e4e125c725848905e6180c82c821d00320554282405b8e2e17dc327848900b6019c042821d1fe201941fc40858532032c19483c705ad019e29f8539010a41b4183405b84be0954347403180ce013c0fe905d21d6016c0088ed5006211da02dc035009e0eb41da806703fa04141fd82e50996199c91590eb20ba183c00783b307de1c4433887071e421c1478f811102420a64913805b02e20b4490e80ca80cf00d41d9804f075a003c14c8005244e41d40fe905d01fe044430783ef02421c4433887071e421c1478f83b51c9605c40db914d00cd06de301915b009505c6327877d00b60d2425d853102e245144ba41718afe0db202dc3511b3a022c0b8805b030324ec49484eb12b105c6340805b02df054c847917317cd054e03a8a54828b3c8434990350267140c53c840517c9048638386930e0a3c7c2d79107134a423c4c9404f806a013c00783b5014604842c385850532122422841218bfe057a055cbbf211e32ca027c00f006a0eb4088860f009e1614082855f0bfa17fc2f983ef015617d47b183450e823b9472b83951dad02ae3838f210d261c1478f85af220e265407389a2809f00d400283ad02220ed42fe85f302e100d601a800f0532013c10080ed0222174c3078131188e0ec401681fd0cee03dc099812102de02ac194851b07e1048600c812102b904ce0a981b68263174c32681110c1e0fbc3828f1f0e0e1a4c09984ef03fa0edc24c831102a60824280815907361e6c13c40ed95b2102a055c50500da0512027c04f07aa311c007803501da183c088838f02620ec41f9814500da3d1433b84770a0a0f2400c834d068e04842998368809f003c01a80ed0c1e04440c0806d076e0734027808f0122087437680ab07820f342a98f2b2481013e14c80cb0a0a0f1c1df804f0f85073607a839c83030fbc0a2c7070d2617642b240ed85320f9c7df8ad9074e102c2538cf301ea0eac17483a106ee1644916815e806b05140768351006a003c0fe905d0302311c1ea847d072241d41e384768303183c2e981110c9a0edc1f787050e0e3c7c349813309de0c34033414581da00d40078ad908160d441d5857f03fa41d420c905d06920fbc25d87071e420c9c8a284c681db00d4007864d01da0e9c08883a70ba60ec41ea8c470d060e441e38477000a05c2076c035001e193407681110c1e0fc438287071e3e1a4c09985d3076e048c18884ee826702648478bb281db003c01a829907ce3efc048864d07560fcc0fe870720ba1a4c79080ed25163d8c099845708c213bc17983a108be312a076c7110ce21c1c34982e3220e236201ac00f006a03b41d3860f02630d442af83b1071e15fc1f7870702621a4c25d818081db00d41a8855f001e193467980ed0222183c1aa83ef028a0d2c38287070e121c4409882bb1e3e1a4c3358671097608d40c0c34900da1592076c2991f7e00ee90b83ab007608ea01ac0350afa163c0078c47074e03b407083b10302001408282c3010906062e981110c9a05c6725806682ab01b42ec826e81db044432680ec828308c41f840ed8ba60ec41b48122806b003c32684a7006a03b4088812306c60eda091c2091e063d8c29140ed801e33cc32682991f7e00fe90b855f075606cc01dd003009500d62af800f0c9a00d40d98cf3076e0a649458133242e3b5412080cb077e0cf201ac00f0c9a0afa007c27f001e072c7f6812b01ad00a61ef83f10e0e1a4c01d8094801f003c0148035010e00fc14c8649092e1c0c1da83bf06ca0784065403f8b0608047cd81cd08ee0efc8d081411f0a00fa035c3df07e21c143838f1f0d261054847843324ce318201fc58304023e6c38b825f039a13cc8a9821d095e01aa01ac00f0b0609fc95f8035076a146a01ac00f076609fc00785830fd6135424e83d9257e)))) (q (q (q (ReplayFast.packedGroup 6 0x1a4c36c87cf054e08e401089348133172c87c409584d21c1c38886930ce20a9c2cf823903fd021611c907c80cf021408883df22f21c1c349865f00cd0216042806507d2182c003811107be0dbc8bc87070e221a4c338865f24ce09b488780011482025452683bd0a7a0a840d18a3b132232e41ec90e121f2075c87482e107a6092c8cf40958002001c8f091771476292c14382e0810b001c4b691790e0e1a4c424896d22f21c1c34980850cbe0002042c96d22f21c4433887070d260dbc1ef806507d2182c00385cd0cbe0314472807d122e3dc448891e112420ef449183d9258e0a8412588cf0d6a438487c83150fb90196042806517e90216032808519021a8c543408592d601960328c0107c20584035c0071675019e0038913221e28f2032c065000202c4033828b0f41019e000865f0d261b64136859f1605019603282b304da001c02a805b0d261b6438391790222019c54983f50cae28442df8c9c80cf10641f740658566001c02a86930db2016c3e78bb680b7001c5b340558cbe24948838a50809f423c78d87ce80972464003c1d9000e000201fc429228603f201dc3b10a3500d63238b9c805709ac85b82e112fd00a61b08c94801f00ac4d04007801e001c018818f03fa45dc014923b0f3e184c2888f86806315dc2b04029800e003c8bb8091075a19e491d83b5022201740da851b06d20f7c6f7815d0052283c17e91b120ba1ce2017c4730bc900a646a910f132d003e003818f01160fa4305800f005a00a42e581cb23123fb401a81b504ce022401881fd005e163c1c783890cee084c18b8087007100be2af865302220f7c1db86e305ba0fbc2a387070e160d441b186931e4219fc02786170fe200ba018c00f000e063c01481cb1fda06d40448653005a172c08883df006a099c8c485c9011600c4916853b0426128c0ea83b107de1c1c38586930cfe00ec027848305be0f2a01dc5cb02220f7c1f787071e421a4c0254031800e00a401a81f50396462482e800f031e3fb40da80890ca6099c048802d0b9601742e48031076219dc1b98365007e151c38384bb0d263c8430c805500b20bf401d88031e9101661ad895924ce30aa02ac23b05fa27d2018c0290396462482e8007031e003c7f681b50112194c01685cb02220f7c01a82670122017404583b707de0c4c383870b06a20d8c3498f210cfe013c018404b8b96012c088404f87be013c2648055095a23da02ac0770139013e1ef804f08021fc48b08384809f08f4844404b87be00c602c802f919a12b41e54029800e003c01683e9053200a40178031040215442ea92710aa900c6016818f0122023c10e86ed0cee415c63485d504aa389a017c3a701da08047b582dd236d00a6003800f005a00a40fe82c30aa200bc71385d4805f063c0bf802d07560e9c2e3839f20063dac09e8437005e41841b44029800e003c01683e90532013c90480291f9249c43e3873b009500a6027811107be00c4003818f02fe003c016859d20c237bc913855f07de1c1c38487110d2619ac33880288097489c8304031800e003c016804f2412041408883df25ae063c90e817f0ca613c4060804b006207d419d865b07de281438387110d263c8433882e30056441c792404f800e063c0bf800f005a0a6407685c10b8e03fc110863a807f0fcc401835312b900ee22182fd047a1482017c23b07e60bf43838f210c7d00b61f4871322dd003e003860b04fe003c01681f703fa073c2c5822104c247ba016c00704fe00d4007818f005e00b201ac1cb02a100be13f8091011e03d433b86ed076e122c06b402d800e003c0888cb904fe063c048808f07d20a640bf802d0abe162c2bd91791f92088438387090e2237bc8f786930cd619c42ce802985c600a4015402d8c160a6491381fb0cc603fc2db402ba20e2372014c5e9220e0c8c469400f997209fc0c78299256201541d383ab01da021c2da8feb007200d407f817f094a16dc06b85c70a261192003c00f0052072c8c480071fda44f47ba860f05320cdc82d859d076a17cc41485f90bee0fbc860905d0e0a1c1c13382f31e3e1a4c790802d005610d42a2854d09f60d4427e8a7b2216256a015c0e501c20d941ad8543084612ec30c8502800f003c326802903963fb4095905b0b3a462401590c103fa099c82e802f0c1e173c1ff810520ea001c24f914d07620c441f787050e0e3c7c3498f21007619342a4819109f613f440e403b897618640c8850321522522003c029001e193401581cb231207f47f6812b20b6417401785cf07fe041483a8007081a3dd430790c104ae099c913803b007e0dcc1d8836509ee153201fcf750b9e10341ff860f0b3a0edc1f783130e0e0d441b18f2107b60c6c27b822d019219342a2820509f6175c40e403b805241d4007864d03963fb4095905b0b3a462414c803109e214540f2865b037a0fcc04587050e0e3c7c3498f2100763a8401f8099215225cc38d8a6c807f193411e80c3007e178c778838117e900fe6f5814b1e0900ee502833b084628a48b38502805f07f40e58fed0256462482d82991f7e0eac07685c5073e06d407f84a3003e0bcc268802d8a360da476e8eef1cb638fc78080a5023500ae0e58fed0256462482d8551205214941d580ed074e0e7c0da90031ed610c421b80ff0a8a0bcc0dd851b06d23ad44f840298056) (ReplayFast.packedGroup 6 0x21c28c802300e206fc7048001076643bc89c83f3012a0084383402380360f5c02d83a707660ec40c7800d1972008c017808902ae116428881b504a61e74279916d241100be00d805b001a063c1d883b307d20e9c0118cb90a32023c04383d706ca182c0038715005e3f841c3838f1cce0f4c18d83fd25ae12bc1e8862704a6462475a87d90e3e267a017c01b074e0ecc38a805b031e024402e800d0a32021c1d88365000e0fcc38387110d2619c401790ad043a00e4026804101f210bc17e8eb506b6312415089f0808300340038040809b001c21a804181460d6c153803b047230a49338956807724548838a3e805f4824051844d06b5008e65c851906ca45bc8f785130a2206d40a18083025a12947e68a0c80431a4c1ad400d80360e9c088801b000e0084006802306ba0ec41d9808d005730dc3778c348047008c0008007001a0a0c010805b053a0fa4305801b031e0ec41d983f3002e22fc3888ff10ce20094015802f01fe17242e180d9056a001c14183d525c20d343e4846b02e6057c10d8def012a276a015c3d5053a182c8b791ef0a72142c2988535012e0524173874304ca074c01e871f009a0b8a012c3690ca63aea011c007001a0a0c010805b00360f541f4860b031e0ec41d98091005a017401183f30e0e1c443498671004a3f8416682cb070e0cac7f8821d07a61b2c855831704be179c379815b027a06c2012c05b000e006c00683b3005a063c048802107620a7402e80230a1e022c141860b004a03dc00392091fde0dec23e402580b6001c00d800d076600b40c7809100420ec41f4829d00ba008c3e3850f0506182c07b808b000e48247f7837b01d9008e016819f06d2194c0448edd1dee379471f8459036a008c0c8814f1d163fc4252844f0e920b3438c400d8042016c00d80e502b2006c02d8007001a0004072818f076222fc1b48e951fe23aec71681e303ce1d0c30d8eb6801b067c02d803b037e006c072800d00420c741f4860b06fe0ec41b4802b07e61c1c3498025058217240ea83492572020c1e68332804b1674003920901462ca472a8e331b9a3b347698edd014a010401282bd07a21b943748ed91e4e1a1c342834f016e02cc316910714cd00ee00d805b01ca00ec088801b00b60394038402f853a182c0c783b3002e22fc07f8ff10d95008602d800700360084017807b00760d4408883df07de1c1c38886930ce20c0403686cb01ad01ee01780070042016c00d916f23de01ec06085310a6a0ec41a883d5031e005c45f8ff105ce0d24024803d1fc20832060c03b003501ee1d9802c805f03d402d807b000e0084141811107be0a741f4860b0036063c1d883b30182005c45f8ff101fe17242e186cb01b200bc15a92e0805f0fac384866b0e0e3c842ce855f0f9211ac81a862102be262c01788de81ff4b5c3f092ac81fb0b3423b40f5800e016c01083e900f6030401a850f05060a7430580f501ef054412f865481eb04441ef83eb000e1c4433880d681db14fc18c92e08183001c00d83b107660da4329847f1db901ee010805b23de45bc00d8007031e0ecc0168653117e14c429c8ff10e861c7c477402180b6006c072803b0036016c006811107be001c03d83f10e2219c40608001004224fa072c4e1060903061ef83f10e2219c406040d7927e24643e7892c818332e40df800d07aa0fa430583b106d200ac06082c10b9207547aa80832309030690480a3017224ea015c2cd070e45741c7847700561faa05cc9150f9e24a2051c3b907a20bf203dc05b003645bc3228071876201c2010c47b004101c641d83691d563ae41ca8e4c80b7006c02d82ae80d710b41f8405b803601c403d805b06ba0ec4539405b87be0fc438886710e0a3c7c03d800700d6028c139805b017245a453440b9a13629b202dc27300b60e4c5388aaf0a7a0a842cf86ab14ca269451c82852312047c87c825b0ab2173c28681b88147294451e879b149901ee30f807191de25dc038806b00f625cc8b4893e80f7006c00383b1011901c64bb8405127d000e00180b680b7001c035807100b601ec0eb8bfb0d4645a4555407b87be0fb40328a6880b701c41ef850100b6442c5578aad074629c2038c071127e0a2c178897280e314044a5898d22f6016a035c3b3003501961b0873280bf05b448c402b84a642aa00dc01b17ea00ac00d8065014601ac02f8a8700023c648ed82391615017e37e808b07260004478877f12fa241c11c82890852058c78987a10dae01ec03880ad0d7606b40d384fb23de08fc2ce892f00be044c05c40a3875a01ae015801b02222a1c0358f1915ed01ae1ef8721120d00ae00d8bf50036001c01583ad12d62a1c8ed8b5b047231f2015c01b00ca001c08883df005601ac30f8a4515321bbc11c8a9b0f2e32e454b406b800e246c4be8067810a45e2015c01b00ca47848bb802b00ce296c3988a9680cf3c5c1f68287177500ae8bb88f1125e25ec143824900561e7c4af401b80ce006c035804b075a2ff200dc06704da006c00083ad0cbe1a4c36c804b0b3e2bfa010c0211215012e32f86930e0e028a010c28908521aac47b401b80ce019437e83ad0096006c32f86930e0e008454780a3848a0632010c65f0d261b643e7826d0cae00845d9401b800e028c00d8a431e2e0a1c59640a38116001c0b6871b000e290a025c04b0cbe)) (q (ReplayFast.packedGroup 6 0x13ec04581b50ca62e0c295859b030a3a04234874880c30034014803b00c20a0427681690a0e45e4383869302424282030c03b004204c408883df00c22d5448f83570385018601d8029004200343ef8b6300c20d84010800d07e64224383870b047a08cc349867f00ce499c5954067831e022c04e807701e226e2030c021001a1f7c098811107be245c490918f0e2219c4150853d119e03c4488403b80422cea014c001004300a401084dd22ee00ec006802900fe09cc28383b322f21c4406086710b3d00ee014800d00fe141c5ff803b07662fd2010c00d005207640388067017a00a401091e103b20034033850707be033c01d8061076645e45bb80b8819f00a48f0800d0a0e0f7c36a83f10e0e1c4434986710cbe1f3c1d98bbe80430764014800d00ce008405ecc970766076406740a7816e0fc2010c00d0a0e0f7c0148021007601841d9896a80430764014800d00ce141c1ef83b30041020e129813e8043020c1b0890d004225fa041c269081219d45864071805201c41d9800d0a0e00ec5fa407183b200a400680670766035a033c29d0c86060c14087df22de16cc07f406186c2048a025c07100c202f2014c00d00ce03f409980e5009632540338133014e03f407284ed05023cfc071804b0052141c1ef826907e20b8420487070e220a1c3498671054e08dc2c9806d0b620c5c0418141021e46444e94141884e084c8f7822915fd029e03380fd026603940258947183600341b0850709da3cfc1ef80a707e104ce033800d009600941348131022203f41eb91790e0e1c4434986710f9e038c2cf81d924ce2ea40998af281c7012c4b94025826204441ef8947004a2fc2033c04b00ce050400680fd07b2012c2838f3f0556157c07188271959038e025850701c60f7c13480fd03b20b841b08289050e0fc438386930cbe2c2c0998bbc8283012c0a0806681c7038c42941418262044402591790e0e1a4c429865f24ce317a033cc07001a197c07185068097012c033800c827b499c578413382d2389c140829d031e074430680910279012e02580fd02660394006850709da3cfc8bc80a78e0e1a4c2c9806d014d04ce07e804b07ae04cc155800c826724fc41683f30e0e1a4c099413d8e56189c16292fc82671e445f4412d84e60e32042c7911715012e0829179010a03f4096810503b245e43838693022600341b0828100961e94290404b80963012096c10501fa07641f987070d26044c0068281025a1e94099412d81fa07641f987070d2600341408393027a13b479f9073222a04b479f84ed07b20a043fc851723de1cec109818f085610e47f3804922da056c12f833e827b07641f987070d2604cc08940f18d1603c2099c04b0f222faa098c009001904b60b480c584e60314090c06d0331044e4248940821f0a2465240fd8226003400481110dde0f7c09080fd021e1ec4091c77307e1043e006811300120444377897281fb03f40908113001a0024088803b0dde31f400681130012044437787730f0a0ec461a40fd8242048c089800d0012044401d86ef04ea25f41f491790e0e02dc3498f21050e031430c8617021e01b425d855f215a03f497041238242044c006800902221bbc57f83df04ea0ac2090c113001a002408886ef17f9044e00681131935046e855821d01020ab2089cbff00cf0024033811081e302a408f80f0821f24d43778936820b141c00640ff87d2071a07cc28d02c903de08780ca8067123c1b1803281eb16a462c40ed84d24b6204ac0951842169c5cc40e9837e45ba06cc3e90112096432940d7981200bc5a140cf98f61af45b040c18e0e02e434982870cbe2b2a05cc7070e2202dc34986710cbe1f3c5df40b784e61c1c370871080a70f7c8bc805309a502ce27184e8814b09a486740a384e61a6204ac3930c55023618e855c80ff192424d407b80022aea038c07f01d101ae14687e680b70a040ed405986ae1f52026c357221101061b89178807f07ac0be403987c200e201dc41322f100e614585d0805f1af45ff402b8002197c56e402586ae01aa011c59d021618b2010c28908dd006e32f8bf4801f444400c400d8036016c30583e9001a063c1d8800f117e009400080210766008c40185211e920d644ba402587160e1c16983d307fa3b12011c00d00360ec41d9805b06ca00840078001074e04441ef83eb0e0e1a4c790818f004600942ce802b037e43ba015c35b00b2039c79880cf15d629dc154803e804b0d941f4860b22de47bc29a8537096600ac7cb82fc801f008402d801b076600b42ce83b1001a001c00788030a4202347a48f3112e9003e0068021000e0a0c02d818f011e006c1d883b307d2008c3e3802d074e04441ef83650c160fac38386931e4200947f0838b070e0f4c18d92d7096e351c10d86a9141e003c377859913710096006802100b6006c1d3811107be0fac3838f210d26021c0c783b3005a06fc1d880230f8e143c1b28007004a151c01790ad1a8e0f9410e402f87be0fac38886710e0e1a4c0438365000e43bc01d835b16521f3c05c81531c2900960038321097614ec30c82fd00b1008e28c80248043016c0c7800d07d2182c00d83d700420f0c3228305011245bc26d8459096608b2010c0230002003400d83b106ca001c28c8e9500423f841c788391ccd008602d801b074e00341d883650222) (ReplayFast.packedGroup 6 0x18f2012c003000e00040b480090532006c5c6401d820a0f7c00e8061004a00740108003000e0004030802702d2002414c801b020a0f7c13e8bd306c21782013c003000e00040b480090532006c08283df004224e4012c2870d49007608283df004200741368027050e009400e8027050e09b4001810507be001c01081a100520b84638808d038500a60018021000e068400e8027050e09b408283df06723ec2013c01d0006001c000816900120a6400d810507be00845ec893917a606841b081c3175500964c782e1199100760018007020a0f7c0108c23129630740d083611f8e0fc438587090cfe19ac00e858324c627941dd80a0803b000c0038001004230744a5836102d2002414c801b1732041435085d30ca2308404a84e71e0627941db83112339006e13e86332396416c69491f48007006c1f0801d00062cea00dc02100062d9a006c02118ea263c02687ee8007006c001800d020a45e43828f1f004a423c38380270dde44843c483b31729009e08291790e0a3c7c012908f0e2219c45cb81df07662f52012c10522f21c4433880250dde0ecc0108bd70f9e3082012c02118461f3c5ec400d80360ecc01383e1003a009c00d810522f21c1c349859300da3c84000800d02d242b4139829300520f143779035097600942af92e1059a087409488048053000c5ff402780360ecc001810522f21c4433887070042009c610811d1995009e01081050dde327a001c01b0052000c000800d020a009c8bc84670e0a1c1c78f8693211e164c036850900fe2e9c0608084804f04141f083ef0e0a1c4478f8671211e00ec49340038052006c000800d020a45e438386930b2601b4284915f015a009c010802b00de000c1d986508007003403f80010502080c1eb86231eca15e4395812b0a320d9c72d8e8b00860344001402b87c2007449f402980360004006810522f21c1c349859300da14241ef802100fe0164014879118e20d848bd83b318e5006e010802b003600d41f083ef0e0a1c1c3888f1f0d2619c4082865f211e02ac89082eb171d006e015803507c20fbc38386930cbe09cc000800d00360a2c01c90af016e08dc27d80a91431006e01a83e107de1c1c349801a806b00ac0108105008245e44278773196500ae08283df07de1c1c349802b00020034140816909da0312015c02b07c20fbc3888671006a00ee13486d0806b041401583e107de1c1c3498113008202e2015c021020a017c1ef83ef0e0e1a4c3c88c5a80030414066802b017a019c0008071051645a401a803b00a602dc3c283b115cd014e0338b008077019c01d8afe806b00340338001004200d442a8053121901c60338ada8057033403880bd07be019c000800d00fe00ac14580cf022a029c58040cf80ce2412015c0cd00ce00ac480407180ce01c448240cd80ce008458140bd80ce00040208af6805700ac0388067001a01fc0008ae30dde0ecc570402b805602f4082402b80ce0f84000836107e21c1c349802b01830f84145878e817b019c0008041161101c61f080670002081c1f887070d2604b4145878f0279019e033800100e20034283829100820bc45fa83b317f901c6000806700e2460205cc46717d501fe010819c80e309a41488fae80b3008402c894a80cf0004006806104d2041a030c0211801017e0108041130101660108fc717e601342c9403b90aa003201ac90f121645a448040318d2609cc8af82db0cc900a64bb802180520084018800704fa00243d68000806300ec014802100020fa42878035001a002486587ad04a6099c018805909ca2d8c006850707be00048bc83bd0e0e1c44790867101ce36d42af811b165e0a8405489ba80b3003428383df00be248402c8b5680bf003428383df22f21c443388db500be2cac02c891080bf003428391790e2219c41ef8001015224641508059137100c60108001005232e45b240298c1600a414d805f000e4a1413e81690012018401880710c1600a402f800705364a14030850702d209f410a807f227645e403387070e221a4c338807317f645cc29e8a2680e724cc5c99267174d01c6305802900be001c14d928500c200240b4827d00e200c61f4913b006101c6038860b0052017c003829b250a018428383df02d209f410a913b00ce01fc039917880ff05a414d83e90c164a14276819b08ed01ce38886710a3201cc39887070d2601fc9338ba880ff1c4433887070d260a8493389ca80e701cc1438dc080e72344150893480e3182c014805f000e0a6c9428061001205a413e83e9227601c4018c07300620ea2039c653005a022490480cc80e3017c014800702d209f414d913b0c164a14030821500ce001c28391790e1219ac5c68bfd000e141c2d384e713b5019e13e80ef23221cac8cc406184fa177c0e5904f21b203ea02fc00d0042019c2838061170200ec02f80710cf62cd2038c0290042019c28383df00c22e0448f805916aa00ec02f83f10e0e3c8405d84bb03aa1a4c8c9806d0e2219c48f0865316fe065c3dd82a101e62702033c00d00ce00ec01080610a0e0f7c014805f07e21c1c79080e70e2219c4385866d1f660a9c143807123c22cb2038c02100be194c04484fb0a56178c5b140678042018428383df005200ec02f83f10e2219c4385866d0e0e1a4c0cf89230a9e4284153828700e62cdc06c818f23c2))) (q (q (ReplayFast.packedGroup 6 0x9409a817d010a1e5479f80ed0f4644541538199025e1b5c36c8693034604347428e4501120844203826d034240e40874001804a004c09a84e123360c141d3817d0222001c2e98ec11aaa01e401c83b1035e0a7c73886d700be01fc0bc86cd0002015c6ea4079826a1e5415386d71e3e02fc8478107011a05dc06b402d804e00ac06280790059022609f814480f301e465c8795011100e601c827302250226012808580be05f478b4079817613840068f3f0abe009400980bf009a1afc06f819700da01e2006c1930026003432280e5011245bc3d2881f0336445427d855104ce157c27c829f0baa1b6437e86930116068c3bd80ff02460d7c079400d834e064c01282a70db200348dc8084801b0a9c36b8013007202fc029800d008502ee32483b30cba157c3738025001202fc1af804c8147058403d817101460502016c02b018a009c012802d0176004c32483b301b205640c0814901860a1c1af86930abe1b64250918301f5036601680bb0c920ecc3c886930db2036405f828704560d7c8c1855f0942017a06cc7cf028902ee009804c805b00b4012816d017e17ec3e7402d8326004c0ad812102260a1c89b4023853a05a4016850f004606e203ac07700ea03ea038c0f704c9015602a8132806f02ec00991e1032600b4013859d006e044c6d98128806f478401685c30b3a02ec01381930042004c09580bd021e038c8ed811502460a9c85687ad03f21b6410e869300e2499c0c5803708d64b8409040bd86b2010a05dc0bb02de182c8f08193005a02f42ce85c90b86038c0a790ad043a3cc408e86d30b2e041411082130962489406c8e4702c904ae8f084c48203004c3c8811281df004c0cd40e38ace1d1a066c013005d031e13d801322c2083c08940b79f1a3e0a03cc28704563c4a01fc07d007e476c089403f80fa476c18e8175010e01f403c80e3007600fc0588143016e369c1d883b302561a7409440b782ea0c74043803b00f237f201fc271007e031a03ec079063a05d40c98013010e02dc03e803b019a37c40c9807903ce02c46ff81430b0204c40a392c0819b038c6d383b3029602c40a1407d816e08dc03e8249019901f605b8013046e04d403e819321be185406b40b78026044c13591950d261b64089813503261d54368810680fb004c05b807d022502de0ba831d010e01e405b80e305b2369c08040b7816e058c03c831d02ea021c673828903b902de077807b046e02da03ec04d046e018203ac07500fa05920d3c4ff016e0a4405541a380f6197c0a041a184da023408386af026506760c18e9c8153499c054419b8226055c0a18595025100360068f170245030e1369267018604840588148830304b4090822b02b100be089802f028503b607180e701e2034432f8f3b01d905460c0840702a106660ad840702890656933815882ef09a415186c70ee105ce1449304814708ac0e280a302ee1f3a0a5cdfb1bea052c6cb403f8d2e1a5435c86c1007d04fe09985a5027d006e084801b021205cc0848013017905ce119801302e5064e0c68043004a08e402641918c9a15120c6c0130055047e149811f2312096c0e990e3092203820c2c37921e60b1c1298194827b0ecc09e400180021a320c1c00106e90606000840282ff000421d404580020112028c00100a104d6000813482fb00047394109800204220b9c001126105c60008a3082df00044a1416d8002314a0b2c00112c105860008ace82b70004599415980022e920abc001172105560008bca82a700045e64151800230ea0a7c00112f105260008c5c828b00045dc41438002300a0a0c001160d04fe0008ca6827b00046544133800232aa098c001182d04b60008bec825700045f0412980023052091c001149104860008b52823b000448e411580022da2089c001167d043e0008b78820f00045be4105800223ca07fc00114bd03f60008aa681f7000454040f5800229aa079c001152903c600089be81df00044d640eb80022672073c00113a1038e00089dc81af000451240d18002284a067c00113f503360008a20818b000464640c1800221f205fc001176102f60008982817700044c240b980022bba05bc00115bd02ae0008c188153000463740a78002331a04ac001198902360008b1e810b0004554407f800230c2039c4df163501c6000869116f5019e06e822480cb000496e40618002282202fc00115150166000861c80a7000457d404d80022d7a021c001191d01060008c15167e15b4601403b800229ac3b18b3e8073000407540359b723a4417f8e94805700044b74029a35e007a013c001192100960008bf880430004392401d9c46185a009c0010025006e00084c2801b08bc05f4009800231e2003c0011781000e64980018002000c003827d02d204141ef82992276002484086a701c23d440de804920f2023c25d84e3001a006c0368a9d214203d4884401b82d209f412187e90325003601280030002001c00486a702d20a6413e913b210203840de907909c612ec08283df0042121c1f887071e42018405d826d0019002600e80270d920074013828b020a09b4015801d004e00a40328003000e00040b480090532006c0108bd103422e9c3b780728053009c136801d05160414014802b9e3a423a014c003000e00040b480090532006c4964027803a00960828025051e) (ReplayFast.packedGroup 6 0x1b7433686d90d26010c02683970cbe017400cc3b10011005e0038193004a005c015400f804a00ac0038193006e003c00bc0530032017a007c037000e063c45f80170066103c0158193001e170c1098035007901260138015802a013201ecdb900ae018201ac1a50ea1003e41d874b001e3a5474b80671d2500ce272840f052e00cc3a58035007a020c1114035a18e47ba019c5cb042606fc0194007800e00d41d9844b005d001e26e8035004e0314015818d23c200d42dd82970dfe156c0c791ef044a022c27d845d066e042c02480550512001c0b880b90d7a1364025814080ab09b415286d70db21aec34981ab0766068a01fc05d0bd500d601a802a806f063c65c803680533aa475780631b8d00761418070803346ec3964015817a0092006c51f005a0094021802716220354001400186c605b40158077031a00040158363002a006400680cf007e03aa00cc0f5007e04b2006c18d06c600040158015001a021c11b8e02802b00041b1835100c20064012818d0056007433f809d011600a400a86d90d2601540b64015802a0132014c18f034d007634b86dd00aa048405280b880330d8c000818d00560d440b48019013a19f434987b500aa009c09680b3018500661b1816d01160634000802b06c6006409a92f10532020200cc02b031a007c8b0869b0eba1a4c36c8169011611c4000806105263de429c805b004e00640898f3d076a04a200cc49320560ed404a40018002126409b802b06c6147c04380751c16006429c853f1c1e383421f841b00f21c8c187830b044e36647028e0708ea37ca00cc00106c6021c01580751c2500060c68000801f45bc29c91ee8003003c28f802d005612640ae83b5003a00046ac400f801e126431b8295002e22fc2ab803d02ba057c00c825d024e032403480890052074c19b86410312061c0c84029827200a2007c02b003e12641b180850c6e0a54127818f0222155c0ae84410196069c093812507920f7401282a50dae1b6478f8693015218c431790a509f61674021800f066e05ac09c8814811314e475083b50325021628f802d031e0ed400e4081810e05a43d44023824603cc37c80fc800b011c0664001823e147c016801d07d21f1c2c480230252031c0968005000201cc10f402382d2063428f802d003a11c43088193003e008c0ad800725b2209489b90b90db2157c0c1816d09763d1c129811a8047063428f802d003a02140b48471011e42c43088193003e15a401193051e7a091c3ab875b0d8219bc0f6819501be020400240858a3e00b430881550046043a00ec6110326063400e812902aa0254087828b260a013c157818280ff0ecc03ec15b0d7a051203dc06500ba14b203cc2ef08f1015e02b807e80cf0bdc03f406385ea01fa02ec46d00fd01569338100801f0a540074035808e190c028401b8226055c3e58142802301440154007850e0a240ad803700f5001601580130a3e006c03f8363000200441f485892412064c016861100563fbc00283b103063b6a002c51f005a18441d881831c2e026c6e940018a3e01b400084bb153a00b2000c01b00fe0eac000801b00fe0d8c28f819f1eea00d42e9800505a200b400383090c223b043268ded1d1e3c1c20d8118800b000400d807f06c6001402a401180f20172002c011000a11da02ad019254e0bb201ac3e9037e1622000c01b00fe00d402a80330056004c084800100ce0fa42c48fef0762067202ec19300cd015600d83ab00fd00d600d807f06c612642a691d90a3e01f4016401b8036018c02e82ef006a021402a408189ca065c04081850031021604882990a6e1a7c33980b70a8e098c19883410731017675085410a3e00b40318091019201f42c48db91d2e0bec749839f00b901f6308864c80f318440164067800e0daa031d1870222147c015802d031e004c00180bf00860134147889e80ab3a546dc82f91d25011e28f8611005a133402384e309c2133c26d829500ce0cdc06d81270206018a023c649099a011c2a48545092a125c02a8da700c6120424680470c921974936857504aa1112031c087005601d46fe800d0076380c11b80eb00fa033a02ac64900c60d92023c6490c22147c02a802d084a133402384950902125c29781a9010a01e420e805b096a1472042c0470c9217fc32e40798056369c7d0808700ea00347028e091c1a37f418f803b1c0608dc067404780aa19242a686110a3e00b426d84cf01ba138c27080550c92180c2ba802b010e01d418184171c0e38447058e011c12380c02382f70e990156308851f005a0154324876924da094c12885f3044501561da86490cba0d92025c04b012500e61d98132803b00ac00e801302b6176c0bf81570a3e05f431c802c803b176c015801302fe147c016801d0ad2013200ec5db005605fc28f802d0026007c0c98039074e0444412801d015500e630888250199007e139826d02250036090803f024500062708013026a0094000800d0c920ae43c585bd0276197401c825104aa05f42af8575053e1b6434980550c0e01e4070878d003e12042a1835106c6021407880d106be039a042c039053e1b74356867f0dae1b140cc815100ae027c050808b1f7e0704088810b08c216ac0a68ec1042e05ec0e2812280f304d407680a3033204341648e76801b0f6403c8cb90556003203cc0130002)) (q (ReplayFast.packedGroup 5 0x2c001c0250026013402880030ca6004c000800500fe054a002c05100060084329826d0222031411592d90db21a4c32f813d04da08ac96c86d91e421a4c36b86c5050e07143029035228a1bfc94c919301a61acc2b1856f097a02bc056806f000a02d40188661022e059c2d6806a800b02bc2b78563038a09b414386050d66086407c85ad0d61000e062818d00a2000c3218193054e1b6c33586d90d26000402680bf0086197c00483a70222169c1d8803e8007063400f800100a219440be82a50db21a4c00181070cbe00e2001c18d003e00040be82a50db21a4c0288651009a02fc32f804f02220e940044001800e005c01580030326063400f861102fe00041d3800d0221000e1d98001800200ac003817f075a0004008811100560634003817f003e009400182251eea001400c40038b3a000c1f1828b1e3a4342002c02b002203141da86010bfa01941b48eb11d5636fc75b84111c5900060c6804d0a3e000402c802c80030094000818d003e0014005804d0326069c14f86d90d26197c004400b808e005a002c18d0002047c002800b020e04cc06b865f080e08dc34a82470d8207bc3618095008e029a005c005031a00ac00f828b002e011c0c9829f0db21a4c06187950016197c8ed80f28017441c0914005823e063401581130286197c34a869b0d821d740028143031a044c058801f0326010409481f11e7a037c01d841f026100060c6802b0a3e000400383ad005a064c07786110306003a000c18d07d20a74305851f000e00b430880270c8e45dc0e4917522de356400081350016007404b818e8003147c0c68007005a006c0c681110056001c28f802d004e45dc308801f09f20a7c36c86930186068c883919300da000401140278c2200ac0c9818301de003e412807c80030634272851f001e00b430880270692000401782891982060c32383ad01d200a2013c18d09ca009c82f8196804f147c007802d0c22063403981c9032603bc0c1817280430eb432940199d2639241ca85f71d3d005e013818d009a1af402483b30011001e01580070326003c01282a70db21a4c933816c801f0094003802b031a064c00780c5054e1b6436e86930cda005c0108019047e026427d852b0756011200cc111000e0094015818d001e064c15386d90d26005c010819f0db619ac36e866d018a18a402180c1009a006402e803f00f614ac22385a10bda12a42b582b68033001c0c98025054e1b64349818d0031008601080c4802f001c0c980250056003c15386d90d2603140c680170043019400cc04d0cbe006200bc00f000e00ac01080171e7e157c0628193031a009415386db0cd6) (ReplayFast.packedGroup 0 0x56004c00280030a3e000400a802c800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29901 : (runProg 6 (evenMask 217) (s29901,get4 s29901 0) p29901).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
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
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h46 h64 h76 h79 h80 h88 h103 h108
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u78 := (R u14 Z671 14)
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u72 := (R u80 (R u79 (R u76 Z808 76) 79) 80)
  have u96 := (R u80 (R u79 (R u76 Z809 76) 79) 80)
  have u112 := (R u80 (R u79 (R u76 Z810 76) 79) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s29901 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4462,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1359 u74 74) u92 92),Z5388,(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R u113 Z2509 113),(R (R (R Z5731 u39 39) u96 96) u103 103),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u108 Z3095 108),(R (R Z6959 u24 24) u88 88),(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩,⟨⟨Z292,(R (R (R Z4631 u39 39) u103 103) u112 112),Z292,Z292⟩,⟨(R u93 Z1535 93),(R Z5476 u112 112),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2659,(R (R Z5822 u39 39) u103 103),Z2659,Z2659⟩,⟨Z3399,(R (R (R Z7577 u24 24) u64 64) u88 88),Z3399,Z3399⟩⟩,⟨⟨Z930,(R (R Z4815 u72 72) u96 96),Z930,Z930⟩,⟨Z1834,(R (R Z5564 u39 39) u103 103),Z1834,Z1834⟩,⟨Z2805,(R (R Z6232 u64 64) u74 74),Z2805,Z2805⟩,⟨Z3735,(R Z7816 u64 64),Z3735,Z3735⟩⟩,⟨⟨(R Z1118 u24 24),(R Z4888 u72 72),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z2156,Z5648,Z2156,Z2156⟩,⟨Z2984,Z6660,Z2984,Z2984⟩,(R Z4022 u72 72)⟩⟩,⟨⟨⟨Z35,Z4506,Z35,Z35⟩,⟨(R Z1408 u92 92),(R Z5408 u112 112),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u49 Z2527 49),(R Z5751 u96 96),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3206,(R (R (R Z7107 u24 24) u88 88) u92 92),Z3206,Z3206⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4656 u112 112),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5498,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨Z2677,(R Z5838 u112 112),Z2677,Z2677⟩,⟨Z3498,(R (R (R (R Z7642 u24 24) u64 64) u88 88) u92 92),Z3498,Z3498⟩⟩,⟨⟨Z968,(R Z4835 u72 72),Z968,Z968⟩,⟨Z1937,Z5582,Z1937,Z1937⟩,⟨Z2841,Z6412,Z2841,Z2841⟩,Z3795⟩,⟨⟨Z1160,Z5324,Z1160,Z1160⟩,⟨(R Z2241 u75 75),(R (R Z5672 u39 39) u103 103),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3002,(R (R Z6755 u68 68) u74 74),Z3002,Z3002⟩,(R Z4294 u112 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4548 u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1437 u12 12),Z5434,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u49 Z2577 49),(R Z5774 u112 112),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3263,(R (R Z7291 u64 64) u74 74),Z3263,Z3263⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R Z4708 u112 112),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨Z1736,Z5519,Z1736,Z1736⟩,⟨Z2748,(R Z5865 u112 112),Z2748,Z2748⟩,⟨Z3566,(R (R Z7680 u24 24) u88 88),Z3566,Z3566⟩⟩,⟨⟨Z998,(R (R Z4852 u72 72) u96 96),Z998,Z998⟩,⟨Z1967,(R Z5605 u96 96),Z1967,Z1967⟩,⟨Z2883,(R (R Z6480 u24 24) u88 88),Z2883,Z2883⟩,Z3854⟩,⟨⟨Z1200,Z5348,Z1200,Z1200⟩,⟨(R u109 Z2314 109),(R Z5693 u112 112),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3037,(R (R (R Z6823 u24 24) u68 68) u88 88),Z3037,Z3037⟩,Z4344⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4602 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1495 93),Z5451,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2616 113),Z5801,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3325,(R (R Z7489 u24 24) u88 88),Z3325,Z3325⟩⟩,⟨⟨Z894,(R Z4798 u72 72),Z894,Z894⟩,⟨(R Z1791 u39 39),(R Z5539 u96 96),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2774,(R Z6020 u68 68),Z2774,Z2774⟩,⟨Z3619,(R (R Z7722 u64 64) u92 92),Z3619,Z3619⟩⟩,⟨⟨Z1042,(R (R Z4871 u72 72) u112 112),Z1042,Z1042⟩,⟨Z2050,(R (R Z5628 u39 39) u103 103),Z2050,Z2050⟩,⟨Z2947,Z6548,Z2947,Z2947⟩,Z3881⟩,⟨⟨Z1317,(R Z5370 u96 96),Z1317,Z1317⟩,⟨(R u45 Z2385 45),(R (R Z5712 u96 96) u112 112),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3061,(R Z6857 u68 68),Z3061,Z3061⟩,(R Z4404 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4470 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1369,(R (R (R Z5392 u39 39) u103 103) u112 112),Z1369,Z1369⟩,⟨(R u113 Z2513 113),(R Z5736 u96 96),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6974 u24 24) u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R (R Z4636 u39 39) u103 103),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R u29 Z1555 29),(R (R Z5482 u39 39) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2663,(R (R Z5826 u39 39) u103 103),Z2663,Z2663⟩,⟨Z3424,Z7609,Z3424,Z3424⟩⟩,⟨⟨Z934,(R Z4822 u72 72),Z934,Z934⟩,⟨Z1847,Z5568,Z1847,Z1847⟩,⟨Z2817,(R Z6256 u75 75),Z2817,Z2817⟩,⟨Z3760,(R Z7847 u64 64),Z3760,Z3760⟩⟩,⟨⟨Z1131,(R Z4900 u72 72),Z1131,Z1131⟩,⟨(R u108 Z2165 108),(R Z5653 u96 96),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2989,Z6680,Z2989,Z2989⟩,(R Z4040 u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4520 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1412 u75 75),Z5416,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u113 Z2549 113),Z5758,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3211,(R Z7125 u92 92),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z452 65),Z4672,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5502 u112 112),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2682 49),(R Z5845 u112 112),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3506,(R (R (R Z7651 u24 24) u64 64) u88 88),Z3506,Z3506⟩⟩,⟨⟨Z979,(R Z4839 u72 72),Z979,Z979⟩,⟨(R Z1946 u46 46),Z5588,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R (R Z2864 u24 24) u64 64),Z6432,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,Z3811⟩,⟨⟨(R Z1170 u24 24),Z5330,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u108 Z2276 108),Z5677,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3012,(R (R (R Z6794 u24 24) u68 68) u88 88),Z3012,Z3012⟩,Z4320⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4560 u39 39) u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1474 29),(R Z5438 u112 112),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2588 49),Z5783,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3301,(R (R (R (R Z7332 u24 24) u75 75) u88 88) u92 92),Z3301,Z3301⟩⟩,⟨⟨(R u80 (R u79 Z759 79) 80),Z4730,(R u80 (R u79 Z759 79) 80),(R u80 (R u79 Z759 79) 80)⟩,⟨Z1751,(R (R Z5524 u39 39) u103 103),Z1751,Z1751⟩,⟨Z2757,Z5871,Z2757,Z2757⟩,⟨Z3581,(R (R (R Z7687 u24 24) u64 64) u88 88),Z3581,Z3581⟩⟩,⟨⟨Z1005,(R (R Z4857 u72 72) u96 96),Z1005,Z1005⟩,⟨Z1973,(R Z5612 u112 112),Z1973,Z1973⟩,⟨(R Z2890 u88 88),(R (R (R Z6492 u24 24) u64 64) u88 88),(R Z2890 u88 88),(R Z2890 u88 88)⟩,Z3861⟩,⟨⟨(R u29 Z1267 29),Z5353,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2319 109),(R Z5698 u112 112),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3043,(R (R Z6829 u68 68) u92 92),Z3043,Z3043⟩,Z4354⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4612,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1501 29),(R (R (R Z5456 u39 39) u96 96) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2633,(R Z5807 u112 112),Z2633,Z2633⟩,⟨Z3331,(R (R Z7506 u24 24) u88 88),Z3331,Z3331⟩⟩,⟨⟨Z906,(R (R Z4802 u72 72) u96 96),Z906,Z906⟩,⟨(R Z1814 u103 103),(R Z5546 u112 112),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2778,(R (R Z6056 u24 24) u88 88),Z2778,Z2778⟩,⟨Z3637,(R Z7740 u64 64),Z3637,Z3637⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4875 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u112 112),(R Z5633 u112 112),(R (R (R Z2081 u72 72) u103 103) u112 112),(R (R (R Z2081 u72 72) u103 103) u112 112)⟩,⟨Z2959,Z6564,Z2959,Z2959⟩,Z3886⟩,⟨⟨Z1327,(R (R Z5374 u39 39) u103 103),Z1327,Z1327⟩,⟨(R u109 (R u79 Z2424 79) 109),(R (R (R Z5717 u39 39) u96 96) u103 103),(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,⟨(R (R Z3075 u44 44) u64 64),(R (R Z6873 u64 64) u68 68),(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩,(R (R Z4438 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4486,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1376,(R (R Z5396 u39 39) u103 103),Z1376,Z1376⟩,⟨(R u113 Z2517 113),(R Z5740 u96 96),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3158,(R (R Z6980 u24 24) u88 88),Z3158,Z3158⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4644 u39 39) u103 103),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u29 Z1568 29),(R (R Z5486 u39 39) u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2667,(R (R (R Z5830 u39 39) u103 103) u112 112),Z2667,Z2667⟩,⟨Z3451,(R (R (R Z7633 u24 24) u88 88) u92 92),Z3451,Z3451⟩⟩,⟨⟨Z945,(R Z4826 u72 72),Z945,Z945⟩,⟨(R u108 Z1861 108),(R Z5572 u112 112),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2828,(R Z6284 u75 75),Z2828,Z2828⟩,Z3764⟩,⟨⟨Z1141,Z5314,Z1141,Z1141⟩,⟨(R Z2187 u74 74),(R (R Z5658 u96 96) u112 112),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z2993,Z6704,Z2993,Z2993⟩,Z4258⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4524 u39 39) u96 96) u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1418,(R Z5426 u112 112),Z1418,Z1418⟩,⟨(R u113 Z2553 113),(R (R (R Z5763 u39 39) u103 103) u112 112),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R Z3235 u64 64),(R (R (R (R Z7237 u24 24) u64 64) u74 74) u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u14 Z478 14),Z4686,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5508,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2714 113),Z5851,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3521,(R (R Z7661 u24 24) u88 88),Z3521,Z3521⟩⟩,⟨⟨Z985,(R (R Z4844 u72 72) u112 112),Z985,Z985⟩,⟨Z1956,Z5592,Z1956,Z1956⟩,⟨Z2868,(R Z6448 u64 64),Z2868,Z2868⟩,Z3823⟩,⟨⟨Z1186,Z5339,Z1186,Z1186⟩,⟨(R u108 (R u76 Z2283 76) 108),(R (R (R Z5682 u39 39) u103 103) u112 112),(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z3023,(R (R (R Z6806 u24 24) u68 68) u88 88),Z3023,Z3023⟩,Z4330⟩⟩,⟨⟨⟨Z147,Z4584,Z147,Z147⟩,⟨(R u93 Z1484 93),Z5442,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2602 113),(R (R Z5790 u39 39) u103 103),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨(R (R Z3315 u96 96) u112 112),(R (R (R Z7341 u24 24) u75 75) u88 88),(R (R Z3315 u96 96) u112 112),(R (R Z3315 u96 96) u112 112)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4787 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1760,Z5528,Z1760,Z1760⟩,⟨Z2763,(R Z5980 u68 68),Z2763,Z2763⟩,⟨Z3594,(R (R Z7696 u64 64) u92 92),Z3594,Z3594⟩⟩,⟨⟨(R Z1015 u24 24),(R Z4861 u72 72),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z2030,Z5619,Z2030,Z2030⟩,⟨(R u113 Z2921 113),(R Z6520 u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3873⟩,⟨⟨(R u93 Z1292 93),(R Z5358 u112 112),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2325 109),Z5703,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3047,(R (R Z6834 u68 68) u92 92),Z3047,Z3047⟩,Z4371⟩⟩,⟨⟨⟨(R u14 Z255 14),(R (R Z4621 u39 39) u103 103),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u29 Z1505 29),(R Z5463 u96 96),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2647,Z5813,Z2647,Z2647⟩,⟨Z3339,(R Z7520 u92 92),Z3339,Z3339⟩⟩,⟨⟨Z921,(R Z4806 u72 72),Z921,Z921⟩,⟨Z1819,Z5555,Z1819,Z1819⟩,⟨Z2782,(R Z6180 u74 74),Z2782,Z2782⟩,⟨Z3644,(R Z7758 u64 64),Z3644,Z3644⟩⟩,⟨⟨(R u93 Z1083 93),(R (R (R Z4879 u39 39) u72 72) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z2110 109),(R Z5638 u112 112),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2965,Z6592,Z2965,Z2965⟩,(R Z4003 u72 72)⟩,⟨⟨Z1333,Z5378,Z1333,Z1333⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R Z5722 u96 96),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3080,(R Z6903 u74 74),Z3080,Z3080⟩,Z4446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4496 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1383,Z5401,Z1383,Z1383⟩,⟨Z2522,(R (R Z5746 u96 96) u112 112),Z2522,Z2522⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R Z6991 u64 64) u92 92),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z360,Z4650,Z360,Z360⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5491,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨Z2673,(R (R Z5834 u39 39) u103 103),Z2673,Z2673⟩,⟨Z3456,(R (R (R Z7638 u24 24) u88 88) u92 92),Z3456,Z3456⟩⟩,⟨⟨Z959,(R (R (R Z4830 u39 39) u72 72) u103 103),Z959,Z959⟩,⟨(R u109 Z1906 109),(R Z5577 u112 112),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2837 u103 103),(R Z6360 u92 92),(R Z2837 u103 103),(R Z2837 u103 103)⟩,Z3773⟩,⟨⟨(R Z1145 u88 88),(R (R Z5319 u39 39) u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u108 Z2217 108),(R Z5662 u96 96),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2997,(R (R (R Z6719 u24 24) u68 68) u88 88),Z2997,Z2997⟩,Z4278⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),(R (R Z4536 u96 96) u112 112),(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨Z1426,Z5430,Z1426,Z1426⟩,⟨(R u113 Z2557 113),(R (R Z5767 u39 39) u103 103),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3258,(R Z7249 u74 74),Z3258,Z3258⟩⟩,⟨⟨(R (R Z534 u12 12) u15 15),(R Z4698 u112 112),(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5515,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2731,(R Z5856 u112 112),Z2731,Z2731⟩,⟨Z3531,(R (R Z7665 u24 24) u88 88),Z3531,Z3531⟩⟩,⟨⟨Z991,(R Z4848 u72 72),Z991,Z991⟩,⟨Z1962,(R Z5598 u96 96),Z1962,Z1962⟩,⟨Z2874,(R (R Z6460 u24 24) u88 88),Z2874,Z2874⟩,Z3830⟩,⟨⟨(R Z1196 u88 88),Z5343,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u45 Z2302 45),(R Z5688 u112 112),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3031,(R (R (R (R Z6818 u24 24) u68 68) u88 88) u92 92),Z3031,Z3031⟩,(R (R Z4338 u39 39) u103 103)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4596,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u93 Z1489 93),(R (R Z5446 u39 39) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2612 113),(R (R Z5794 u39 39) u103 103),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3319,(R Z7374 u75 75),Z3319,Z3319⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4791 u39 39) u72 72) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1765,(R Z5533 u96 96),Z1765,Z1765⟩,⟨Z2770,(R Z5996 u68 68),Z2770,Z2770⟩,⟨Z3615,(R Z7706 u92 92),Z3615,Z3615⟩⟩,⟨⟨(R (R Z1038 u68 68) u88 88),(R Z4866 u72 72),(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨Z2046,Z5624,Z2046,Z2046⟩,⟨(R u113 Z2934 113),(R (R Z6531 u64 64) u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3877⟩,⟨⟨Z1307,(R Z5363 u96 96),Z1307,Z1307⟩,⟨(R u109 Z2363 109),Z5707,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3051,(R Z6840 u68 68),Z3051,Z3051⟩,Z4386⟩⟩,⟨⟨⟨Z263,(R (R Z4627 u39 39) u103 103),Z263,Z263⟩,⟨(R u29 Z1509 29),Z5471,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2651,(R (R (R Z5818 u39 39) u103 103) u112 112),Z2651,Z2651⟩,⟨Z3357,(R (R Z7570 u24 24) u88 88),Z3357,Z3357⟩⟩,⟨⟨Z925,(R Z4811 u72 72),Z925,Z925⟩,⟨Z1825,(R (R Z5560 u39 39) u103 103),Z1825,Z1825⟩,⟨Z2786,(R Z6196 u74 74),Z2786,Z2786⟩,⟨Z3710,(R Z7786 u64 64),Z3710,Z3710⟩⟩,⟨⟨Z1102,(R (R Z4884 u72 72) u112 112),Z1102,Z1102⟩,⟨(R u109 Z2122 109),(R Z5644 u112 112),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2978,Z6612,Z2978,Z2978⟩,(R Z4016 u72 72)⟩,⟨⟨(R Z1355 u92 92),Z5383,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u49 Z2505 49),(R (R (R (R Z5727 u39 39) u96 96) u103 103) u112 112),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u108 Z3086 108),(R Z6909 u74 74),(R u108 Z3086 108),(R u108 Z3086 108)⟩,(R Z4451 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4464,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1360,Z5389,Z1360,Z1360⟩,⟨(R u113 Z2510 113),(R (R Z5733 u96 96) u112 112),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3100 u92 92),(R (R (R Z6971 u24 24) u88 88) u92 92),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R (R Z4632 u39 39) u103 103) u112 112),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5478,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2660,(R (R (R Z5823 u39 39) u103 103) u112 112),Z2660,Z2660⟩,⟨Z3413,(R Z7583 u92 92),Z3413,Z3413⟩⟩,⟨⟨Z931,(R Z4817 u72 72),Z931,Z931⟩,⟨Z1837,(R (R Z5565 u39 39) u103 103),Z1837,Z1837⟩,⟨(R Z2810 u39 39),(R Z6244 u75 75),(R Z2810 u39 39),(R Z2810 u39 39)⟩,⟨Z3756,(R Z7817 u64 64),Z3756,Z3756⟩⟩,⟨⟨(R Z1119 u24 24),(R (R Z4895 u72 72) u112 112),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R (R Z2157 u44 44) u46 46),Z5650,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z2985,Z6664,Z2985,Z2985⟩,(R Z4024 u72 72)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4508,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1409 u75 75) u92 92),(R Z5409 u112 112),(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R u49 Z2528 49),(R Z5752 u96 96),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3207,(R (R Z7110 u24 24) u88 88),Z3207,Z3207⟩⟩,⟨⟨Z406,Z4662,Z406,Z406⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5499 u112 112),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2678,Z5842,Z2678,Z2678⟩,⟨Z3500,(R (R Z7643 u24 24) u88 88),Z3500,Z3500⟩⟩,⟨⟨Z969,(R Z4836 u72 72),Z969,Z969⟩,⟨Z1940,Z5583,Z1940,Z1940⟩,⟨Z2843,Z6416,Z2843,Z2843⟩,Z3799⟩,⟨⟨Z1161,Z5325,Z1161,Z1161⟩,⟨(R u108 Z2270 108),Z5673,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3005,(R (R Z6756 u68 68) u74 74),Z3005,Z3005⟩,(R Z4296 u112 112)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4550 u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1468 29),(R (R Z5435 u39 39) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2578 49),(R Z5779 u112 112),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3291,(R (R (R Z7320 u24 24) u75 75) u88 88),Z3291,Z3291⟩⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),Z4709,(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46)⟩,⟨Z1737,Z5520,Z1737,Z1737⟩,⟨Z2749,(R Z5866 u112 112),Z2749,Z2749⟩,⟨Z3569,(R (R (R Z7681 u24 24) u64 64) u88 88),Z3569,Z3569⟩⟩,⟨⟨Z999,(R (R (R Z4854 u72 72) u96 96) u112 112),Z999,Z999⟩,⟨Z1969,(R Z5606 u96 96),Z1969,Z1969⟩,⟨Z2887,(R (R Z6484 u24 24) u88 88),Z2887,Z2887⟩,Z3857⟩,⟨⟨Z1254,Z5350,Z1254,Z1254⟩,⟨(R u109 Z2315 109),Z5694,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3038,(R (R (R Z6825 u24 24) u68 68) u88 88),Z3038,Z3038⟩,Z4347⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4603 u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1497 93),Z5452,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2617 113),(R Z5802 u112 112),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3326,Z7496,Z3326,Z3326⟩⟩,⟨⟨Z900,(R Z4799 u72 72),Z900,Z900⟩,⟨Z1811,(R Z5540 u96 96),Z1811,Z1811⟩,⟨Z2775,(R Z6024 u68 68),Z2775,Z2775⟩,⟨Z3620,(R (R Z7731 u64 64) u92 92),Z3620,Z3620⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4872 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2068,(R (R Z5629 u39 39) u103 103),Z2068,Z2068⟩,⟨Z2953,Z6552,Z2953,Z2953⟩,Z3882⟩,⟨⟨Z1321,(R Z5371 u96 96),Z1321,Z1321⟩,⟨(R u45 Z2394 45),(R Z5714 u96 96),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3067,(R Z6860 u68 68),Z3067,Z3067⟩,Z4422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4476,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1370,(R (R Z5393 u39 39) u103 103),Z1370,Z1370⟩,⟨(R u113 Z2514 113),(R Z5737 u96 96),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z6976 u24 24) u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z300,(R (R Z4639 u39 39) u103 103),Z300,Z300⟩,⟨(R u29 Z1557 29),(R (R (R Z5483 u39 39) u103 103) u112 112),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2664,(R (R Z5827 u39 39) u103 103),Z2664,Z2664⟩,⟨Z3427,(R Z7611 u64 64),Z3427,Z3427⟩⟩,⟨⟨Z936,(R Z4823 u72 72),Z936,Z936⟩,⟨(R u108 Z1849 108),Z5569,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2818,(R Z6272 u75 75),Z2818,Z2818⟩,⟨Z3761,(R Z7852 u64 64),Z3761,Z3761⟩⟩,⟨⟨Z1138,(R Z4901 u72 72),Z1138,Z1138⟩,⟨(R u108 Z2173 108),(R Z5654 u96 96),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z2990,(R Z6688 u64 64),Z2990,Z2990⟩,(R Z4044 u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4521 u39 39) u96 96) u103 103),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1414,Z5418,Z1414,Z1414⟩,⟨(R u113 Z2550 113),Z5759,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R Z3232 u64 64),(R (R (R (R Z7227 u24 24) u74 74) u88 88) u92 92),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R (R Z455 u74 74) u75 75) u77 77),(R Z4676 u112 112),(R (R (R Z455 u74 74) u75 75) u77 77),(R (R (R Z455 u74 74) u75 75) u77 77)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5503,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2688 49),(R Z5846 u112 112),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3508,(R (R Z7652 u24 24) u88 88),Z3508,Z3508⟩⟩,⟨⟨Z980,(R Z4840 u72 72),Z980,Z980⟩,⟨Z1951,Z5589,Z1951,Z1951⟩,⟨(R (R Z2865 u24 24) u64 64),Z6436,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩,Z3813⟩,⟨⟨(R Z1171 u24 24),(R (R Z5332 u39 39) u103 103),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u108 (R u76 Z2277 76) 108),Z5679,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨Z3018,(R (R Z6795 u68 68) u92 92),Z3018,Z3018⟩,Z4322⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4568,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1476 29),Z5439,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u49 Z2589 49),Z5786,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨(R Z3311 u112 112),(R (R (R Z7334 u24 24) u75 75) u88 88),(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩,⟨⟨(R u79 (R (R Z776 u75 75) u77 77) 79),Z4732,(R u79 (R (R Z776 u75 75) u77 77) 79),(R u79 (R (R Z776 u75 75) u77 77) 79)⟩,⟨Z1755,Z5525,Z1755,Z1755⟩,⟨Z2758,Z5872,Z2758,Z2758⟩,⟨Z3586,(R Z7688 u92 92),Z3586,Z3586⟩⟩,⟨⟨Z1009,(R (R Z4858 u72 72) u96 96),Z1009,Z1009⟩,⟨Z1974,Z5613,Z1974,Z1974⟩,⟨(R Z2891 u88 88),(R Z6496 u92 92),(R Z2891 u88 88),(R Z2891 u88 88)⟩,Z3864⟩,⟨⟨(R u93 Z1281 93),Z5354,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2320 109),(R Z5699 u112 112),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3044,(R (R Z6830 u68 68) u92 92),Z3044,Z3044⟩,Z4360⟩⟩,⟨⟨⟨(R Z244 u77 77),Z4616,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u29 Z1502 29),(R (R Z5459 u96 96) u112 112),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2635,(R Z5808 u112 112),Z2635,Z2635⟩,⟨Z3333,(R (R (R Z7511 u24 24) u64 64) u88 88),Z3333,Z3333⟩⟩,⟨⟨Z907,(R Z4803 u72 72),Z907,Z907⟩,⟨Z1815,Z5548,Z1815,Z1815⟩,⟨Z2779,Z6080,Z2779,Z2779⟩,⟨Z3639,Z7742,Z3639,Z3639⟩⟩,⟨⟨(R u93 Z1076 93),(R (R (R Z4876 u39 39) u72 72) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z2082 u72 72) u112 112),Z5635,(R (R Z2082 u72 72) u112 112),(R (R Z2082 u72 72) u112 112)⟩,⟨Z2961,(R Z6568 u64 64),Z2961,Z2961⟩,Z3915⟩,⟨⟨Z1328,Z5375,Z1328,Z1328⟩,⟨(R (R (R Z2456 u44 44) u46 46) u64 64),(R Z5718 u96 96),(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨(R (R Z3077 u44 44) u64 64),(R (R Z6882 u64 64) u68 68),(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩,(R (R Z4440 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4491,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1380,(R Z5398 u112 112),Z1380,Z1380⟩,⟨(R u113 Z2518 113),(R (R Z5743 u96 96) u112 112),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R (R Z6981 u24 24) u64 64) u88 88),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4646 u39 39) u103 103),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1590 93),(R (R Z5487 u39 39) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2669,(R (R (R Z5831 u39 39) u103 103) u112 112),Z2669,Z2669⟩,⟨Z3452,(R (R (R Z7634 u24 24) u88 88) u92 92),Z3452,Z3452⟩⟩,⟨⟨Z953,(R (R Z4827 u72 72) u96 96),Z953,Z953⟩,⟨(R Z1867 u68 68),Z5573,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2831,(R Z6288 u75 75),Z2831,Z2831⟩,Z3765⟩,⟨⟨(R Z1142 u88 88),Z5315,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2189,(R Z5659 u96 96),Z2189,Z2189⟩,⟨Z2994,(R Z6708 u64 64),Z2994,Z2994⟩,Z4262⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4528 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1420,Z5427,Z1420,Z1420⟩,⟨(R u113 Z2554 113),(R (R Z5764 u39 39) u103 103),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3242,(R (R Z7240 u74 74) u92 92),Z3242,Z3242⟩⟩,⟨⟨(R Z483 u12 12),Z4687,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5509,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2719 113),Z5852,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3524,(R (R Z7662 u24 24) u88 88),Z3524,Z3524⟩⟩,⟨⟨Z986,(R Z4845 u72 72),Z986,Z986⟩,⟨Z1957,(R Z5593 u112 112),Z1957,Z1957⟩,⟨Z2869,(R (R (R Z6451 u24 24) u88 88) u92 92),Z2869,Z2869⟩,Z3826⟩,⟨⟨Z1190,Z5340,Z1190,Z1190⟩,⟨(R u108 (R u76 Z2284 76) 108),(R (R Z5684 u39 39) u103 103),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3026,(R Z6809 u68 68),Z3026,Z3026⟩,Z4332⟩⟩,⟨⟨⟨Z148,Z4588,Z148,Z148⟩,⟨(R u93 Z1485 93),(R Z5443 u96 96),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2603 113),(R (R (R Z5791 u39 39) u103 103) u112 112),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨(R (R Z3316 u96 96) u112 112),(R (R (R (R Z7342 u24 24) u64 64) u75 75) u88 88),(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4788 u72 72) u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1761,Z5529,Z1761,Z1761⟩,⟨Z2764,(R (R (R Z5984 u24 24) u68 68) u88 88),Z2764,Z2764⟩,⟨Z3595,(R Z7697 u92 92),Z3595,Z3595⟩⟩,⟨⟨Z1019,(R (R Z4863 u72 72) u112 112),Z1019,Z1019⟩,⟨Z2041,(R Z5620 u112 112),Z2041,Z2041⟩,⟨(R u113 Z2927 113),(R Z6524 u92 92),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3874⟩,⟨⟨(R u93 Z1293 93),Z5360,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z5704,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3048,(R (R Z6836 u68 68) u92 92),Z3048,Z3048⟩,Z4375⟩⟩,⟨⟨⟨(R u14 Z258 14),(R (R Z4622 u39 39) u103 103),(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z5465 u39 39) u103 103),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨Z2648,Z5815,Z2648,Z2648⟩,⟨Z3351,(R (R Z7521 u64 64) u92 92),Z3351,Z3351⟩⟩,⟨⟨Z922,(R (R Z4808 u72 72) u112 112),Z922,Z922⟩,⟨Z1821,Z5556,Z1821,Z1821⟩,⟨Z2783,(R (R (R Z6187 u24 24) u74 74) u88 88),Z2783,Z2783⟩,⟨Z3649,Z7770,Z3649,Z3649⟩⟩,⟨⟨Z1091,(R (R (R Z4880 u39 39) u72 72) u103 103),Z1091,Z1091⟩,⟨(R u109 Z2115 109),Z5640,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2970,Z6596,Z2970,Z2970⟩,(R (R Z4006 u72 72) u96 96)⟩,⟨⟨Z1342,Z5379,Z1342,Z1342⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R Z5724 u96 96),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩,⟨(R u108 Z3081 108),(R (R (R Z6905 u24 24) u74 74) u88 88),(R u108 Z3081 108),(R u108 Z3081 108)⟩,Z4447⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4498,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1401,Z5402,Z1401,Z1401⟩,⟨(R u49 Z2523 49),(R Z5747 u96 96),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3195,Z6993,Z3195,Z3195⟩⟩,⟨⟨Z366,Z4651,Z366,Z366⟩,⟨(R u93 Z1594 93),Z5492,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2674,(R (R Z5835 u39 39) u103 103),Z2674,Z2674⟩,⟨Z3458,(R (R (R Z7639 u24 24) u88 88) u92 92),Z3458,Z3458⟩⟩,⟨⟨Z960,(R Z4831 u72 72),Z960,Z960⟩,⟨(R Z1920 u103 103),(R Z5578 u112 112),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2838 u103 103),Z6392,(R Z2838 u103 103),(R Z2838 u103 103)⟩,Z3774⟩,⟨⟨Z1146,Z5321,Z1146,Z1146⟩,⟨(R u108 Z2218 108),(R Z5667 u112 112),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z2998,(R Z6725 u68 68),Z2998,Z2998⟩,Z4280⟩⟩,⟨⟨⟨Z88,(R Z4538 u96 96),Z88,Z88⟩,⟨Z1428,Z5431,Z1428,Z1428⟩,⟨(R u113 Z2558 113),(R Z5769 u112 112),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3259,(R Z7257 u74 74),Z3259,Z3259⟩⟩,⟨⟨(R (R Z535 u12 12) u15 15),(R Z4700 u112 112),(R (R Z535 u12 12) u15 15),(R (R Z535 u12 12) u15 15)⟩,⟨Z1712,(R Z5516 u112 112),Z1712,Z1712⟩,⟨Z2734,Z5859,Z2734,Z2734⟩,⟨Z3536,(R (R (R Z7666 u24 24) u64 64) u88 88),Z3536,Z3536⟩⟩,⟨⟨Z992,(R (R Z4849 u72 72) u96 96),Z992,Z992⟩,⟨Z1963,(R (R (R Z5600 u39 39) u96 96) u103 103),Z1963,Z1963⟩,⟨Z2877,(R (R Z6464 u24 24) u88 88),Z2877,Z2877⟩,Z3842⟩,⟨⟨(R Z1197 u88 88),Z5345,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u45 Z2304 45),Z5689,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3032,(R (R (R Z6819 u24 24) u68 68) u88 88),Z3032,Z3032⟩,(R (R Z4339 u39 39) u103 103)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4599,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u93 Z1490 93),Z5447,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2613 113),(R (R Z5795 u39 39) u103 103),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3320,(R (R Z7376 u64 64) u75 75),Z3320,Z3320⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4795 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1787 u39 39),(R (R (R Z5534 u39 39) u96 96) u103 103),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2771,(R Z6000 u68 68),Z2771,Z2771⟩,⟨Z3616,(R Z7709 u92 92),Z3616,Z3616⟩⟩,⟨⟨(R (R Z1039 u68 68) u92 92),(R Z4867 u72 72),(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨Z2047,(R (R Z5625 u39 39) u103 103),Z2047,Z2047⟩,⟨(R u113 Z2939 113),(R (R Z6532 u64 64) u92 92),(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z3878⟩,⟨⟨Z1309,(R (R (R Z5365 u39 39) u96 96) u103 103),Z1309,Z1309⟩,⟨(R (R Z2381 u78 78) u112 112),(R Z5708 u96 96),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨Z3052,(R (R Z6847 u64 64) u68 68),Z3052,Z3052⟩,(R (R Z4391 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u14 Z264 14),(R (R Z4628 u39 39) u103 103),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5472,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨Z2652,(R (R Z5819 u39 39) u103 103),Z2652,Z2652⟩,⟨Z3359,(R (R Z7572 u24 24) u88 88),Z3359,Z3359⟩⟩,⟨⟨Z926,(R Z4812 u72 72),Z926,Z926⟩,⟨Z1828,(R (R (R Z5561 u39 39) u103 103) u112 112),Z1828,Z1828⟩,⟨Z2787,(R Z6212 u74 74),Z2787,Z2787⟩,⟨Z3715,(R Z7807 u64 64),Z3715,Z3715⟩⟩,⟨⟨Z1114,(R Z4885 u72 72),Z1114,Z1114⟩,⟨(R u109 Z2128 109),(R Z5645 u112 112),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2979,Z6620,Z2979,Z2979⟩,(R (R (R Z4019 u39 39) u72 72) u103 103)⟩,⟨⟨(R (R Z1356 u74 74) u92 92),(R Z5385 u112 112),(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R u113 Z2506 113),(R (R (R Z5728 u39 39) u96 96) u103 103),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3089,(R Z6911 u74 74),Z3089,Z3089⟩,(R Z4452 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4466,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1362,(R (R Z5390 u39 39) u103 103),Z1362,Z1362⟩,⟨(R u113 Z2511 113),(R Z5734 u96 96),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6972 u24 24) u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R Z4634 u39 39) u103 103),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1553,Z5479,Z1553,Z1553⟩,⟨Z2661,(R (R Z5824 u39 39) u103 103),Z2661,Z2661⟩,⟨Z3417,(R Z7586 u92 92),Z3417,Z3417⟩⟩,⟨⟨Z932,(R (R (R Z4818 u39 39) u72 72) u103 103),Z932,Z932⟩,⟨Z1845,Z5566,Z1845,Z1845⟩,⟨(R Z2813 u39 39),(R (R (R Z6248 u24 24) u75 75) u88 88),(R Z2813 u39 39),(R Z2813 u39 39)⟩,⟨Z3758,(R Z7841 u64 64),Z3758,Z3758⟩⟩,⟨⟨(R Z1121 u24 24),(R (R Z4896 u72 72) u112 112),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R (R Z2159 u44 44) u46 46),Z5651,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z2987,Z6668,Z2987,Z2987⟩,(R (R Z4030 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4512,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1410 u75 75) u92 92),(R Z5411 u112 112),(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨(R u49 Z2530 49),(R (R Z5753 u39 39) u103 103),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3208,(R (R (R Z7117 u24 24) u64 64) u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u1 Z408 1),Z4666,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5500 u112 112),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨Z2679,(R Z5843 u112 112),Z2679,Z2679⟩,⟨Z3503,(R (R Z7644 u24 24) u88 88),Z3503,Z3503⟩⟩,⟨⟨Z970,(R Z4837 u72 72),Z970,Z970⟩,⟨Z1943,Z5585,Z1943,Z1943⟩,⟨Z2846,Z6420,Z2846,Z2846⟩,Z3800⟩,⟨⟨Z1164,Z5326,Z1164,Z1164⟩,⟨(R u108 Z2271 108),(R Z5675 u112 112),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3006,(R (R Z6766 u68 68) u75 75),Z3006,Z3006⟩,Z4310⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4556,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1470 29),Z5436,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2579 49),(R Z5780 u112 112),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3292,(R (R Z7321 u75 75) u92 92),Z3292,Z3292⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),Z4722,(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨Z1749,Z5522,Z1749,Z1749⟩,⟨Z2750,(R Z5867 u112 112),Z2750,Z2750⟩,⟨Z3572,(R (R (R Z7684 u24 24) u64 64) u88 88),Z3572,Z3572⟩⟩,⟨⟨Z1003,(R (R Z4855 u72 72) u96 96),Z1003,Z1003⟩,⟨Z1971,(R Z5607 u96 96),Z1971,Z1971⟩,⟨(R Z2888 u88 88),(R (R Z6488 u24 24) u88 88),(R Z2888 u88 88),(R Z2888 u88 88)⟩,Z3859⟩,⟨⟨(R u29 Z1255 29),Z5351,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2316 109),Z5695,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3041,(R (R (R Z6826 u24 24) u68 68) u88 88),Z3041,Z3041⟩,(R Z4350 u112 112)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4604 u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5453,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨Z2626,Z5804,Z2626,Z2626⟩,⟨Z3327,(R (R (R Z7501 u24 24) u88 88) u92 92),Z3327,Z3327⟩⟩,⟨⟨Z901,(R Z4800 u72 72),Z901,Z901⟩,⟨(R Z1812 u103 103),Z5542,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2776,(R (R Z6028 u64 64) u68 68),Z2776,Z2776⟩,⟨Z3632,(R (R Z7732 u64 64) u92 92),Z3632,Z3632⟩⟩,⟨⟨(R u29 Z1057 29),(R Z4873 u72 72),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R Z5630 u39 39) u103 103),(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩,⟨Z2957,Z6556,Z2957,Z2957⟩,Z3883⟩,⟨⟨Z1322,(R Z5372 u96 96),Z1322,Z1322⟩,⟨(R u109 Z2420 109),(R Z5715 u96 96),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R (R Z3073 u44 44) u64 64),(R (R Z6862 u64 64) u68 68),(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩,(R Z4426 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4482 u39 39) u103 103),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1374,(R (R Z5394 u39 39) u103 103),Z1374,Z1374⟩,⟨(R u113 Z2515 113),(R (R Z5738 u96 96) u112 112),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6977 u24 24) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z306,(R (R Z4640 u39 39) u103 103),Z306,Z306⟩,⟨(R u29 Z1564 29),(R (R Z5484 u39 39) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2665,(R (R (R Z5828 u39 39) u103 103) u112 112),Z2665,Z2665⟩,⟨Z3428,(R Z7622 u64 64),Z3428,Z3428⟩⟩,⟨⟨Z941,(R Z4824 u72 72),Z941,Z941⟩,⟨(R u108 Z1852 108),Z5570,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2820,(R Z6276 u75 75),Z2820,Z2820⟩,Z3762⟩,⟨⟨Z1139,(R Z4902 u72 72),Z1139,Z1139⟩,⟨(R u108 Z2174 108),(R (R (R Z5655 u39 39) u96 96) u103 103),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2991,Z6692,Z2991,Z2991⟩,(R Z4048 u72 72)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4522 u39 39) u96 96) u103 103),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1415,Z5419,Z1415,Z1415⟩,⟨(R u113 Z2551 113),(R (R Z5761 u39 39) u103 103),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R Z3233 u64 64),(R (R (R Z7230 u24 24) u74 74) u88 88),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u14 Z465 14),Z4679,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5505,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2708 113),Z5847,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3512,(R (R Z7654 u24 24) u88 88),Z3512,Z3512⟩⟩,⟨⟨Z983,(R (R (R Z4841 u39 39) u72 72) u103 103),Z983,Z983⟩,⟨Z1953,(R (R Z5590 u39 39) u103 103),Z1953,Z1953⟩,⟨(R (R Z2866 u24 24) u64 64),Z6440,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,Z3817⟩,⟨⟨(R Z1172 u24 24),(R Z5335 u112 112),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u108 (R u76 Z2278 76) 108),(R (R Z5680 u39 39) u103 103),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3019,(R Z6801 u68 68),Z3019,Z3019⟩,(R Z4326 u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4573,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1477 29),Z5440,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2590 49),Z5788,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨(R (R Z3313 u96 96) u112 112),(R (R (R Z7335 u24 24) u75 75) u88 88),(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨Z830,(R Z4784 u72 72),Z830,Z830⟩,⟨Z1756,Z5526,Z1756,Z1756⟩,⟨Z2760,(R (R Z5964 u68 68) u74 74),Z2760,Z2760⟩,⟨Z3589,(R Z7689 u92 92),Z3589,Z3589⟩⟩,⟨⟨(R Z1010 u24 24),(R Z4859 u72 72),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1975,Z5614,Z1975,Z1975⟩,⟨(R Z2892 u88 88),(R Z6500 u92 92),(R Z2892 u88 88),(R Z2892 u88 88)⟩,Z3866⟩,⟨⟨(R u93 Z1286 93),Z5356,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2322 109),(R Z5700 u112 112),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3045,(R (R Z6831 u68 68) u92 92),Z3045,Z3045⟩,Z4364⟩⟩,⟨⟨⟨Z247,Z4618,Z247,Z247⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5461 u96 96),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨Z2645,(R Z5809 u112 112),Z2645,Z2645⟩,⟨Z3335,(R Z7517 u92 92),Z3335,Z3335⟩⟩,⟨⟨Z908,(R Z4804 u72 72),Z908,Z908⟩,⟨(R Z1817 u103 103),(R (R Z5551 u39 39) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2780,Z6092,Z2780,Z2780⟩,⟨Z3641,Z7745,Z3641,Z3641⟩⟩,⟨⟨(R u93 Z1077 93),(R (R (R Z4877 u39 39) u72 72) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2083,Z5636,Z2083,Z2083⟩,⟨Z2962,Z6572,Z2962,Z2962⟩,(R Z3992 u72 72)⟩,⟨⟨Z1329,Z5376,Z1329,Z1329⟩,⟨(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R Z5720 u96 96) u112 112),(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z2457 u16 16) u44 44) u46 46)⟩,⟨(R (R Z3078 u44 44) u64 64),(R (R Z6883 u64 64) u68 68),(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩,Z4442⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4492,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1381,Z5399,Z1381,Z1381⟩,⟨(R u113 Z2519 113),(R (R Z5744 u96 96) u112 112),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3180 u64 64),(R Z6984 u92 92),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z354,(R (R Z4647 u39 39) u103 103),Z354,Z354⟩,⟨(R u93 (R u79 Z1591 79) 93),(R Z5489 u112 112),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨Z2671,(R (R Z5832 u39 39) u103 103),Z2671,Z2671⟩,⟨Z3454,(R (R (R Z7635 u24 24) u88 88) u92 92),Z3454,Z3454⟩⟩,⟨⟨Z954,(R Z4828 u72 72),Z954,Z954⟩,⟨Z1871,Z5574,Z1871,Z1871⟩,⟨(R Z2834 u103 103),(R (R Z6292 u64 64) u75 75),(R Z2834 u103 103),(R Z2834 u103 103)⟩,Z3767⟩,⟨⟨(R Z1143 u88 88),(R Z5316 u96 96),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2209,(R Z5660 u96 96),Z2209,Z2209⟩,⟨Z2995,(R Z6712 u64 64),Z2995,Z2995⟩,(R Z4270 u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4531 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1422,Z5428,Z1422,Z1422⟩,⟨(R u113 Z2555 113),(R (R Z5765 u39 39) u103 103),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3245,(R (R Z7245 u74 74) u92 92),Z3245,Z3245⟩⟩,⟨⟨Z532,Z4691,Z532,Z532⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5512,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2720 113),(R Z5854 u112 112),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3525,(R (R Z7663 u24 24) u88 88),Z3525,Z3525⟩⟩,⟨⟨Z988,(R Z4846 u72 72),Z988,Z988⟩,⟨Z1960,Z5594,Z1960,Z1960⟩,⟨Z2871,(R (R (R Z6452 u24 24) u88 88) u92 92),Z2871,Z2871⟩,Z3827⟩,⟨⟨Z1193,(R Z5341 u96 96),Z1193,Z1193⟩,⟨(R u108 (R u76 Z2288 76) 108),(R (R Z5685 u39 39) u103 103),(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z3029,(R Z6813 u68 68),Z3029,Z3029⟩,Z4334⟩⟩,⟨⟨⟨Z154,(R (R Z4591 u39 39) u103 103),Z154,Z154⟩,⟨(R u93 Z1486 93),Z5444,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2604 113),(R (R Z5792 u39 39) u103 103),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3317,(R (R Z7345 u75 75) u92 92),Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4789 u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1762,Z5530,Z1762,Z1762⟩,⟨Z2768,(R (R Z5988 u68 68) u92 92),Z2768,Z2768⟩,⟨Z3613,(R Z7699 u92 92),Z3613,Z3613⟩⟩,⟨⟨(R (R (R Z1036 u68 68) u88 88) u92 92),(R Z4864 u72 72),(R (R (R Z1036 u68 68) u88 88) u92 92),(R (R (R Z1036 u68 68) u88 88) u92 92)⟩,⟨Z2044,Z5621,Z2044,Z2044⟩,⟨(R u113 Z2928 113),(R Z6527 u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3875⟩,⟨⟨(R u93 Z1299 93),Z5361,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2360 109),Z5705,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3049,(R (R Z6837 u68 68) u92 92),Z3049,Z3049⟩,(R Z4378 u96 96)⟩⟩,⟨⟨⟨(R u14 Z261 14),(R (R Z4623 u39 39) u103 103),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u29 Z1507 29),Z5469,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2649,Z5816,Z2649,Z2649⟩,⟨Z3352,Z7552,Z3352,Z3352⟩⟩,⟨⟨Z923,(R Z4809 u72 72),Z923,Z923⟩,⟨Z1822,Z5558,Z1822,Z1822⟩,⟨Z2784,(R (R (R Z6188 u24 24) u74 74) u88 88),Z2784,Z2784⟩,⟨Z3675,Z7773,Z3675,Z3675⟩⟩,⟨⟨Z1095,(R (R (R Z4881 u39 39) u72 72) u103 103),Z1095,Z1095⟩,⟨(R u109 Z2116 109),Z5642,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2973,(R Z6600 u64 64),Z2973,Z2973⟩,(R (R Z4008 u72 72) u96 96)⟩,⟨⟨Z1351,Z5380,Z1351,Z1351⟩,⟨(R u49 Z2490 49),(R (R (R Z5725 u39 39) u96 96) u103 103),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3083,(R (R Z6906 u74 74) u92 92),Z3083,Z3083⟩,(R Z4449 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4502,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1404,(R Z5403 u112 112),Z1404,Z1404⟩,⟨(R u49 Z2524 49),(R Z5749 u96 96),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3198,Z7013,Z3198,Z3198⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4654 u112 112),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 (R u79 Z1595 79) 93),(R Z5494 u112 112),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨Z2675,(R (R Z5836 u39 39) u103 103),Z2675,Z2675⟩,⟨Z3488,(R (R (R Z7640 u24 24) u88 88) u92 92),Z3488,Z3488⟩⟩,⟨⟨Z962,(R (R Z4833 u72 72) u112 112),Z962,Z962⟩,⟨Z1924,(R Z5579 u112 112),Z1924,Z1924⟩,⟨(R Z2839 u103 103),(R (R Z6404 u24 24) u88 88),(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z3793⟩,⟨⟨(R Z1147 u88 88),(R Z5322 u112 112),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u108 Z2220 108),Z5669,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z2999,(R (R (R Z6736 u24 24) u68 68) u88 88),Z2999,Z2999⟩,(R (R Z4282 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4542 u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1431,(R Z5432 u96 96),Z1431,Z1431⟩,⟨Z2575,Z5770,Z2575,Z2575⟩,⟨Z3260,(R Z7269 u74 74),Z3260,Z3260⟩⟩,⟨⟨(R Z536 u12 12),(R Z4702 u112 112),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1734,Z5517,Z1734,Z1734⟩,⟨Z2736,(R Z5863 u112 112),Z2736,Z2736⟩,⟨Z3538,(R (R Z7674 u24 24) u88 88),Z3538,Z3538⟩⟩,⟨⟨Z993,(R (R Z4850 u72 72) u96 96),Z993,Z993⟩,⟨Z1964,(R Z5601 u96 96),Z1964,Z1964⟩,⟨Z2878,(R (R Z6472 u24 24) u88 88),Z2878,Z2878⟩,Z3848⟩,⟨⟨(R Z1198 u88 88),Z5346,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u46 46),Z5690,(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R u45 (R Z2312 u13 13) 45) u46 46)⟩,⟨Z3034,(R (R (R Z6820 u24 24) u68 68) u88 88),Z3034,Z3034⟩,(R (R Z4340 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4600,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1492 93),Z5448,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2614 113),(R Z5797 u112 112),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3321,(R (R Z7387 u64 64) u75 75),Z3321,Z3321⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4796 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1788 u39 39),(R Z5535 u96 96),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2772,(R Z6008 u68 68),Z2772,Z2772⟩,⟨Z3617,(R (R Z7711 u64 64) u92 92),Z3617,Z3617⟩⟩,⟨⟨(R (R (R Z1040 u68 68) u88 88) u92 92),(R (R (R Z4868 u39 39) u72 72) u103 103),(R (R (R Z1040 u68 68) u88 88) u92 92),(R (R (R Z1040 u68 68) u88 88) u92 92)⟩,⟨Z2048,(R (R Z5626 u39 39) u103 103),Z2048,Z2048⟩,⟨Z2942,Z6536,Z2942,Z2942⟩,Z3879⟩,⟨⟨Z1310,(R (R Z5368 u96 96) u112 112),Z1310,Z1310⟩,⟨Z2382,(R (R (R Z5709 u39 39) u96 96) u103 103),Z2382,Z2382⟩,⟨Z3054,(R Z6848 u68 68),Z3054,Z3054⟩,Z4399⟩⟩,⟨⟨⟨(R u14 Z267 14),(R (R (R Z4629 u39 39) u103 103) u112 112),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u93 Z1531 93),(R (R Z5473 u39 39) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2653,(R (R Z5820 u39 39) u103 103),Z2653,Z2653⟩,⟨Z3393,(R (R Z7575 u24 24) u88 88),Z3393,Z3393⟩⟩,⟨⟨Z927,(R Z4813 u72 72),Z927,Z927⟩,⟨Z1830,(R (R Z5562 u39 39) u103 103),Z1830,Z1830⟩,⟨Z2796,(R Z6216 u74 74),Z2796,Z2796⟩,⟨Z3716,(R Z7811 u64 64),Z3716,Z3716⟩⟩,⟨⟨(R Z1116 u24 24),(R Z4886 u72 72),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z2133,(R Z5646 u112 112),Z2133,Z2133⟩,⟨Z2982,(R Z6628 u64 64),Z2982,Z2982⟩,(R (R (R Z4020 u39 39) u72 72) u103 103)⟩,⟨⟨(R (R Z1357 u74 74) u92 92),Z5386,(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R u113 Z2507 113),(R (R (R Z5729 u39 39) u96 96) u103 103),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u108 Z3090 108),(R (R Z6947 u24 24) u88 88),(R u108 Z3090 108),(R u108 Z3090 108)⟩,Z4457⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4468,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1368,(R (R Z5391 u39 39) u103 103),Z1368,Z1368⟩,⟨(R u113 Z2512 113),(R Z5735 u96 96),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6973 u24 24) u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R (R Z4635 u39 39) u103 103),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R u29 Z1554 29),(R (R Z5481 u39 39) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2662,(R (R Z5825 u39 39) u103 103),Z2662,Z2662⟩,⟨Z3422,(R (R Z7587 u64 64) u92 92),Z3422,Z3422⟩⟩,⟨⟨Z933,(R Z4819 u72 72),Z933,Z933⟩,⟨(R u108 Z1846 108),(R Z5567 u112 112),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2815,(R (R Z6252 u75 75) u92 92),Z2815,Z2815⟩,⟨Z3759,(R Z7842 u64 64),Z3759,Z3759⟩⟩,⟨⟨Z1128,(R Z4899 u72 72),Z1128,Z1128⟩,⟨(R u108 Z2164 108),Z5652,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2988,(R Z6672 u64 64),Z2988,Z2988⟩,(R (R Z4032 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4516 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1411 u75 75) u92 92),Z5412,(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨(R u49 Z2532 49),Z5757,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3209,(R Z7118 u92 92),Z3209,Z3209⟩⟩,⟨⟨(R u1 Z414 1),Z4670,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5501 u112 112),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨Z2680,(R Z5844 u112 112),Z2680,Z2680⟩,⟨Z3505,(R (R Z7646 u24 24) u88 88),Z3505,Z3505⟩⟩,⟨⟨Z971,(R (R Z4838 u72 72) u96 96),Z971,Z971⟩,⟨(R Z1945 u46 46),Z5586,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2852,Z6428,Z2852,Z2852⟩,Z3810⟩,⟨⟨(R Z1169 u24 24),Z5328,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z5676,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3009,(R (R Z6770 u68 68) u75 75),Z3009,Z3009⟩,Z4312⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4558 u39 39) u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1473 29),Z5437,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2586 49),(R Z5782 u112 112),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3295,(R Z7323 u75 75),Z3295,Z3295⟩⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u46 46),Z4728,(R (R u14 (R Z696 u13 13) 14) u46 46),(R (R u14 (R Z696 u13 13) 14) u46 46)⟩,⟨Z1750,Z5523,Z1750,Z1750⟩,⟨Z2754,(R Z5868 u112 112),Z2754,Z2754⟩,⟨Z3575,(R (R (R Z7686 u24 24) u64 64) u88 88),Z3575,Z3575⟩⟩,⟨⟨Z1004,(R (R Z4856 u72 72) u96 96),Z1004,Z1004⟩,⟨Z1972,(R (R Z5609 u39 39) u103 103),Z1972,Z1972⟩,⟨(R Z2889 u88 88),(R (R (R Z6491 u24 24) u64 64) u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩,Z3860⟩,⟨⟨(R u29 Z1266 29),(R Z5352 u96 96),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u109 Z2318 109),Z5697,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3042,(R (R (R (R Z6828 u24 24) u64 64) u68 68) u88 88),Z3042,Z3042⟩,(R Z4352 u112 112)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4606,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1500,(R Z5454 u96 96),Z1500,Z1500⟩,⟨Z2628,Z5806,Z2628,Z2628⟩,⟨Z3328,(R (R Z7504 u24 24) u88 88),Z3328,Z3328⟩⟩,⟨⟨Z904,(R Z4801 u72 72),Z904,Z904⟩,⟨(R Z1813 u103 103),(R (R Z5543 u39 39) u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2777,(R (R Z6055 u24 24) u88 88),Z2777,Z2777⟩,⟨Z3633,Z7733,Z3633,Z3633⟩⟩,⟨⟨Z1065,(R Z4874 u72 72),Z1065,Z1065⟩,⟨(R (R (R Z2080 u72 72) u103 103) u112 112),(R (R Z5631 u39 39) u103 103),(R (R (R Z2080 u72 72) u103 103) u112 112),(R (R (R Z2080 u72 72) u103 103) u112 112)⟩,⟨Z2958,Z6560,Z2958,Z2958⟩,Z3885⟩,⟨⟨Z1323,Z5373,Z1323,Z1323⟩,⟨(R u109 (R u79 Z2421 79) 109),(R Z5716 u96 96),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨(R Z3074 u64 64),(R Z6869 u68 68),(R Z3074 u64 64),(R Z3074 u64 64)⟩,Z4436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4483 u39 39) u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1375,(R (R Z5395 u39 39) u103 103),Z1375,Z1375⟩,⟨(R u113 Z2516 113),(R Z5739 u96 96),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6978 u24 24) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4643 u39 39) u103 103),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u29 Z1566 29),(R (R Z5485 u39 39) u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2666,(R (R (R Z5829 u39 39) u103 103) u112 112),Z2666,Z2666⟩,⟨Z3430,(R Z7632 u64 64),Z3430,Z3430⟩⟩,⟨⟨Z944,(R Z4825 u72 72),Z944,Z944⟩,⟨(R u108 Z1855 108),Z5571,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2822,(R Z6280 u75 75),Z2822,Z2822⟩,Z3763⟩,⟨⟨Z1140,(R Z4903 u72 72),Z1140,Z1140⟩,⟨(R u108 Z2176 108),(R Z5656 u96 96),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2992,Z6696,Z2992,Z2992⟩,Z4254⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4523 u39 39) u96 96) u103 103),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1417,(R (R Z5423 u39 39) u103 103),Z1417,Z1417⟩,⟨(R u113 Z2552 113),(R (R Z5762 u39 39) u103 103),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R Z3234 u64 64),(R (R (R Z7235 u24 24) u74 74) u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u14 Z476 14),Z4683,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5507,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2713 113),Z5850,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3517,(R (R (R Z7659 u24 24) u64 64) u88 88),Z3517,Z3517⟩⟩,⟨⟨Z984,(R Z4842 u72 72),Z984,Z984⟩,⟨Z1954,Z5591,Z1954,Z1954⟩,⟨Z2867,Z6444,Z2867,Z2867⟩,Z3820⟩,⟨⟨(R Z1173 u24 24),Z5338,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u108 Z2282 108),(R (R Z5681 u39 39) u103 103),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3021,(R (R Z6805 u64 64) u68 68),Z3021,Z3021⟩,(R Z4328 u96 96)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z4580,(R (R Z139 u68 68) u75 75),(R (R Z139 u68 68) u75 75)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5441,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u49 Z2591 49),(R (R Z5789 u39 39) u103 103),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨(R (R Z3314 u96 96) u112 112),(R (R (R Z7338 u24 24) u75 75) u88 88),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4786 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1759,(R Z5527 u112 112),Z1759,Z1759⟩,⟨Z2762,(R (R Z5968 u68 68) u75 75),Z2762,Z2762⟩,⟨Z3591,(R Z7691 u92 92),Z3591,Z3591⟩⟩,⟨⟨(R Z1014 u24 24),(R (R (R Z4860 u39 39) u72 72) u103 103),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1976,Z5616,Z1976,Z1976⟩,⟨(R u49 Z2895 49),(R Z6512 u92 92),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3868⟩,⟨⟨(R u93 Z1287 93),Z5357,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2323 109),(R Z5701 u112 112),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3046,(R (R Z6833 u68 68) u92 92),Z3046,Z3046⟩,Z4368⟩⟩,⟨⟨⟨(R u14 Z249 14),Z4620,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u29 Z1504 29),(R Z5462 u96 96),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2646,(R Z5810 u112 112),Z2646,Z2646⟩,⟨Z3337,(R Z7519 u92 92),Z3337,Z3337⟩⟩,⟨⟨Z920,(R (R (R Z4805 u39 39) u72 72) u103 103),Z920,Z920⟩,⟨Z1818,(R Z5554 u112 112),Z1818,Z1818⟩,⟨Z2781,(R Z6100 u64 64),Z2781,Z2781⟩,⟨Z3642,(R Z7747 u64 64),Z3642,Z3642⟩⟩,⟨⟨(R u93 Z1082 93),(R (R (R (R Z4878 u39 39) u72 72) u103 103) u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u45 Z2084 45),Z5637,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2964,Z6580,Z2964,Z2964⟩,(R Z3999 u72 72)⟩,⟨⟨Z1330,(R Z5377 u112 112),Z1330,Z1330⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R Z5721 u96 96),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3079,(R (R Z6889 u24 24) u88 88),Z3079,Z3079⟩,Z4444⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4494 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1382,Z5400,Z1382,Z1382⟩,⟨(R u113 Z2521 113),(R (R Z5745 u96 96) u112 112),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z6989 u92 92),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z357,(R (R Z4648 u39 39) u103 103),Z357,Z357⟩,⟨(R u93 Z1592 93),Z5490,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2672,(R (R Z5833 u39 39) u103 103),Z2672,Z2672⟩,⟨Z3455,(R (R (R Z7637 u24 24) u88 88) u92 92),Z3455,Z3455⟩⟩,⟨⟨Z957,(R Z4829 u72 72),Z957,Z957⟩,⟨(R u109 Z1905 109),Z5576,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2836 u103 103),(R (R Z6356 u24 24) u88 88),(R Z2836 u103 103),(R Z2836 u103 103)⟩,Z3769⟩,⟨⟨(R Z1144 u88 88),Z5317,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z2210 u44 44),(R Z5661 u96 96),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2996,(R (R Z6714 u68 68) u74 74),Z2996,Z2996⟩,Z4277⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4534 u96 96) u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1424,Z5429,Z1424,Z1424⟩,⟨(R u113 Z2556 113),(R (R Z5766 u39 39) u103 103),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3255,(R Z7248 u74 74),Z3255,Z3255⟩⟩,⟨⟨(R (R Z533 u12 12) u15 15),Z4692,(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5513 u39 39) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2726 113),(R Z5855 u112 112),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3528,(R (R Z7664 u24 24) u88 88),Z3528,Z3528⟩⟩,⟨⟨Z989,(R Z4847 u72 72),Z989,Z989⟩,⟨Z1961,Z5596,Z1961,Z1961⟩,⟨Z2872,(R (R Z6456 u24 24) u88 88),Z2872,Z2872⟩,Z3829⟩,⟨⟨(R Z1195 u88 88),Z5342,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R u108 Z2289 108) u112 112),(R (R Z5686 u39 39) u103 103),(R (R u108 Z2289 108) u112 112),(R (R u108 Z2289 108) u112 112)⟩,⟨Z3030,(R (R Z6817 u64 64) u68 68),Z3030,Z3030⟩,Z4336⟩⟩,⟨⟨⟨Z160,(R (R Z4592 u39 39) u103 103),Z160,Z160⟩,⟨(R u93 Z1488 93),Z5445,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2605 113),(R (R Z5793 u39 39) u103 103),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3318,(R (R (R Z7352 u64 64) u75 75) u92 92),Z3318,Z3318⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4790 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1763,Z5531,Z1763,Z1763⟩,⟨Z2769,(R Z5992 u68 68),Z2769,Z2769⟩,⟨Z3614,(R (R Z7704 u64 64) u92 92),Z3614,Z3614⟩⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R Z4865 u72 72),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z2045,Z5622,Z2045,Z2045⟩,⟨(R u113 Z2933 113),(R Z6528 u92 92),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3876⟩,⟨⟨Z1304,Z5362,Z1304,Z1304⟩,⟨(R u109 Z2361 109),Z5706,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3050,(R (R (R Z6838 u64 64) u68 68) u92 92),Z3050,Z3050⟩,Z4381⟩⟩,⟨⟨⟨(R u14 Z262 14),(R (R Z4624 u39 39) u103 103),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5470,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨Z2650,(R (R Z5817 u39 39) u103 103),Z2650,Z2650⟩,⟨Z3355,(R (R (R Z7567 u24 24) u88 88) u92 92),Z3355,Z3355⟩⟩,⟨⟨Z924,(R Z4810 u72 72),Z924,Z924⟩,⟨Z1824,(R (R Z5559 u39 39) u103 103),Z1824,Z1824⟩,⟨Z2785,(R (R Z6192 u74 74) u92 92),Z2785,Z2785⟩,⟨Z3708,(R Z7775 u64 64),Z3708,Z3708⟩⟩,⟨⟨Z1101,(R (R (R Z4882 u39 39) u72 72) u103 103),Z1101,Z1101⟩,⟨(R u109 Z2121 109),(R Z5643 u112 112),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2976,Z6608,Z2976,Z2976⟩,(R Z4012 u72 72)⟩,⟨⟨(R (R Z1354 u74 74) u92 92),Z5381,(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R u49 Z2491 49),(R (R (R Z5726 u39 39) u96 96) u103 103),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u108 Z3084 108),(R Z6907 u74 74),(R u108 Z3084 108),(R u108 Z3084 108)⟩,(R Z4450 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4504,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1407 u75 75) u92 92),Z5405,(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R u49 Z2525 49),(R Z5750 u96 96),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3205,(R Z7015 u64 64),Z3205,Z3205⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4655 u112 112),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5496,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2676,(R (R Z5837 u39 39) u103 103),Z2676,Z2676⟩,⟨Z3496,(R (R (R Z7641 u24 24) u88 88) u92 92),Z3496,Z3496⟩⟩,⟨⟨Z967,(R Z4834 u72 72),Z967,Z967⟩,⟨Z1936,(R Z5580 u112 112),Z1936,Z1936⟩,⟨Z2840,(R Z6408 u92 92),Z2840,Z2840⟩,Z3794⟩,⟨⟨Z1148,Z5323,Z1148,Z1148⟩,⟨(R u108 Z2223 108),Z5670,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3000,(R (R Z6754 u68 68) u74 74),Z3000,Z3000⟩,Z4288⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4546 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1434 u12 12),Z5433,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u49 Z2576 49),Z5773,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3261,(R (R Z7271 u64 64) u74 74),Z3261,Z3261⟩⟩,⟨⟨(R (R Z537 u12 12) u15 15),(R Z4704 u112 112),(R (R Z537 u12 12) u15 15),(R (R Z537 u12 12) u15 15)⟩,⟨Z1735,Z5518,Z1735,Z1735⟩,⟨Z2743,(R Z5864 u112 112),Z2743,Z2743⟩,⟨Z3564,(R (R (R Z7677 u24 24) u64 64) u88 88),Z3564,Z3564⟩⟩,⟨⟨Z997,(R (R (R (R Z4851 u39 39) u72 72) u96 96) u103 103),Z997,Z997⟩,⟨Z1965,(R (R Z5603 u96 96) u112 112),Z1965,Z1965⟩,⟨Z2880,(R (R Z6476 u24 24) u88 88),Z2880,Z2880⟩,Z3850⟩,⟨⟨(R Z1199 u88 88),(R Z5347 u112 112),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2313 109),Z5691,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3035,(R (R (R Z6821 u24 24) u68 68) u88 88),Z3035,Z3035⟩,Z4342⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4601 u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u93 Z1493 93),(R Z5449 u112 112),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2615 113),Z5799,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3323,(R (R Z7396 u64 64) u75 75),Z3323,Z3323⟩⟩,⟨⟨Z883,(R Z4797 u72 72),Z883,Z883⟩,⟨Z1789,(R (R Z5537 u96 96) u112 112),Z1789,Z1789⟩,⟨Z2773,(R Z6016 u68 68),Z2773,Z2773⟩,⟨Z3618,(R Z7718 u92 92),Z3618,Z3618⟩⟩,⟨⟨(R (R (R Z1041 u68 68) u88 88) u92 92),(R Z4869 u72 72),(R (R (R Z1041 u68 68) u88 88) u92 92),(R (R (R Z1041 u68 68) u88 88) u92 92)⟩,⟨Z2049,(R (R (R Z5627 u39 39) u103 103) u112 112),Z2049,Z2049⟩,⟨Z2946,Z6540,Z2946,Z2946⟩,Z3880⟩,⟨⟨Z1315,(R Z5369 u96 96),Z1315,Z1315⟩,⟨(R u45 Z2383 45),(R Z5710 u96 96),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3056,(R (R Z6855 u64 64) u68 68),Z3056,Z3056⟩,(R Z4403 u112 112)⟩⟩,⟨⟨⟨Z283,(R (R (R Z4630 u39 39) u103 103) u112 112),Z283,Z283⟩,⟨(R u93 Z1533 93),Z5475,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2654,(R (R Z5821 u39 39) u103 103),Z2654,Z2654⟩,⟨Z3395,(R (R Z7576 u24 24) u88 88),Z3395,Z3395⟩⟩,⟨⟨Z929,(R Z4814 u72 72),Z929,Z929⟩,⟨Z1831,(R (R Z5563 u39 39) u103 103),Z1831,Z1831⟩,⟨Z2802,(R Z6224 u74 74),Z2802,Z2802⟩,⟨Z3733,(R Z7814 u64 64),Z3733,Z3733⟩⟩,⟨⟨(R Z1117 u24 24),(R Z4887 u72 72),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z2136,Z5647,Z2136,Z2136⟩,⟨Z2983,Z6656,Z2983,Z2983⟩,(R Z4021 u72 72)⟩,⟨⟨(R Z1358 u74 74),Z5387,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u113 Z2508 113),(R (R (R Z5730 u39 39) u96 96) u103 103),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u108 Z3092 108),Z6956,(R u108 Z3092 108),(R u108 Z3092 108)⟩,Z4458⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29901 ok29901)
