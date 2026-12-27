import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1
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
private def s27151 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309863) (lf 57349) (lf 57349)) (node (lf 12148056197) (lf 9297870665461944008728) (lf 12148056197) (lf 12148056197)) (node (lf 12953575599) (lf 139650057355316) (lf 12953575599) (lf 12953575599)) (node (lf 1990891) (lf 1130533260654116912) (lf 1990891) (lf 1990891))) (node (node (lf 5167620109) (lf 3457393) (lf 5167620109) (lf 5167620109)) (node (lf 130303739076749) (lf 8264961085922410414108) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729259986953) (lf 8265105225299742343240) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449976939) (lf 1071933684510195720) (lf 7449976939) (lf 7449976939))) (node (node (lf 117108525670547) (lf 918823944785068062) (lf 117108525670547) (lf 117108525670547)) (node (lf 1482805) (lf 112160789856286) (lf 1482805) (lf 1482805)) (node (lf 131956429430988) (lf 107762541953032) (lf 131956429430988) (lf 131956429430988)) (node (lf 132507191877809) (lf 7231916387398939181068) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 466969) (lf 12885450816) (lf 466969) (lf 466969)) (node (lf 12416622745) (lf 9298167914032467279916) (lf 12416622745) (lf 12416622745)) (node (lf 1810643) (lf 1130517865612050452) (lf 1810643) (lf 1810643)) (node (lf 1024123) (lf 9076861025044543668262) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1335435) (lf 3391803) (lf 1335435) (lf 1335435)) (node (lf 15503646887) (lf 7379508360984463310872) (lf 15503646887) (lf 15503646887)) (node (lf 565315) (lf 8855355989767643299894) (lf 565315) (lf 565315)) (node (lf 15906709733) (lf 1130538758749208632) (lf 15906709733) (lf 15906709733))) (node (node (lf 2080497671) (lf 3506557) (lf 2080497671) (lf 2080497671)) (node (lf 91277957880799342247591950) (lf 139648446742556) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 127557309112518) (lf 9298113888429124780108) (lf 127557309112518) (lf 127557309112518)) (node (lf 139104127639725) (lf 891803990382395400) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1237015) (lf 864785690951942188) (lf 1237015) (lf 1237015)) (node (lf 134702591025317) (lf 8265105202209998159902) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704470319301) (lf 698136016963354636) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577880243) (lf 7231916388498450808846) (lf 16577880243) (lf 16577880243))) (node (node (lf 85837127663780156267462668) (lf 1144024264971190339) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1548467) (lf 105564793733166) (lf 1548467) (lf 1548467)) (node (lf 6510321741) (lf 1130533258909286422) (lf 6510321741) (lf 6510321741)) (node (lf 14093884496544902529086) (lf 7674728341350577111096) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 13221601413) (lf 3293511) (lf 13221601413) (lf 13221601413)) (node (lf 127555161342116) (lf 116558433779736) (lf 127555161342116) (lf 127555161342116)) (node (lf 117111747322053) (lf 9371846814931498893376) (lf 117111747322053) (lf 117111747322053)) (node (lf 7986864231) (lf 1062958374113345606) (lf 7986864231) (lf 7986864231))) (node (node (lf 401423) (lf 918817891968114712) (lf 401423) (lf 401423)) (node (lf 8781505959783715618958) (lf 9297933719155262193694) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100344827939109294114897932) (lf 138553498501216) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 69826572574767) (lf 1071964470836232200) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 118207768879239) (lf 1008901980485435427) (lf 118207768879239) (lf 118207768879239)) (node (lf 93696104730989123407855654) (lf 8264952087519248678956) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426780905495) (lf 1130538755796418572) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443416757) (lf 7674674278363839266836) (lf 16443416757) (lf 16443416757))) (node (node (lf 999903581552459918) (lf 17046986878) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362575925) (lf 131953073193006) (lf 4362575925) (lf 4362575925)) (node (lf 1826911) (lf 1130533259848810532) (lf 1826911) (lf 1826911)) (node (lf 16980517089) (lf 8707908145663846449220) (lf 16980517089) (lf 16980517089)))) (node (node (node (lf 11208351879) (lf 3318163) (lf 11208351879) (lf 11208351879)) (node (lf 24741897609229) (lf 8855148809891132719132) (lf 24741897609229) (lf 24741897609229)) (node (lf 127008023044231) (lf 9371900858127027437632) (lf 127008023044231) (lf 127008023044231)) (node (lf 9076870068535266164902) (lf 1130537662458789992) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10134659219) (lf 10469531676) (lf 10134659219) (lf 10134659219)) (node (lf 12953460911) (lf 7527091324072197799966) (lf 12953460911) (lf 12953460911)) (node (lf 8707854109071898132620) (lf 85221546491912) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129856946281) (lf 1099008059235991560) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 31337759301653) (lf 1144013269854871604) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737953558553) (lf 112161729380396) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510272537) (lf 1130531059349127182) (lf 6510272537) (lf 6510272537)) (node (lf 16577781943) (lf 7674638258362913259556) (lf 16577781943) (lf 16577781943))) (node (node (lf 794689) (lf 5829873772398985314328) (lf 794689) (lf 794689)) (node (lf 12684992669) (lf 7896071253637961613364) (lf 12684992669) (lf 12684992669)) (node (lf 15101305041) (lf 1130537658029604902) (lf 15101305041) (lf 15101305041)) (node (lf 3358995) (lf 9076870070726705397868) (lf 3358995) (lf 3358995))))) (node (node (node (node (lf 548871) (lf 3457325) (lf 548871) (lf 548871)) (node (lf 125906229502117) (lf 7527046284777389129752) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819292319) (lf 9371954894725486215220) (lf 12819292319) (lf 12819292319)) (node (lf 8929278100447367282850) (lf 1098975073886666779) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 112711552835723) (lf 3211639) (lf 112711552835723) (lf 112711552835723)) (node (lf 8707709976289488486540) (lf 8265006121918684200988) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 4899512329) (lf 9371954905720602493000) (lf 4899512329) (lf 4899512329)) (node (lf 15906726059) (lf 1098956382188716040) (lf 15906726059) (lf 15906726059))) (node (node (lf 99516071190661) (lf 963857187447791646) (lf 99516071190661) (lf 99516071190661)) (node (lf 64324987412517) (lf 8855355976573503766558) (lf 64324987412517) (lf 64324987412517)) (node (lf 14430150867) (lf 114359611817992) (lf 14430150867) (lf 14430150867)) (node (lf 16175177905) (lf 8707655913298387664908) (lf 16175177905) (lf 16175177905))) (node (node (lf 10268885140) (lf 1008911880586788928) (lf 10268885140) (lf 10268885140)) (node (lf 1581241) (lf 98967723868206) (lf 1581241) (lf 1581241)) (node (lf 1827027) (lf 1130534358286712852) (lf 1827027) (lf 1827027)) (node (lf 2056435) (lf 7305793455477668479024) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1089541) (lf 3375425) (lf 1089541) (lf 1089541)) (node (lf 11879637157) (lf 8855247886883911794712) (lf 11879637157) (lf 11879637157)) (node (lf 1614019) (lf 123157516910646) (lf 1614019) (lf 1614019)) (node (lf 16443613413) (lf 1130517868833275972) (lf 16443613413) (lf 16443613413))) (node (node (lf 783713206178758790) (lf 3408255) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 97318524477583) (lf 8855401011470265925660) (lf 97318524477583) (lf 97318524477583)) (node (lf 13758980235) (lf 8855446073854818779212) (lf 13758980235) (lf 13758980235)) (node (lf 139104127590573) (lf 936845484885409800) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 47830836371463) (lf 963864884029186092) (lf 47830836371463) (lf 47830836371463)) (node (lf 9002857885867424759972) (lf 9298167906335885885470) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 121510330671253) (lf 792718755963994124) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727329415221) (lf 8781442890692871716878) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 990878240020267148) (lf 1080976068271767619) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564851) (lf 8855301942174068244526) (lf 1564851) (lf 1564851)) (node (lf 8389369941) (lf 1130494776941264932) (lf 8389369941) (lf 8389369941)) (node (lf 17114783983) (lf 8707800052675719594040) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 882795696851353733) (lf 3391821) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 3154485291) (lf 138548666662936) (lf 3154485291) (lf 3154485291)) (node (lf 117111747289221) (lf 8265060184905422045248) (lf 117111747289221) (lf 117111747289221)) (node (lf 7986798631) (lf 1130538759688732742) (lf 7986798631) (lf 7986798631))) (node (node (lf 3288440841) (lf 954846689523949592) (lf 3288440841) (lf 3288440841)) (node (lf 3288719405) (lf 95668115193886) (lf 3288719405) (lf 3288719405)) (node (lf 130305886871749) (lf 9371909876321398472788) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507192090799) (lf 1044943972181000200) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 100615985488007) (lf 819754099167117364) (lf 100615985488007) (lf 100615985488007)) (node (lf 101717107859607) (lf 7527136367765052981292) (lf 101717107859607) (lf 101717107859607)) (node (lf 122609976533143) (lf 1130493675953225742) (lf 122609976533143) (lf 122609976533143)) (node (lf 69826975260727) (lf 9076861015148939018260) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 253977) (lf 1080980466318344259) (lf 253977) (lf 253977)) (node (lf 4094074909) (lf 8855401021365870575662) (lf 4094074909) (lf 4094074909)) (node (lf 6376054815) (lf 1130538757407031332) (lf 6376054815) (lf 6376054815)) (node (lf 1144052859925168320) (lf 8707800060372300988486) (lf 1144052859925168320) (lf 1144052859925168320)))) (node (node (node (lf 13356032135) (lf 3309923) (lf 13356032135) (lf 13356032135)) (node (lf 59926672416781) (lf 7895981168451274506268) (lf 59926672416781) (lf 59926672416781)) (node (lf 8486466154191170060422) (lf 9298167925027583557696) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1621357445551800420) (lf 1130537662727225452) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 14161207443) (lf 1080953531236483100) (lf 14161207443) (lf 14161207443)) (node (lf 132504104607917) (lf 8855256897381701435422) (lf 132504104607917) (lf 132504104607917)) (node (lf 5436448841) (lf 85222083428360) (lf 5436448841) (lf 5436448841)) (node (lf 62129722695761) (lf 6124958620587021942796) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 204823) (lf 918834390481076278) (lf 204823) (lf 204823)) (node (lf 1405158271937314840) (lf 8855355984270085161004) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 5704851481) (lf 1130538755930636302) (lf 5704851481) (lf 5704851481)) (node (lf 2023669) (lf 7674737337554715590692) (lf 2023669) (lf 2023669))) (node (node (lf 1368227) (lf 85772107743256) (lf 1368227) (lf 1368227)) (node (lf 1564735) (lf 8855337974269622157364) (lf 1564735) (lf 1564735)) (node (lf 942181) (lf 828759096714264624) (lf 942181) (lf 942181)) (lf 3375389)))) (node (node (node (node (lf 1204357) (lf 3424565) (lf 1204357) (lf 1204357)) (node (lf 10846928735012479320070) (lf 9371720692151699734552) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 17114325151) (lf 7822284278442500816950) (lf 17114325151) (lf 17114325151)) (node (lf 7047258181) (lf 1130512370469748792) (lf 7047258181) (lf 7047258181))) (node (node (lf 112711552966797) (lf 3449251) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941189349415) (lf 8265060165114212745244) (lf 26941189349415) (lf 26941189349415)) (node (lf 57729796874249) (lf 116561923440716) (lf 57729796874249) (lf 57729796874249)) (node (lf 1941613) (lf 1062930883167813640) (lf 1941613) (lf 1941613))) (node (node (lf 117108525670533) (lf 1134996726899245086) (lf 117108525670533) (lf 117108525670533)) (node (lf 64324987297813) (lf 117658348077086) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430134419) (lf 129752774836232) (lf 14430134419) (lf 14430134419)) (node (lf 132506789224625) (lf 9002902897670079692812) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 237595) (lf 13422362691) (lf 237595) (lf 237595)) (node (lf 499755) (lf 7527091332868290822190) (lf 499755) (lf 499755)) (node (lf 1728715) (lf 1130494776001740822) (lf 1728715) (lf 1728715)) (node (lf 14020088513050675347516) (lf 8560181059691454447664) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 4630585349) (lf 3547567) (lf 4630585349) (lf 4630585349)) (node (lf 15637815463) (lf 8265006119719660945432) (lf 15637815463) (lf 15637815463)) (node (lf 1613893) (lf 8265096208204882935862) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 1130533261996294212) (lf 16443547813) (lf 16443547813))) (node (node (lf 95668115988614) (lf 3539327) (lf 95668115988614) (lf 95668115988614)) (node (lf 131403519221903) (lf 9298239962830412316700) (lf 131403519221903) (lf 131403519221903)) (node (lf 59928551710789) (lf 131955623329876) (lf 59928551710789) (lf 59928551710789)) (node (lf 9298240007368016167084) (lf 1098975073886666760) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 84023517546404981246148614) (lf 1135001675037114412) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1499191) (lf 9372080983420424912926) (lf 1499191) (lf 1499191)) (node (lf 990909030104334484) (lf 1130511268005314572) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16980549875) (lf 8707800029585975410702) (lf 16980549875) (lf 16980549875))) (node (node (lf 1302559) (lf 14362632278) (lf 1302559) (lf 1302559)) (node (lf 1466539) (lf 8265042160611307880494) (lf 1466539) (lf 1466539)) (node (lf 15101305037) (lf 882795697320525860) (lf 15101305037) (lf 15101305037)) (node (lf 2089185) (lf 7674737355146901635140) (lf 2089185) (lf 2089185)))) (node (node (node (lf 2617319431) (lf 3424597) (lf 2617319431) (lf 2617319431)) (node (lf 11745468587) (lf 8855446045267516456984) (lf 11745468587) (lf 11745468587)) (node (lf 8412634141899923931268) (lf 117660629778496) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257863) (lf 1130533262801600592) (lf 15638257863) (lf 15638257863))) (node (node (lf 5436219405) (lf 1143997876692082712) (lf 5436219405) (lf 5436219405)) (node (lf 7583703087) (lf 9297942726354516951070) (lf 7583703087) (lf 7583703087)) (node (lf 130306155323589) (lf 9372081013107238862932) (lf 130306155323589) (lf 130306155323589)) (node (lf 140203773452463) (lf 1107994367903711240) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7895918115861830975622) (lf 12080930868) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 7010591510958326464662) (lf 8855301941074556616748) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568553951382) (lf 1130500273023090702) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 13798732086116386390070) (lf 8781478923887937257494) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 6510092319) (lf 1144031961552699459) (lf 6510092319) (lf 6510092319)) (node (lf 8389107741) (lf 9371954891426951331886) (lf 8389107741) (lf 8389107741)) (node (lf 15101321375) (lf 1130511269750145062) (lf 15101321375) (lf 15101321375)) (node (lf 3350935) (lf 9076843028238220197958) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11476770955) (lf 3260777) (lf 11476770955) (lf 11476770955)) (node (lf 90673421238059478307651596) (lf 95667980976156) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 4899528773) (lf 9372081002112122585152) (lf 4899528773) (lf 4899528773)) (node (lf 1621357445551784008) (lf 1130538762238869612) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 29139004497941) (lf 1144003926019784732) (lf 29139004497941) (lf 29139004497941)) (node (lf 3691421747) (lf 105563719991326) (lf 3691421747) (lf 3691421747)) (node (lf 6510223433) (lf 90170355646472) (lf 6510223433) (lf 6510223433)) (node (lf 13577312605488510795824) (lf 7674485122781442850828) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1677893641) (lf 1080963977066709046) (lf 1677893641) (lf 1677893641)) (node (lf 106115288719513) (lf 138550008840236) (lf 106115288719513) (lf 106115288719513)) (node (lf 1549291054145536024) (lf 792718756500865044) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 2023609) (lf 9002947946860493013028) (lf 2023609) (lf 2023609))) (node (node (lf 29140078338053) (lf 6346391613663047041048) (lf 29140078338053) (lf 29140078338053)) (node (lf 8523358271) (lf 8265060178308352278580) (lf 8523358271) (lf 8523358271)) (node (lf 1892581) (lf 891809493645049904) (lf 1892581) (lf 1892581)) (lf 3178789)))) (node (node (node (node (lf 1204359) (lf 3178809) (lf 1204359) (lf 1204359)) (node (lf 12282355879) (lf 95667712540696) (lf 12282355879) (lf 12282355879)) (node (lf 12953575601) (lf 109963377180726) (lf 12953575601) (lf 12953575601)) (node (lf 7315693605) (lf 1062950677531951160) (lf 7315693605) (lf 7315693605))) (node (node (lf 918828892453707914) (lf 3391869) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 61026184060943) (lf 117658213859356) (lf 61026184060943) (lf 61026184060943)) (node (lf 128107132035271) (lf 138552156323916) (lf 128107132035271) (lf 128107132035271)) (node (lf 62129722466349) (lf 1062931982679457800) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7822230220957885309074) (lf 783720904101576748) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 99517816152213) (lf 139648580960286) (lf 99517816152213) (lf 99517816152213)) (node (lf 5704818709) (lf 134150821412872) (lf 5704818709) (lf 5704818709)) (node (lf 7986896947) (lf 9076897039547911536652) (lf 7986896947) (lf 7986896947))) (node (node (lf 1302683) (lf 1080973872671359048) (lf 1302683) (lf 1302683)) (node (lf 516139) (lf 8264961095818015064110) (lf 516139) (lf 516139)) (node (lf 1663131) (lf 1130511268676403222) (lf 1663131) (lf 1663131)) (node (lf 16980549869) (lf 8781713125362212110384) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 4630683653) (lf 3342661) (lf 4630683653) (lf 4630683653)) (node (lf 15637880997) (lf 8265042148516679974936) (lf 15637880997) (lf 15637880997)) (node (lf 97926090784102505085681668) (lf 9298167919530025418806) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7449944167) (lf 936857584546742342) (lf 7449944167) (lf 7449944167))) (node (node (lf 3288457229) (lf 810731500307120152) (lf 3288457229) (lf 3288457229)) (node (lf 7010555477762724118670) (lf 94568603549726) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100344827939109294114947140) (lf 131955757547606) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9298240007367613317292) (lf 891820483057057800) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 87421443301511) (lf 819750800632234030) (lf 87421443301511) (lf 87421443301511)) (node (lf 65424767508503) (lf 7084360466799689891884) (lf 65424767508503) (lf 65424767508503)) (node (lf 1761367) (lf 1062934733606715404) (lf 1761367) (lf 1761367)) (node (lf 16980549845) (lf 6789077440436839301140) (lf 16980549845) (lf 16980549845))) (node (node (lf 122606218043535) (lf 16107462768) (lf 122606218043535) (lf 122606218043535)) (node (lf 2056363) (lf 8265060175009817395246) (lf 2056363) (lf 2056363)) (node (lf 14832803997) (lf 936838892849070116) (lf 14832803997) (lf 14832803997)) (node (lf 17114603713) (lf 9002902928456405270596) (lf 17114603713) (lf 17114603713)))) (node (node (node (lf 2617434119) (lf 3342681) (lf 2617434119) (lf 2617434119)) (node (lf 15772016811) (lf 7084261378811794538524) (lf 15772016811) (lf 15772016811)) (node (lf 12027736550504451858498) (lf 139650862661696) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16040911015) (lf 1130538760359821392) (lf 16040911015) (lf 16040911015))) (node (node (lf 663601) (lf 783715955829489692) (lf 663601) (lf 663601)) (node (lf 7583834161) (lf 98966650126366) (lf 7583834161) (lf 7583834161)) (node (lf 130305886822541) (lf 16844546056) (lf 130305886822541) (lf 130305886822541)) (node (lf 1144046262788374702) (lf 1098992666072973320) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 7896026205551422750854) (lf 1080962877555081268) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653869361651826838) (lf 109962706092076) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510272597) (lf 1130511268139532302) (lf 6510272597) (lf 6510272597)) (node (lf 16577880247) (lf 9076843001849941131286) (lf 16577880247) (lf 16577880247))) (node (node (lf 794653) (lf 1144037461594194016) (lf 794653) (lf 794653)) (node (lf 16980123837) (lf 7379562419573154644020) (lf 16980123837) (lf 16980123837)) (node (lf 1843297) (lf 1130531060959739942) (lf 1843297) (lf 1843297)) (node (lf 3211529) (lf 8781713142954398154832) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7453250302387237781643) (lf 3162479) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915728511117) (lf 7084360458003596869660) (lf 103915728511117) (lf 103915728511117)) (node (lf 57729796874311) (lf 131954818023496) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908965) (lf 792710503452475400) (lf 1908965) (lf 1908965))) (node (node (lf 86321931657363) (lf 783715955963707422) (lf 86321931657363) (lf 86321931657363)) (node (lf 12282388627) (lf 9371810767442782191646) (lf 12282388627) (lf 12282388627)) (node (lf 132505178579145) (lf 96767425511432) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175194349) (lf 6493992581253686394892) (lf 16175194349) (lf 16175194349))) (node (node (lf 1677893641) (lf 900827140743299136) (lf 1677893641) (lf 1677893641)) (node (lf 12416639129) (lf 8265105209906579554348) (lf 12416639129) (lf 12416639129)) (node (lf 761883) (lf 882790749048438804) (lf 761883) (lf 761883)) (node (lf 16443580601) (lf 6789194543922755797030) (lf 16443580601) (lf 16443580601))) (node (node (lf 10773348927598900822020) (lf 86871619387416) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4228243487) (lf 117659824472116) (lf 4228243487) (lf 4228243487)) (node (lf 1925351) (lf 1044931880975925296) (lf 1925351) (lf 1925351)) (lf 3326245))))) (node (node (node (node (node (lf 155653) (lf 3326247) (lf 155653) (lf 155653)) (node (lf 15369412773) (lf 9371657641756916432920) (lf 15369412773) (lf 15369412773)) (node (lf 12953575583) (lf 8265096207105371308084) (lf 12953575583) (lf 12953575583)) (node (lf 1925315) (lf 1071953475719790619) (lf 1925315) (lf 1925315))) (node (node (lf 5167751181) (lf 3482023) (lf 5167751181) (lf 5167751181)) (node (lf 6936768500368374268044) (lf 7379562406379015110684) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436416069) (lf 9298122893429356281928) (lf 5436416069) (lf 5436416069)) (node (lf 7449960491) (lf 1107962482066030600) (lf 7449960491) (lf 7449960491))) (node (node (lf 86321931657349) (lf 10940039198) (lf 86321931657349) (lf 86321931657349)) (node (lf 31339638579237) (lf 7822338308443889827870) (lf 31339638579237) (lf 31339638579237)) (node (lf 131956429430984) (lf 138001863180296) (lf 131956429430984) (lf 131956429430984)) (node (lf 16175177961) (lf 7305703363693911605260) (lf 16175177961) (lf 16175177961))) (node (node (lf 3825410057) (lf 954868679756505152) (lf 3825410057) (lf 3825410057)) (node (lf 1515701) (lf 9371954890327439704108) (lf 1515701) (lf 1515701)) (node (lf 1810635) (lf 1130531059751780372) (lf 1810635) (lf 1810635)) (node (lf 1040507) (lf 8707691961886615994416) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1597579) (lf 3473723) (lf 1597579) (lf 1597579)) (node (lf 100617059360903) (lf 7527082313574408159256) (lf 100617059360903) (lf 100617059360903)) (node (lf 581699) (lf 9371864823832450269238) (lf 581699) (lf 581699)) (node (lf 16443580645) (lf 891820488761327684) (lf 16443580645) (lf 16443580645))) (node (node (lf 3154370575) (lf 3539325) (lf 3154370575) (lf 3154370575)) (node (lf 91277957943850287122169870) (lf 7896161312436369653788) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 127557309112516) (lf 9371900864724097204300) (lf 127557309112516) (lf 127557309112516)) (node (lf 130307900154029) (lf 1062940778772611080) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 47830433718291) (lf 900814494413422636) (lf 47830433718291) (lf 47830433718291)) (node (lf 134702591025301) (lf 8855401012569777553438) (lf 134702591025301) (lf 134702591025301)) (node (lf 117112149942421) (lf 1130484879725854732) (lf 117112149942421) (lf 117112149942421)) (node (lf 16309182643) (lf 7305703364793423233038) (lf 16309182643) (lf 16309182643))) (node (node (lf 103914386137229) (lf 1144024269602144328) (lf 103914386137229) (lf 103914386137229)) (node (lf 1548459) (lf 7822284274044454305838) (lf 1548459) (lf 1548459)) (node (lf 8389402717) (lf 1130534358420930582) (lf 8389402717) (lf 8389402717)) (node (lf 14093884496544902398014) (lf 8707746009480191049784) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 11074183301) (lf 3342663) (lf 11074183301) (lf 11074183301)) (node (lf 127555698213028) (lf 117657945423896) (lf 127555698213028) (lf 127555698213028)) (node (lf 125908377215173) (lf 112163071557696) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449927751) (lf 1130533262130511942) (lf 7449927751) (lf 7449927751))) (node (node (lf 663567) (lf 10939990040) (lf 663567) (lf 663567)) (node (lf 8781505959233624260750) (lf 9371720695450234617886) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912724082885) (lf 139653010145376) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826438324271) (lf 1098986069003108360) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 118209782161559) (lf 1008901984982138926) (lf 118209782161559) (lf 118209782161559)) (node (lf 93696104730989123407855638) (lf 8855247897879028072492) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116164807) (lf 698139315632504846) (lf 135804116164807) (lf 135804116164807)) (node (lf 9298262528114529304756) (lf 8707691946493453205524) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 8191210140077751713934) (lf 17046683715) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362575917) (lf 138550143057966) (lf 4362575917) (lf 4362575917)) (node (lf 8523620447) (lf 1071946881670430756) (lf 8523620447) (lf 8523620447)) (node (lf 1974497) (lf 9003074065242245660740) (lf 1974497) (lf 1974497)))) (node (node (node (lf 13355835527) (lf 3514795) (lf 13355835527) (lf 13355835527)) (node (lf 59926403964965) (lf 9371657643955939688476) (lf 59926403964965) (lf 59926403964965)) (node (lf 1035945575462789314) (lf 8855401031261475225664) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1908841) (lf 1130538761970434152) (lf 1908841) (lf 1908841))) (node (node (lf 12013707411) (lf 954848888547205148) (lf 12013707411) (lf 12013707411)) (node (lf 16174686383) (lf 100066161770526) (lf 16174686383) (lf 16174686383)) (node (lf 8707854107422429315212) (lf 137998104625160) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856946225) (lf 1108015258624950280) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1677910037) (lf 864791194952532022) (lf 1677910037) (lf 1677910037)) (node (lf 35737953542169) (lf 7822338316140471222316) (lf 35737953542169) (lf 35737953542169)) (node (lf 5839069209) (lf 1062934733740933134) (lf 5839069209) (lf 5839069209)) (node (lf 16577650871) (lf 8707655926492527198244) (lf 16577650871) (lf 16577650871))) (node (node (lf 303139) (lf 6346382606463792283672) (lf 303139) (lf 303139)) (node (lf 16980091053) (lf 8855301945472603127860) (lf 16980091053) (lf 16980091053)) (node (lf 123709958095056) (lf 1130538757541249062) (lf 123709958095056) (lf 123709958095056)) (node (lf 3162391) (lf 9076897092324469669996) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359023) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412526040113556504708) (lf 94568200896536) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114325175) (lf 9298239976024551850036) (lf 17114325175) (lf 17114325175)) (node (lf 1876069) (lf 1130537658700693552) (lf 1876069) (lf 1876069))) (node (node (lf 95118293049477) (lf 3277175) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709974640019669132) (lf 8855301932278463594524) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729259970569) (lf 9298239987019668127816) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943819) (lf 1107963581577674760) (lf 16040943819) (lf 16040943819))) (node (node (lf 117108257235077) (lf 1008893184392323102) (lf 117108257235077) (lf 117108257235077)) (node (lf 31339638464533) (lf 9298077834343338311710) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309199059) (lf 138002668584968) (lf 16309199059) (lf 16309199059)) (node (lf 132507057660081) (lf 7305793435686459179020) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 101165338640532) (lf 1144019869408149568) (lf 101165338640532) (lf 101165338640532)) (node (lf 12953526425) (lf 7822230230848925761582) (lf 12953526425) (lf 12953526425)) (node (lf 1827019) (lf 1130537656821645332) (lf 1827019) (lf 1827019)) (node (lf 2056427) (lf 8560172052492199690288) (lf 2056427) (lf 2056427)))) (node (node (node (lf 872488965) (lf 3408193) (lf 872488965) (lf 872488965)) (node (lf 12416508069) (lf 8264961083723387158552) (lf 12416508069) (lf 12416508069)) (node (lf 1630403) (lf 131953610063926) (lf 1630403) (lf 1630403)) (node (lf 15906676933) (lf 1044942876092203076) (lf 15906676933) (lf 15906676933))) (node (node (lf 86871016292486) (lf 3441023) (lf 86871016292486) (lf 86871016292486)) (node (lf 131403519221927) (lf 8855446047466539712540) (lf 131403519221927) (lf 131403519221927)) (node (lf 15772246155) (lf 9298167931624653324364) (lf 15772246155) (lf 15772246155)) (node (lf 130307497500845) (lf 1044931877552914440) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 47832447049751) (lf 1008900885470511148) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002857885867424759956) (lf 9371954882630858309662) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134705007206549) (lf 1130500272888872972) (lf 134705007206549) (lf 134705007206549)) (node (lf 68727329300533) (lf 9002803819577788989454) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 990895282651873428) (lf 1144026463994478659) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1564843) (lf 9298023799943902789678) (lf 1564843) (lf 1564843)) (node (lf 8389369933) (lf 792723704772952100) (lf 8389369933) (lf 8389369933)) (node (lf 9408965512754617893054) (lf 8781587028970692018232) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1105927) (lf 3457357) (lf 1105927) (lf 1105927)) (node (lf 3020251147) (lf 139648178307096) (lf 3020251147) (lf 3020251147)) (node (lf 125907840311429) (lf 9298077853035035983936) (lf 125907840311429) (lf 125907840311429)) (node (lf 6912794663) (lf 1044949473161969744) (lf 6912794663) (lf 6912794663))) (node (node (lf 5435924489) (lf 963853888912908312) (lf 5435924489) (lf 5435924489)) (node (lf 62125695688749) (lf 7822203200455068467230) (lf 62125695688749) (lf 62125695688749)) (node (lf 112713566560397) (lf 8855446078252865290324) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192058031) (lf 1062958370958917640) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 118208171532423) (lf 864790088998453300) (lf 118208171532423) (lf 118208171532423)) (node (lf 135802102669463) (lf 105564659515436) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116066455) (lf 747682759824424974) (lf 135804116066455) (lf 135804116066455)) (node (lf 69826975162455) (lf 7674584207470803320854) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 6509813785) (lf 1135023665269669972) (lf 6509813785) (lf 6509813785)) (node (lf 8389107765) (lf 9371909855430677545006) (lf 8389107765) (lf 8389107765)) (node (lf 8523603999) (lf 792724804284579878) (lf 8523603999) (lf 8523603999)) (node (lf 3195139) (lf 8781587036667273412678) (lf 3195139) (lf 3195139)))) (node (node (node (lf 891803995751956615) (lf 3342691) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 59926403915789) (lf 8855211860285916020764) (lf 59926403915789) (lf 59926403915789)) (node (lf 1035945575395639430) (lf 9371954901322555981888) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13282160193960349040712) (lf 1108015258624950299) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 7748434236364146507923) (lf 1080949679992627228) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16174817457) (lf 9297978755151535980574) (lf 16174817457) (lf 16174817457)) (node (lf 62128917192781) (lf 137998641561608) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129722695729) (lf 6493893502061884063756) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 31337759301641) (lf 12215148598) (lf 31337759301641) (lf 31337759301641)) (node (lf 106115288719541) (lf 116559775957036) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510157849) (lf 1130493676355878932) (lf 6510157849) (lf 6510157849)) (node (lf 16577896681) (lf 8560226089090658467876) (lf 16577896681) (lf 16577896681))) (node (node (lf 1400995) (lf 8264843990133075312664) (lf 1400995) (lf 1400995)) (node (lf 4362592311) (lf 9298059832039456702516) (lf 4362592311) (lf 4362592311)) (node (lf 827459) (lf 1130504673351368752) (lf 827459) (lf 827459)) (lf 3391773)))) (node (node (node (node (lf 1335429) (lf 3359031) (lf 1335429) (lf 1335429)) (node (lf 10847144912193109418018) (lf 6641611576436974796824) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1581121) (lf 8265006136212335362102) (lf 1581121) (lf 1581121)) (node (lf 7047258149) (lf 936849887965347896) (lf 7047258149) (lf 7047258149))) (node (node (lf 774704907278172292) (lf 3187075) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 61026184060971) (lf 8855355975473992138780) (lf 61026184060971) (lf 61026184060971)) (node (lf 7047028745) (lf 117661435084876) (lf 7047028745) (lf 7047028745)) (node (lf 68726792478765) (lf 747680004065902600) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 117110136348821) (lf 1134993975838007326) (lf 117110136348821) (lf 117110136348821)) (node (lf 93091568025198314593337380) (lf 123155906297886) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8929188018558074372242) (lf 138004547862536) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16174948529) (lf 8707800028486463782924) (lf 16174948529) (lf 16174948529))) (node (node (lf 253979) (lf 13423370312) (lf 253979) (lf 253979)) (node (lf 499739) (lf 100067235512366) (lf 499739) (lf 499739)) (node (lf 2056403) (lf 792718756635082774) (lf 2056403) (lf 2056403)) (node (lf 14020088513050675216444) (lf 8707800048277673082928) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 2483134469) (lf 3178821) (lf 2483134469) (lf 2483134469)) (node (lf 15637880999) (lf 8855301930079440338968) (lf 15637880999) (lf 15637880999)) (node (lf 46734412161093) (lf 8855401025763917086774) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369543845) (lf 1130534361507938372) (lf 15369543845) (lf 15369543845))) (node (node (lf 783713206178758790) (lf 702645109250031640) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 96218744414351) (lf 6420241643651337650206) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928820162629) (lf 138552693194836) (lf 59928820162629) (lf 59928820162629)) (node (lf 8855504637150434525356) (lf 936849882931986440) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 87421443301523) (lf 1144008874291871788) (lf 87421443301523) (lf 87421443301523)) (node (lf 34638441930791) (lf 7895990184446622285868) (lf 34638441930791) (lf 34638441930791)) (node (lf 1098999269653364884) (lf 1130512367516958732) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16443662549) (lf 9002947934765865107470) (lf 16443662549) (lf 16443662549))) (node (node (lf 2080563215) (lf 14362001475) (lf 2080563215) (lf 2080563215)) (node (lf 1466523) (lf 9298059828740921819182) (lf 1466523) (lf 1466523)) (node (lf 16980386013) (lf 1130511269615927332) (lf 16980386013) (lf 16980386013)) (node (lf 2089153) (lf 8560181070686570725444) (lf 2089153) (lf 2089153)))) (node (node (node (lf 4764803079) (lf 3178841) (lf 4764803079) (lf 4764803079)) (node (lf 11611234443) (lf 9298239960631389061144) (lf 11611234443) (lf 11611234443)) (node (lf 8412670170696942895236) (lf 123158187999296) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257831) (lf 1071971070926241872) (lf 15638257831) (lf 15638257831))) (node (node (lf 401417) (lf 734173611149213724) (lf 401417) (lf 401417)) (node (lf 4362477613) (lf 9371729702649489375262) (lf 4362477613) (lf 4362477613)) (node (lf 114912724033677) (lf 8855446079352376918102) (lf 114912724033677) (lf 114912724033677)) (node (lf 1144046262788374758) (lf 1044949469739221000) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 7896026205551489900690) (lf 12080144436) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9076653869361651925158) (lf 9298023798844391161900) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108003719927611542) (lf 828747553117241358) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 13798700558169410289718) (lf 8707745990788493377558) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 237593) (lf 1080987066810892384) (lf 237593) (lf 237593)) (node (lf 12953559221) (lf 9372080992216517935150) (lf 12953559221) (lf 12953559221)) (node (lf 17114587351) (lf 1130512369261789222) (lf 17114587351) (lf 17114587351)) (node (lf 3482023) (lf 9076861042636729712710) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13624254603) (lf 3309929) (lf 13624254603) (lf 13624254603)) (node (lf 90673421238059478307602444) (lf 8264925057125391384604) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 57729259987013) (lf 9371864833728054919240) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257865) (lf 1130537662861443182) (lf 15638257865) (lf 15638257865))) (node (node (lf 46731190542357) (lf 1144000075715338268) (lf 46731190542357) (lf 46731190542357)) (node (lf 12282405043) (lf 7822284265248361283614) (lf 12282405043) (lf 12282405043)) (node (lf 7583965257) (lf 137999715434504) (lf 7583965257) (lf 7583965257)) (node (lf 13577312605488242360368) (lf 8559928838321111941132) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 3825410069) (lf 1135007172595253302) (lf 3825410069) (lf 3825410069)) (node (lf 12953526455) (lf 8265096202707324796972) (lf 12953526455) (lf 12953526455)) (node (lf 1549291054011318296) (lf 1130500273425743892) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 16577798329) (lf 9076734923155465437220) (lf 16577798329) (lf 16577798329))) (node (node (lf 55528894341157) (lf 6420178589958019465240) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228309039) (lf 8855355988668131672116) (lf 4228309039) (lf 4228309039)) (node (lf 1925349) (lf 1130512369932877872) (lf 1925349) (lf 1925349)) (lf 3195173)))) (node (node (node (node (lf 1335431) (lf 3277113) (lf 1335431) (lf 1335431)) (node (lf 11745419399) (lf 8855220865286147522584) (lf 11745419399) (lf 11745419399)) (node (lf 12953559217) (lf 8855337975369133785142) (lf 12953559217) (lf 12953559217)) (node (lf 7852564549) (lf 1130533261190987832) (lf 7852564549) (lf 7852564549))) (node (node (lf 7527046286980775231620) (lf 3416479) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 61026049810471) (lf 123155772080156) (lf 61026049810471) (lf 61026049810471)) (node (lf 128107132035269) (lf 7896161338824648720460) (lf 128107132035269) (lf 128107132035269)) (node (lf 68726792233005) (lf 1071939182068416520) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7822230218758660702340) (lf 810742501865848876) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702322573461) (lf 8265096195010743402526) (lf 134702322573461) (lf 134702322573461)) (node (lf 7852433429) (lf 138005084798984) (lf 7852433429) (lf 7852433429)) (node (lf 16443662547) (lf 6493992582353198022670) (lf 16443662547) (lf 16443662547))) (node (node (lf 1269907) (lf 1080973869248479299) (lf 1269907) (lf 1269907)) (node (lf 417835) (lf 9297978763947629002798) (lf 417835) (lf 417835)) (node (lf 9224371956932425629850) (lf 1130512368188047382) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9335178535360133824700) (lf 9003074054247129382960) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4630814725) (lf 3162439) (lf 4630814725) (lf 4630814725)) (node (lf 15637881009) (lf 8855337958876459368472) (lf 15637881009) (lf 15637881009)) (node (lf 97926681079912863791333380) (lf 9371954895824997842998) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986815079) (lf 1130517868967493702) (lf 7986815079) (lf 7986815079))) (node (node (lf 122889) (lf 819738699561877528) (lf 122889) (lf 122889)) (node (lf 8781505959783715651750) (lf 7895981169550786134046) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100344237589254090412032012) (lf 138552827412566) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1957999) (lf 936856480001851400) (lf 1957999) (lf 1957999))) (node (node (lf 100615985504407) (lf 900827139535339566) (lf 100615985504407) (lf 100615985504407)) (node (lf 65424633258023) (lf 7379508371979579588652) (lf 65424633258023) (lf 65424633258023)) (node (lf 7986667591) (lf 1130533258238197772) (lf 7986667591) (lf 7986667591)) (node (lf 16980549813) (lf 7674584206371291693076) (lf 16980549813) (lf 16980549813))) (node (node (lf 855771350710796430) (lf 16107044931) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 2056347) (lf 116559910174766) (lf 2056347) (lf 2056347)) (node (lf 16980353229) (lf 1130517866685792292) (lf 16980353229) (lf 16980353229)) (node (lf 2072817) (lf 8560226106682844512324) (lf 2072817) (lf 2072817)))) (node (node (node (lf 4764917767) (lf 3359067) (lf 4764917767) (lf 4764917767)) (node (lf 15771984011) (lf 86871887822876) (lf 15771984011) (lf 15771984011)) (node (lf 12027736542807803314182) (lf 8265096213702441074752) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577781959) (lf 1062977065811017832) (lf 16577781959) (lf 16577781959))) (node (node (lf 1204243) (lf 819740898585133084) (lf 1204243) (lf 1204243)) (node (lf 11879702701) (lf 8264952079822667284510) (lf 11879702701) (lf 11879702701)) (node (lf 8707854109071898132676) (lf 138004682096667) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1144046262788341934) (lf 1107999865461932040) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1253401) (lf 1080962874132160564) (lf 1253401) (lf 1253401)) (node (lf 1515577) (lf 8265042159511796252716) (lf 1515577) (lf 1515577)) (node (lf 5839167561) (lf 891797947900542990) (lf 5839167561) (lf 5839167561)) (node (lf 17114783959) (lf 9076861016248450646038) (lf 17114783959) (lf 17114783959))) (node (node (lf 532505) (lf 1135039058432458864) (lf 532505) (lf 532505)) (node (lf 12685058221) (lf 7527136372163099492404) (lf 12685058221) (lf 12685058221)) (node (lf 794719) (lf 1062940781927301158) (lf 794719) (lf 794719)) (node (lf 3260681) (lf 9076861048134287851600) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1155085) (lf 3285391) (lf 1155085) (lf 1155085)) (node (lf 130304812916909) (lf 98966515908636) (lf 130304812916909) (lf 130304812916909)) (node (lf 44535120453641) (lf 138551887888456) (lf 44535120453641) (lf 44535120453641)) (node (lf 1974505) (lf 891789696731021320) (lf 1974505) (lf 1974505))) (node (node (lf 99516071190675) (lf 810734798842003486) (lf 99516071190675) (lf 99516071190675)) (node (lf 16308953267) (lf 7527172388865490616350) (lf 16308953267) (lf 16308953267)) (node (lf 132506252353737) (lf 138000520839176) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192107217) (lf 7674584201973245181964) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 3825410069) (lf 918839882200670272) (lf 3825410069) (lf 3825410069)) (node (lf 12953526453) (lf 8855401020266358947884) (lf 12953526453) (lf 12953526453)) (node (lf 778315) (lf 1130511268542185492) (lf 778315) (lf 778315)) (node (lf 1908921) (lf 8707745999584586399782) (lf 1908921) (lf 1908921))) (node (node (lf 12148121765) (lf 7822131139562495524888) (lf 12148121765) (lf 12148121765)) (node (lf 8523341871) (lf 123157382692916) (lf 8523341871) (lf 8523341871)) (node (lf 1990887) (lf 1130531061630828592) (lf 1990887) (lf 1990887)) (lf 3162407))))) (node (node (node (node (node (lf 286725) (lf 3375405) (lf 286725) (lf 286725)) (node (lf 15369281669) (lf 7084324427007554584600) (lf 15369281669) (lf 15369281669)) (node (lf 17114341567) (lf 8855446060660679245876) (lf 17114341567) (lf 17114341567)) (node (lf 1925283) (lf 1071953478740197424) (lf 1925283) (lf 1925283))) (node (node (lf 95118293049483) (lf 3277173) (lf 95118293049483) (lf 95118293049483)) (node (lf 8707709976289488486564) (lf 105563585773596) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57729796874309) (lf 8855446071655795523656) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040960235) (lf 1062927584632881160) (lf 16040960235) (lf 16040960235))) (node (node (lf 99516339658901) (lf 10603749406) (lf 99516339658901) (lf 99516339658901)) (node (lf 64325255864371) (lf 7896125284738862252062) (lf 64325255864371) (lf 64325255864371)) (node (lf 1728595) (lf 108862053597192) (lf 1728595) (lf 1728595)) (node (lf 132507057856721) (lf 7674638245168773726220) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 101715094462613) (lf 963875884313002048) (lf 101715094462613) (lf 101715094462613)) (node (lf 12416622745) (lf 9372026947921477763116) (lf 12416622745) (lf 12416622745)) (node (lf 2056413) (lf 1062934734143586324) (lf 2056413) (lf 2056413)) (node (lf 2072827) (lf 8781478938181588418608) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1597587) (lf 3522875) (lf 1597587) (lf 1597587)) (node (lf 127005875364007) (lf 98966247473176) (lf 127005875364007) (lf 127005875364007)) (node (lf 614467) (lf 116560447045686) (lf 614467) (lf 614467)) (node (lf 15638241477) (lf 1130512371275055172) (lf 15638241477) (lf 15638241477))) (node (node (lf 96217938911371) (lf 3359103) (lf 96217938911371) (lf 96217938911371)) (node (lf 91277957943850287122137102) (lf 9371900838335818137628) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12175328511995280900106) (lf 8855401037858544992332) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 132507057823917) (lf 882802288551657480) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 47832447000599) (lf 918828892922937388) (lf 47832447000599) (lf 47832447000599)) (node (lf 134702322458773) (lf 9371909846634584522782) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704470319253) (lf 1130493675819008012) (lf 134704470319253) (lf 134704470319253)) (node (lf 9224480056519836713138) (lf 7674638246268285353998) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 121506572181645) (lf 13690830915) (lf 121506572181645) (lf 121506572181645)) (node (lf 1548443) (lf 7896071250339426730030) (lf 1548443) (lf 1548443)) (node (lf 6510321693) (lf 1130537656955863062) (lf 6510321693) (lf 6510321693)) (node (lf 14093884496544365527102) (lf 8781532985775163473976) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 13221666949) (lf 3293515) (lf 13221666949) (lf 13221666949)) (node (lf 127555698294950) (lf 123155503644696) (lf 127555698294950) (lf 127555698294950)) (node (lf 117111478853765) (lf 7822338327135587500096) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449927719) (lf 1130534361642156102) (lf 7449927719) (lf 7449927719))) (node (node (lf 5436219407) (lf 10201096216) (lf 5436219407) (lf 5436219407)) (node (lf 1450033) (lf 6715398556030482104350) (lf 1450033) (lf 1450033)) (node (lf 130306155323595) (lf 139654083887216) (lf 130306155323595) (lf 130306155323595)) (node (lf 110621361578709332567834670) (lf 1107993268392067080) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 100615985488019) (lf 1080959579020197934) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717107957911) (lf 9297969755648862617644) (lf 101717107957911) (lf 101717107957911)) (node (lf 118211661586583) (lf 1130484879860072462) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023543) (lf 8707800032884510294036) (lf 2023543) (lf 2023543))) (node (node (lf 253981) (lf 1008922875703066708) (lf 253981) (lf 253981)) (node (lf 8389140541) (lf 8265096203806836424750) (lf 8389140541) (lf 8389140541)) (node (lf 6510338079) (lf 1130534359360454692) (lf 6510338079) (lf 6510338079)) (node (lf 1974465) (lf 9076861041537218084932) (lf 1974465) (lf 1974465)))) (node (node (node (lf 11208417415) (lf 3162467) (lf 11208417415) (lf 11208417415)) (node (lf 26941055082509) (lf 7527046286976412385308) (lf 26941055082509) (lf 26941055082509)) (node (lf 963880284776317062) (lf 9371909865326282195008) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 62129454227529) (lf 1130534364192292972) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 14161191059) (lf 963856087936163868) (lf 14161191059) (lf 14161191059)) (node (lf 12953460909) (lf 7822239229252087496734) (lf 12953460909) (lf 12953460909)) (node (lf 8707854109071898083468) (lf 85221680726024) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129856913489) (lf 1108016358136594440) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1677910025) (lf 900819991971561526) (lf 1677910025) (lf 1677910025)) (node (lf 1405154423445291032) (lf 7896125292435443646508) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 6510256201) (lf 1071941932995690510) (lf 6510256201) (lf 6510256201)) (node (lf 140204310192311) (lf 7674674287159932289060) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 319523) (lf 6641530511643681980440) (lf 319523) (lf 319523)) (node (lf 16980091037) (lf 7896107282434980642868) (lf 16980091037) (lf 16980091037)) (node (lf 843877) (lf 828759092217905179) (lf 843877) (lf 843877)) (lf 3277079)))) (node (node (node (node (lf 1106053) (lf 3457327) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 8855211858086892765208) (lf 1368103) (lf 1368103)) (node (lf 12819226783) (lf 7379562420672666271798) (lf 12819226783) (lf 12819226783)) (node (lf 7315726437) (lf 1130538758212337712) (lf 7315726437) (lf 7315726437))) (node (node (lf 112710479093893) (lf 3309943) (lf 112710479093893) (lf 112710479093893)) (node (lf 8707709976289488437388) (lf 9371810766343270563868) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7047094345) (lf 9372026963314640552008) (lf 7047094345) (lf 7047094345)) (node (lf 16040943787) (lf 675621309442588680) (lf 16040943787) (lf 16040943787))) (node (node (lf 117110136316053) (lf 1008895937332641822) (lf 117110136316053) (lf 117110136316053)) (node (lf 64325255864357) (lf 9371864810638310735902) (lf 64325255864357) (lf 64325255864357)) (node (lf 14295916691) (lf 127553751547912) (lf 14295916691) (lf 14295916691)) (node (lf 16175145169) (lf 9076680866765797359628) (lf 16175145169) (lf 16175145169))) (node (node (lf 12349284502) (lf 1144019866924638272) (lf 12349284502) (lf 12349284502)) (node (lf 1515673) (lf 8264952088618760306734) (lf 1515673) (lf 1515673)) (node (lf 2056415) (lf 1130538756333289492) (lf 2056415) (lf 2056415)) (node (lf 2072701) (lf 8707746005082144538672) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1409359877) (lf 3473729) (lf 1409359877) (lf 1409359877)) (node (lf 15637733541) (lf 105563317338136) (lf 15637733541) (lf 15637733541)) (node (lf 1663171) (lf 138550679928886) (lf 1663171) (lf 1663171)) (node (lf 15906676901) (lf 1130531062973005892) (lf 15906676901) (lf 15906676901))) (node (node (lf 95667109314694) (lf 3473791) (lf 95667109314694) (lf 95667109314694)) (node (lf 105015240155279) (lf 9298167905236374257692) (lf 105015240155279) (lf 105015240155279)) (node (lf 1053954476615417994) (lf 9371954907919625748556) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127393965) (lf 1062946276330831880) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 47832446984199) (lf 1080958479508570156) (lf 47832446984199) (lf 47832446984199)) (node (lf 9002839869819446395028) (lf 9298239963929923944478) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704470204565) (lf 1130504670935449612) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727329169461) (lf 7674674275065304383502) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 990895282651873420) (lf 14228414548) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1564827) (lf 9371810776238875213870) (lf 1564827) (lf 1564827)) (node (lf 8389369885) (lf 1130500274499485732) (lf 8389369885) (lf 8389369885)) (node (lf 2089213) (lf 9076734934150581715000) (lf 2089213) (lf 2089213)))) (node (node (node (lf 1006706695) (lf 3490125) (lf 1006706695) (lf 1006706695)) (node (lf 7181017131) (lf 8855392002071987912728) (lf 7181017131) (lf 7181017131)) (node (lf 8412670172896167502018) (lf 9371864829330008408128) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040927463) (lf 1130531063778312272) (lf 16040927463) (lf 16040927463))) (node (node (lf 401421) (lf 1008895936929988632) (lf 401421) (lf 401421)) (node (lf 4362477615) (lf 7895990176750040891422) (lf 4362477615) (lf 4362477615)) (node (lf 130305886871693) (lf 9371954912317672259668) (lf 130305886871693) (lf 130305886871693)) (node (lf 140203907735727) (lf 1071965570347876360) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 118209782210711) (lf 900818892459933748) (lf 118209782210711) (lf 118209782210711)) (node (lf 135801968418967) (lf 7822284272944942678060) (lf 135801968418967) (lf 135801968418967)) (node (lf 1108007568553951430) (lf 1130494775464869902) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 69826975162423) (lf 7305658333195195957270) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 532511) (lf 1144030862041055299) (lf 532511) (lf 532511)) (node (lf 4094009373) (lf 8855446057362144362542) (lf 4094009373) (lf 4094009373)) (node (lf 15101321431) (lf 1130500274633703462) (lf 15101321431) (lf 15101321431)) (node (lf 3219847) (lf 8707908146763358076998) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9740205143286557491204) (lf 3178857) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 90673421238059478307651620) (lf 9297933718055750565916) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1646665) (lf 9298239982621621616704) (lf 1646665) (lf 1646665)) (node (lf 1621353597059760200) (lf 1108015261108060268) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1220629) (lf 1134996726765027356) (lf 1220629) (lf 1220629)) (node (lf 1080969475564880044) (lf 9371765731446508404766) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 6510223437) (lf 85222217662472) (lf 6510223437) (lf 6510223437)) (node (lf 62129722499121) (lf 7231763265011608305676) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1677910025) (lf 12214362166) (lf 1677910025) (lf 1677910025)) (node (lf 101717107974297) (lf 117659287601196) (lf 101717107974297) (lf 101717107974297)) (node (lf 1549291054145634376) (lf 1130494775867523092) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 16577896633) (lf 8707800041680603316260) (lf 16577896633) (lf 16577896633))) (node (node (lf 1466531) (lf 8855139800492854706200) (lf 1466531) (lf 1466531)) (node (lf 4362592303) (lf 9371846808334429126708) (lf 4362592303) (lf 4362592303)) (node (lf 827427) (lf 882802294390292528) (lf 827427) (lf 827427)) (lf 3359007)))) (node (node (node (node (lf 1597573) (lf 3408183) (lf 1597573) (lf 1597573)) (node (lf 10847144907794593103878) (lf 7084333434206809341976) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4362543153) (lf 8855301946572114755638) (lf 4362543153) (lf 4362543153)) (node (lf 7852630117) (lf 1130517868027969592) (lf 7852630117) (lf 7852630117))) (node (node (lf 918820095354028164) (lf 3219847) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 26941189316623) (lf 9298077833243826683932) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912455614661) (lf 123158993305676) (lf 114912455614661) (lf 114912455614661)) (node (lf 68727060930637) (lf 828744798566531080) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 6641530511650192507012) (lf 1144003926154002462) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93091568025198314593337364) (lf 131951999451166) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1744981) (lf 130852286480392) (lf 1744981) (lf 1744981)) (node (lf 8892402629997261095088) (lf 8781587004781436207116) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 221203) (lf 963880284506996808) (lf 221203) (lf 221203)) (node (lf 1007677) (lf 7822239238048180518958) (lf 1007677) (lf 1007677)) (node (lf 1728667) (lf 1130500273559961622) (lf 1728667) (lf 1728667)) (node (lf 14020088513050138345532) (lf 8781587024572645507120) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 4630618117) (lf 3195205) (lf 4630618117) (lf 4630618117)) (node (lf 12416589989) (lf 9371810764144247308312) (lf 12416589989) (lf 12416589989)) (node (lf 55531042086981) (lf 9371909859828724056118) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003074085041038983332) (lf 1130537660042870852) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1006739465) (lf 711652308504789016) (lf 1006739465) (lf 1006739465)) (node (lf 131403384971407) (lf 6715389548831227346974) (lf 131403384971407) (lf 131403384971407)) (node (lf 44535388872717) (lf 139652204838996) (lf 44535388872717) (lf 44535388872717)) (node (lf 9298240007368015970476) (lf 1062950674377408520) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 100615582834835) (lf 1144008871808360492) (lf 100615582834835) (lf 100615582834835)) (node (lf 31339772698647) (lf 8264925065921484406828) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098995421161226388) (lf 1130517865075179532) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16443662517) (lf 9076734911060837531662) (lf 16443662517) (lf 16443662517))) (node (node (lf 86441664369572064459407374) (lf 15033720928) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 2056371) (lf 9371846805035894243374) (lf 2056371) (lf 2056371)) (node (lf 15101304989) (lf 891802896575283236) (lf 15101304989) (lf 15101304989)) (node (lf 17114734817) (lf 8707755023276515573828) (lf 17114734817) (lf 17114734817)))) (node (node (node (lf 2617368583) (lf 3211609) (lf 2617368583) (lf 2617368583)) (node (lf 15772000427) (lf 9372026936926361485336) (lf 15772000427) (lf 15772000427)) (node (lf 8412670172895966150788) (lf 131954281152576) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577847527) (lf 1130534362313244752) (lf 16577847527) (lf 16577847527))) (node (node (lf 663561) (lf 711654507528044572) (lf 663561) (lf 663561)) (node (lf 62126769446957) (lf 7084360459103108497438) (lf 62126769446957) (lf 62126769446957)) (node (lf 130306155323533) (lf 9298240000213807661152) (lf 130306155323533) (lf 130306155323533)) (node (lf 9372026984762366017710) (lf 1062963868517138440) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 7896026202252887867526) (lf 963869282075697204) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653869361651925142) (lf 9371810775139363586092) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568553853078) (lf 1130504671069667342) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17114783987) (lf 8560181045397803286550) (lf 17114783987) (lf 17114783987))) (node (node (lf 6509797401) (lf 1080987068958376032) (lf 6509797401) (lf 6509797401)) (node (lf 12953559213) (lf 7379517383576880857140) (lf 12953559213) (lf 12953559213)) (node (lf 14967038111) (lf 936839992360697894) (lf 14967038111) (lf 14967038111)) (node (lf 3547567) (lf 8707908152260916215888) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11476787339) (lf 3342697) (lf 11476787339) (lf 11476787339)) (node (lf 97318390243469) (lf 8855220867485170778140) (lf 97318390243469) (lf 97318390243469)) (node (lf 40136939708425) (lf 117661166649416) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908967) (lf 1130538762373087342) (lf 1908967) (lf 1908967))) (node (node (lf 46732801155093) (lf 774708756708950046) (lf 46732801155093) (lf 46732801155093)) (node (lf 12148170899) (lf 8265006123018195828766) (lf 12148170899) (lf 12148170899)) (node (lf 7584096337) (lf 91269867290632) (lf 7584096337) (lf 7584096337)) (node (lf 13577312604388730732592) (lf 8707502790911056789516) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 204821) (lf 1144014371850010678) (lf 204821) (lf 204821)) (node (lf 12416639129) (lf 8855392013067104190508) (lf 12416639129) (lf 12416639129)) (node (lf 778333) (lf 1130504671472320532) (lf 778333) (lf 778333)) (node (lf 2007273) (lf 8707908128071660404772) (lf 2007273) (lf 2007273))) (node (node (lf 10773348927599370608674) (lf 7084261376612771282968) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 4228309023) (lf 9298077846437966217268) (lf 4228309023) (lf 4228309023)) (node (lf 1990885) (lf 936845489918836784) (lf 1990885) (lf 1990885)) (lf 3260709)))) (node (node (node (node (lf 1597575) (lf 3309881) (lf 1597575) (lf 1597575)) (node (lf 15503581351) (lf 9371729699350954491928) (lf 15503581351) (lf 15503581351)) (node (lf 12953526449) (lf 9371846809433940754486) (lf 12953526449) (lf 12953526449)) (node (lf 7852564517) (lf 1130534360702631992) (lf 7852564517) (lf 7852564517))) (node (node (lf 918828892453707908) (lf 3441021) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 61026049777679) (lf 131951865233436) (lf 61026049777679) (lf 61026049777679)) (node (lf 114362699792580) (lf 8265096220299510841420) (lf 114362699792580) (lf 114362699792580)) (node (lf 110016382146554406048989228) (lf 936838887815544840) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7822230220957683957892) (lf 819749701120606252) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 103916265447573) (lf 8855392005370522796062) (lf 103916265447573) (lf 103916265447573)) (node (lf 64327135043605) (lf 135250333057032) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662515) (lf 7674584203072756809742) (lf 16443662515) (lf 16443662515))) (node (node (lf 1269899) (lf 1080973874818842696) (lf 1269899) (lf 1269899)) (node (lf 94905178124558540946620442) (lf 9371765740242601426990) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810525) (lf 1130531059885998102) (lf 1810525) (lf 1810525)) (node (lf 2089087) (lf 9076861030542101807152) (lf 2089087) (lf 2089087)))) (node (node (node (lf 10000375941) (lf 3211591) (lf 10000375941) (lf 10000375941)) (node (lf 101166882275492) (lf 112160387203096) (lf 101166882275492) (lf 101166882275492)) (node (lf 97926681115941660810297348) (lf 109964048269376) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274567) (lf 1044943975603830854) (lf 7047274567) (lf 7047274567))) (node (node (lf 3288457225) (lf 864780748853870616) (lf 3288457225) (lf 3288457225)) (node (lf 8781442908838841073806) (lf 8264916051025648255006) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344827885064449117683724) (lf 139652339056726) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 69826572574827) (lf 1044942872669356040) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 118208171548823) (lf 11677491246) (lf 118208171548823) (lf 118208171548823)) (node (lf 65425170161703) (lf 7527082324569524437036) (lf 65425170161703) (lf 65425170161703)) (node (lf 5839052823) (lf 1130534357749841932) (lf 5839052823) (lf 5839052823)) (node (lf 16443547861) (lf 7231916391796985692180) (lf 16443547861) (lf 16443547861))) (node (node (lf 999886538786652302) (lf 16912769148) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 9224227824150015983770) (lf 117659421818926) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14832738461) (lf 1130531060825522212) (lf 14832738461) (lf 14832738461)) (node (lf 2072801) (lf 8707800059272789360708) (lf 2072801) (lf 2072801)))) (node (node (node (lf 4765048839) (lf 3473755) (lf 4765048839) (lf 4765048839)) (node (lf 8633859947400709554314) (lf 7895918118056491204636) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 98531217821732469624815622) (lf 8855392024062220468288) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781927) (lf 1130533264412213352) (lf 16577781927) (lf 16577781927))) (node (node (lf 1543675923) (lf 918820090991370268) (lf 1543675923) (lf 1543675923)) (node (lf 106114751783085) (lf 7084369466302363254814) (lf 106114751783085) (lf 106114751783085)) (node (lf 8117504253868195217548) (lf 138005084799003) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1144045712696983726) (lf 1062977062656868360) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1677910037) (lf 1135006073083625524) (lf 1677910037) (lf 1677910037)) (node (lf 35737953558581) (lf 8855337969871575646252) (lf 35737953558581) (lf 35737953558581)) (node (lf 5839167513) (lf 1130512367651176462) (lf 5839167513) (lf 5839167513)) (node (lf 17114783927) (lf 7674593222366639472676) (lf 17114783927) (lf 17114783927))) (node (node (lf 794649) (lf 1135039055815114819) (lf 794649) (lf 794649)) (node (lf 12685058205) (lf 105565196386356) (lf 12685058205) (lf 12685058205)) (node (lf 794705) (lf 1130533259983028262) (lf 794705) (lf 794705)) (node (lf 3293449) (lf 9003074085033454960744) (lf 3293449) (lf 3293449)))) (node (node (node (lf 3020005387) (lf 3375473) (lf 3020005387) (lf 3020005387)) (node (lf 130304007577741) (lf 100066027552796) (lf 130304007577741) (lf 130304007577741)) (node (lf 7047028807) (lf 139651399532616) (lf 7047028807) (lf 7047028807)) (node (lf 16175145161) (lf 936825693675814920) (lf 16175145161) (lf 16175145161))) (node (node (lf 117108257235091) (lf 864780749256523806) (lf 117108257235091) (lf 117108257235091)) (node (lf 16308920467) (lf 109961766567966) (lf 16308920467) (lf 16308920467)) (node (lf 123159329734856) (lf 101165472088072) (lf 123159329734856) (lf 123159329734856)) (node (lf 16175194321) (lf 6494001588452941152268) (lf 16175194321) (lf 16175194321))) (node (node (lf 3825410057) (lf 12885426211) (lf 3825410057) (lf 3825410057)) (node (lf 106115288703129) (lf 9371909854331165917228) (lf 106115288703129) (lf 106115288703129)) (node (lf 104576584825608356753915930) (lf 1130512368053829652) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 135256306679992) (lf 7674737338654227218470) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 11611185285) (lf 8264852997332330070040) (lf 11611185285) (lf 11611185285)) (node (lf 8523341855) (lf 131953475846196) (lf 8523341855) (lf 8523341855)) (node (lf 1892547) (lf 1062946276330831899) (lf 1892547) (lf 1892547)) (lf 3211559))))) (node (node (node (node (node (lf 548869) (lf 3391789) (lf 548869) (lf 548869)) (node (lf 99517413499013) (lf 7379472332187444281368) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819292335) (lf 9298167918430513791028) (lf 12819292335) (lf 12819292335)) (node (lf 1990819) (lf 1130534360165761072) (lf 1990819) (lf 1990819))) (node (node (lf 112710479093899) (lf 3162487) (lf 112710479093899) (lf 112710479093899)) (node (lf 8707655931444491223180) (lf 7822284264148849655836) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7047028805) (lf 9298167929425630068808) (lf 7047028805) (lf 7047028805)) (node (lf 15906726091) (lf 1071934784021839880) (lf 15906726091) (lf 15906726091))) (node (node (lf 117108525703317) (lf 954849988058832926) (lf 117108525703317) (lf 117108525703317)) (node (lf 29140480991253) (lf 8265060166213724373022) (lf 29140480991253) (lf 29140480991253)) (node (lf 5839167571) (lf 138001997414408) (lf 5839167571) (lf 5839167571)) (node (lf 16175177937) (lf 8560081960708442816524) (lf 16175177937) (lf 16175177937))) (node (node (lf 101165338640532) (lf 963875879145463872) (lf 101165338640532) (lf 101165338640532)) (node (lf 12953526425) (lf 7379508373079091216430) (lf 12953526425) (lf 12953526425)) (node (lf 1810587) (lf 1130533258775068692) (lf 1810587) (lf 1810587)) (node (lf 2089211) (lf 9076626843361478115376) (lf 2089211) (lf 2089211)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 8264952076524132401176) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 680003) (lf 117659958689846) (lf 680003) (lf 680003)) (node (lf 15638241445) (lf 936856485035114564) (lf 15638241445) (lf 15638241445))) (node (node (lf 96217938911367) (lf 3383707) (lf 96217938911367) (lf 96217938911367)) (node (lf 97318524510351) (lf 8265105201110486532124) (lf 97318524510351) (lf 97318524510351)) (node (lf 15772262603) (lf 9371909871923351961676) (lf 15772262603) (lf 15772262603)) (node (lf 132507057627309) (lf 891809487940616200) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 47830836371475) (lf 954857684640227372) (lf 47830836371475) (lf 47830836371475)) (node (lf 6936804533563976614036) (lf 8855446048566051340318) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134705007206597) (lf 1130494775330652172) (lf 134705007206597) (lf 134705007206597)) (node (lf 2007157) (lf 8560081961807954444302) (lf 2007157) (lf 2007157))) (node (node (lf 846763051944411276) (lf 954875276826345539) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 2056381) (lf 8265006131814288850990) (lf 2056381) (lf 2056381)) (node (lf 6241820749) (lf 1130538756467507222) (lf 6241820749) (lf 6241820749)) (node (lf 115457101795695841518534718) (lf 8560226100085774745656) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13221798021) (lf 3375437) (lf 13221798021) (lf 13221798021)) (node (lf 127555698294948) (lf 131951596797976) (lf 127555698294948) (lf 127555698294948)) (node (lf 125908377247941) (lf 7896125303430559924288) (lf 125908377247941) (lf 125908377247941)) (node (lf 7986798663) (lf 1130537660177088582) (lf 7986798663) (lf 7986798663))) (node (node (lf 106505) (lf 954852741401444376) (lf 106505) (lf 106505)) (node (lf 35737416622125) (lf 7527055295275178770462) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912724082829) (lf 139654889193596) (lf 114912724082829) (lf 114912724082829)) (node (lf 13503521126143666995246) (lf 936857579513495560) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 118208171532435) (lf 1135002774548742190) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015777091751) (lf 8264961094718503436332) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804653068487) (lf 738675560569667598) (lf 135804653068487) (lf 135804653068487)) (node (lf 69826975260759) (lf 8707908119275567382548) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 6509813789) (lf 1080980469741125716) (lf 6509813789) (lf 6509813789)) (node (lf 4094074925) (lf 9371900848231422787630) (lf 4094074925) (lf 4094074925)) (node (lf 8523604055) (lf 1130537657895387172) (lf 8523604055) (lf 8523604055)) (node (lf 1843393) (lf 8560226107782356140102) (lf 1843393) (lf 1843393)))) (node (node (node (lf 13355901063) (lf 3195235) (lf 13355901063) (lf 13355901063)) (node (lf 59926672416805) (lf 94568469331996) (lf 59926672416805) (lf 59926672416805)) (node (lf 1035937878814244998) (lf 8855446067257749012544) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13282160193960349040712) (lf 1099008061853302892) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 12013723795) (lf 1008895937198424092) (lf 12013723795) (lf 12013723795)) (node (lf 16174686381) (lf 8264961087021922041886) (lf 16174686381) (lf 16174686381)) (node (lf 1712209) (lf 137998238859272) (lf 1712209) (lf 1712209)) (node (lf 62129856913457) (lf 6051171644292049518604) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3825410071) (lf 900827140072210486) (lf 3825410071) (lf 3825410071)) (node (lf 1405158271937331224) (lf 8265060173910305767468) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 6510256153) (lf 1130534357884059662) (lf 6510256153) (lf 6510256153)) (node (lf 9372058511608756486326) (lf 7674728330355460833316) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1351843) (lf 7084252369413516525592) (lf 1351843) (lf 1351843)) (node (lf 9298023808193998979228) (lf 8265042163909842763828) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 876645) (lf 828759098861748272) (lf 876645) (lf 876645)) (lf 3326231)))) (node (node (node (node (lf 1138821) (lf 3391797) (lf 1138821) (lf 1138821)) (node (lf 30239724199943) (lf 9297933715856727310360) (lf 30239724199943) (lf 30239724199943)) (node (lf 17114325167) (lf 105565330604086) (lf 17114325167) (lf 17114325167)) (node (lf 7852597349) (lf 1130511270958104632) (lf 7852597349) (lf 7852597349))) (node (node (lf 112711552835717) (lf 3342711) (lf 112711552835717) (lf 112711552835717)) (node (lf 1433647) (lf 109961632350236) (lf 1433647) (lf 1433647)) (node (lf 5436416009) (lf 9372081006510169096264) (lf 5436416009) (lf 5436416009)) (node (lf 9224444023324234301610) (lf 828743699054886920) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 99516339626117) (lf 1080953531370700830) (lf 99516339626117) (lf 99516339626117)) (node (lf 64325255864341) (lf 116558836432926) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309215443) (lf 138004279394312) (lf 16309215443) (lf 16309215443)) (node (lf 16175145137) (lf 8707754992490189996044) (lf 16175145137) (lf 16175145137))) (node (node (lf 12349284500) (lf 918844286085726280) (lf 12349284500) (lf 12349284500)) (node (lf 516157) (lf 7084369475098456277038) (lf 516157) (lf 516157)) (node (lf 1826971) (lf 1130493676490096662) (lf 1826971) (lf 1826971)) (node (lf 14020088513050675347548) (lf 7674737344151785357360) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 2483101701) (lf 3522881) (lf 2483101701) (lf 2483101701)) (node (lf 12416589991) (lf 7822284261949826400280) (lf 12416589991) (lf 12416589991)) (node (lf 1728707) (lf 139650191573046) (lf 1728707) (lf 1728707)) (node (lf 16443547845) (lf 1062957274601717828) (lf 16443547845) (lf 16443547845))) (node (node (lf 95668115988618) (lf 3506559) (lf 95668115988618) (lf 95668115988618)) (node (lf 131404458762415) (lf 9371954881531346681884) (lf 131404458762415) (lf 131404458762415)) (node (lf 1679437) (lf 123159530176596) (lf 1679437) (lf 1679437)) (node (lf 9298240007368016167116) (lf 1071953475719790600) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 84023517438318590189256710) (lf 1080958476085649452) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9002857885867424645268) (lf 9372026940224896368670) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098999269653364932) (lf 882790748511567884) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 13724904574675183108148) (lf 8707745986390446866446) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 8117414155484147122316) (lf 14227767363) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 2056383) (lf 109962840309806) (lf 2056383) (lf 2056383)) (node (lf 15101305045) (lf 1130504672546062372) (lf 15101305045) (lf 15101305045)) (node (lf 2089201) (lf 9076861034940148318264) (lf 2089201) (lf 2089201)))) (node (node (node (lf 1543577607) (lf 3391829) (lf 1543577607) (lf 1543577607)) (node (lf 7181033515) (lf 9371900836136794882072) (lf 7181033515) (lf 7181033515)) (node (lf 7822338331541218279556) (lf 116561118134336) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577798375) (lf 1062963871671484496) (lf 16577798375) (lf 16577798375))) (node (node (lf 663565) (lf 1080947480969371672) (lf 663565) (lf 663565)) (node (lf 62126769446959) (lf 8264925058224903012382) (lf 62126769446959) (lf 62126769446959)) (node (lf 121510062301381) (lf 9372026969911710318676) (lf 121510062301381) (lf 121510062301381)) (node (lf 140203773485231) (lf 1098987168514752520) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 6715326495144419672198) (lf 918833290969448500) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135801968320663) (lf 8265006130714777223212) (lf 135801968320663) (lf 135801968320663)) (node (lf 999917328870719638) (lf 792718756098211854) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 69826975031351) (lf 7674638250666331865110) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 794655) (lf 1080981565829988419) (lf 794655) (lf 794655)) (node (lf 8389107757) (lf 9298167915131978907694) (lf 8389107757) (lf 8389107757)) (node (lf 17114603743) (lf 1130504672680280102) (lf 17114603743) (lf 17114603743)) (node (lf 3293443) (lf 8781695123058330501190) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9597722763) (lf 3211625) (lf 9597722763) (lf 9597722763)) (node (lf 90673421184014633310388236) (lf 7084333436405832597532) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 44535120453701) (lf 9372026958916594040896) (lf 44535120453701) (lf 44535120453701)) (node (lf 1621357445551800392) (lf 1108015258960576620) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 46732801122323) (lf 1134992876326379548) (lf 46732801122323) (lf 46732801122323)) (node (lf 1466419) (lf 7527136360068471586846) (lf 1466419) (lf 1466419)) (node (lf 7583965261) (lf 137998775795720) (lf 7583965261) (lf 7583965261)) (node (lf 62129454063665) (lf 7305550241306580729868) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3825410071) (lf 1008906383028650038) (lf 3825410071) (lf 3825410071)) (node (lf 12953526455) (lf 123156845821996) (lf 12953526455) (lf 12953526455)) (node (lf 1549285556453179416) (lf 792714901499109396) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 2023657) (lf 8781587017975575740452) (lf 2023657) (lf 2023657))) (node (node (lf 1351717) (lf 9371648634557661675544) (lf 1351717) (lf 1351717)) (node (lf 4362592287) (lf 7896125296833490157620) (lf 4362592287) (lf 4362592287)) (node (lf 106994141370981130044981282) (lf 1130511270421233712) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490079)))) (node (node (node (node (lf 1138823) (lf 3424567) (lf 1138823) (lf 1138823)) (node (lf 10847144912192639614982) (lf 7379481339386699038744) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 11806208975238779568176) (lf 9371810780636921724982) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7315693637) (lf 1130531062167699512) (lf 7315693637) (lf 7315693637))) (node (node (lf 918828891447050372) (lf 3375485) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 61026184060967) (lf 116558702215196) (lf 61026184060967) (lf 61026184060967)) (node (lf 128106595147973) (lf 131955086458956) (lf 128106595147973) (lf 128106595147973)) (node (lf 68727060930605) (lf 891795194289242120) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7822122132367603810436) (lf 1144001175226966046) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 101716973740181) (lf 138549069316126) (lf 101716973740181) (lf 101716973740181)) (node (lf 7852433477) (lf 138004682096648) (lf 7852433477) (lf 7852433477)) (node (lf 7986913395) (lf 9076861010750892507148) (lf 7986913395) (lf 7986913395))) (node (node (lf 1286299) (lf 1080973869248479267) (lf 1286299) (lf 1286299)) (node (lf 516147) (lf 7896026214343152943150) (lf 516147) (lf 516147)) (node (lf 2056395) (lf 1130504671606538262) (lf 2056395) (lf 2056395)) (node (lf 114852565098911132447113276) (lf 9076734929752535203888) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 2483200005) (lf 3293509) (lf 2483200005) (lf 2483200005)) (node (lf 15637815461) (lf 109961363914776) (lf 15637815461) (lf 15637815461)) (node (lf 97926681115943860034904130) (lf 8855446061760190873654) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892455) (lf 1130538759554515012) (lf 1892455) (lf 1892455))) (node (node (lf 122893) (lf 774702703288090648) (lf 122893) (lf 122893)) (node (lf 131403384938639) (lf 7527046288075924013086) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928551661581) (lf 123159664394326) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298226494919463764140) (lf 1071957873766367240) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 118207768879251) (lf 810743601377476654) (lf 118207768879251) (lf 118207768879251)) (node (lf 65424767508519) (lf 8855220876281263800364) (lf 65424767508519) (lf 65424767508519)) (node (lf 1098999269653250196) (lf 1130531059214909452) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16980549861) (lf 9076861011850404134926) (lf 16980549861) (lf 16980549861))) (node (node (lf 105014031999119) (lf 15033172035) (lf 105014031999119) (lf 105014031999119)) (node (lf 1400987) (lf 7896125293534955274286) (lf 1400987) (lf 1400987)) (node (lf 14832804045) (lf 1130512369127571492) (lf 14832804045) (lf 14832804045)) (node (lf 17114734785) (lf 8781541999571487998020) (lf 17114734785) (lf 17114734785)))) (node (node (node (lf 4764852231) (lf 3277145) (lf 4764852231) (lf 4764852231)) (node (lf 11745452171) (lf 6346391615862070296604) (lf 11745452171) (lf 11745452171)) (node (lf 1630279) (lf 138551351017536) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 1130537660848177232) (lf 16040911047) (lf 16040911047))) (node (node (lf 5436219401) (lf 774708756574732316) (lf 5436219401) (lf 5436219401)) (node (lf 7583703085) (lf 7527082316872943042590) (lf 7583703085) (lf 7583703085)) (node (lf 130306960629957) (lf 9372081019704308629600) (lf 130306960629957) (lf 130306960629957)) (node (lf 1080995317913796782) (lf 1071971067906097160) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 7896026205551489900678) (lf 1008905283517022260) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9076626847213796245654) (lf 7527172396562072010796) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798001593970114710) (lf 882790748645785614) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880279) (lf 8707908120375079010326) (lf 16577880279) (lf 16577880279))) (node (node (lf 532509) (lf 1135030262339436640) (lf 532509) (lf 532509)) (node (lf 12953559197) (lf 8264961099116549947444) (lf 12953559197) (lf 12953559197)) (node (lf 17114587295) (lf 1130517866820010022) (lf 17114587295) (lf 17114587295)) (node (lf 3178761) (lf 8781695128555888640080) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13624270987) (lf 3309933) (lf 13624270987) (lf 13624270987)) (node (lf 130304007577765) (lf 6715425576528734748700) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436416071) (lf 123158724870216) (lf 5436416071) (lf 5436416071)) (node (lf 15638241481) (lf 1130538762775740532) (lf 15638241481) (lf 15638241481))) (node (node (lf 46732801187861) (lf 774706001822973982) (lf 46732801187861) (lf 46732801187861)) (node (lf 16308936883) (lf 8855301933377975222302) (lf 16308936883) (lf 16308936883)) (node (lf 123709085556937) (lf 137999849668616) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192107241) (lf 8781289767206029213708) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 31337759285257) (lf 900825483422752832) (lf 31337759285257) (lf 31337759285257)) (node (lf 1515703) (lf 9371900847131911159852) (lf 1515703) (lf 1515703)) (node (lf 761931) (lf 882786895388696596) (lf 761931) (lf 761931)) (node (lf 2007225) (lf 9076861023945032040484) (lf 2007225) (lf 2007225))) (node (node (lf 10773348923200854310916) (lf 7526983234382605828120) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8523341879) (lf 116560312827956) (lf 8523341879) (lf 8523341879)) (node (lf 1876131) (lf 1130517867491098672) (lf 1876131) (lf 1876131)) (lf 3309861)))) (node (node (node (node (lf 1204363) (lf 3359035) (lf 1204363) (lf 1204363)) (node (lf 12282290311) (lf 7084360455804573614104) (lf 12282290311) (lf 12282290311)) (node (lf 869299194305118384) (lf 8265060179407863906358) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6778560549) (lf 1130537659237564472) (lf 6778560549) (lf 6778560549))) (node (node (lf 1171471) (lf 3473789) (lf 1171471) (lf 1171471)) (node (lf 91276186993368266130636814) (lf 138548935098396) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 127556839325892) (lf 8855392030659290234956) (lf 127556839325892) (lf 127556839325892)) (node (lf 132507057873069) (lf 1062939679260966920) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7822230220957885309060) (lf 864785697394393132) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 101716973625493) (lf 9371900839435329765406) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762974726246480931749908) (lf 138005219033096) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577880275) (lf 6494001589552452780046) (lf 16577880275) (lf 16577880275))) (node (node (lf 1946329101) (lf 1135017068199903304) (lf 1946329101) (lf 1946329101)) (node (lf 1564861) (lf 7379562416274619760686) (lf 1564861) (lf 1564861)) (node (lf 6510321749) (lf 1062934734277804054) (lf 6510321749) (lf 6510321749)) (node (lf 69826975227967) (lf 9076870037741356564528) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 11074117765) (lf 3260743) (lf 11074117765) (lf 11074117765)) (node (lf 1044936280432230564) (lf 7822338305145354944536) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 97926681115943859833552900) (lf 9298059838636526469184) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274535) (lf 1130531063107223622) (lf 7047274535) (lf 7047274535))) (node (node (lf 5435940873) (lf 864774695835664408) (lf 5435940873) (lf 5435940873)) (node (lf 8781505959783715651726) (lf 8855211861385427648542) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344827939109294114947084) (lf 131956428636256) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129856929839) (lf 1062957271447273480) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 100615582834823) (lf 13087653934) (lf 100615582834823) (lf 100615582834823)) (node (lf 65424633159703) (lf 98967589650476) (lf 65424633159703) (lf 65424633159703)) (node (lf 7986667543) (lf 1130537656284774412) (lf 7986667543) (lf 7986667543)) (node (lf 16443547829) (lf 8560081965106489327636) (lf 16443547829) (lf 16443547829))) (node (node (lf 999903581552459926) (lf 16912449603) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1548349) (lf 123156980039726) (lf 1548349) (lf 1548349)) (node (lf 16980353181) (lf 1062939682415673380) (lf 16980353181) (lf 16980353181)) (node (lf 2072769) (lf 8781587035567761784900) (lf 2072769) (lf 2072769)))) (node (node (node (lf 10134610055) (lf 3490139) (lf 10134610055) (lf 10134610055)) (node (lf 1417261) (lf 8264852999531353325596) (lf 1417261) (lf 1417261)) (node (lf 118210990497927) (lf 9298113881832055013440) (lf 118210990497927) (lf 118210990497927)) (node (lf 15503777959) (lf 1130534363923857512) (lf 15503777959) (lf 15503777959))) (node (node (lf 82814444134824463330082835) (lf 10940022812) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 132503030849709) (lf 7379517371482252951582) (lf 132503030849709) (lf 132503030849709)) (node (lf 8707800064226900869260) (lf 138005219033115) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1974385) (lf 1071984262045827080) (lf 1974385) (lf 1974385))) (node (node (lf 13745439023113) (lf 1144013272338382900) (lf 13745439023113) (lf 13745439023113)) (node (lf 31339772813337) (lf 9371846803936382615596) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510272585) (lf 936833944174329870) (lf 6510272585) (lf 6510272585)) (node (lf 16577781975) (lf 6789194542823244169252) (lf 16577781975) (lf 16577781975))) (node (node (lf 6510092313) (lf 1144052854756982908) (lf 6510092313) (lf 6510092313)) (node (lf 16980091061) (lf 7822284277342989189172) (lf 16980091061) (lf 16980091061)) (node (lf 15101321425) (lf 1130534359494672422) (lf 15101321425) (lf 15101321425)) (node (lf 3326217) (lf 9076861061328427384936) (lf 3326217) (lf 3326217)))) (node (node (node (lf 3020136461) (lf 3408241) (lf 3020136461) (lf 3020136461)) (node (lf 103915460010125) (lf 7822239228152575868956) (lf 103915460010125) (lf 103915460010125)) (node (lf 4899528713) (lf 8855392028460266979400) (lf 4899528713) (lf 4899528713)) (node (lf 1908937) (lf 1062926485121237000) (lf 1908937) (lf 1908937))) (node (node (lf 99516339626131) (lf 864777994370547742) (lf 99516339626131) (lf 99516339626131)) (node (lf 8929043885775664726162) (lf 8265042151815214858270) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 131955422757064) (lf 138001057775624) (lf 131955422757064) (lf 131955422757064)) (node (lf 16175194289) (lf 7674593209172499939340) (lf 16175194289) (lf 16175194289))) (node (node (lf 204809) (lf 12886237248) (lf 204809) (lf 204809)) (node (lf 12953526453) (lf 8855446056262632734764) (lf 12953526453) (lf 12953526453)) (node (lf 1827037) (lf 936833944576983060) (lf 1827037) (lf 1827037)) (node (lf 2056315) (lf 8707908129171172032550) (lf 2056315) (lf 2056315))) (node (node (lf 15369347237) (lf 8855148807692109463576) (lf 15369347237) (lf 15369347237)) (node (lf 12953575607) (lf 138550545711156) (lf 12953575607) (lf 12953575607)) (node (lf 1892515) (lf 1062946279485440048) (lf 1892515) (lf 1892515)) (lf 3260711))))))
set_option maxRecDepth 524288 in
private def p27151 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7c043900c8d6b1ae42f986b4a29b1e042d5808309821a6c138914b913e20264418808a29306a4070900ca28f291c2778a3ca28b18f433651438ed23dc28a0c2490545444e0ee9112a27f18cc105513d8a46166a89dc06f012544e6204840d044d44de2148633041603fc0898027010e115289ad12f22670724898c1db15e144be51681cd13f144b62038350a25718ac26c86b888b7108c22d5129839e27ca893c1dd039e27e2892c4f509de3252800c2a30f064002887c82710e9201e887880688b7116c33851238c7e0174890c66d1efb21b4449883b21dd3c9631e863f1ef907de0f1803304d607da782c0e102353bc63e28a509dd73bac7828ef1019a3c9288fc06f0159447603780a8a23701bc04b5119a22e444c522511783c244560ee8a2ca227076c62951118b1a0ef2887c89b115127b60ec89eca04b0664812859aa20f04048834a51a21e29440e789fea21f07240ee8b26a21b1974113510b83ae27a2884c0ad04a601bc14548bda21207840ee88bca21326240ed88cc93d742ec4f54831916220961ce8831104927f61a188ab102f224440b49eba21227ac0e289fca21307240e98a5ea20f16e47f24a31885218cc84d810108a927d68838a3103c2073c4fa4a31a20e27f40e68a30a20f07240ee81db15e9116e43690c908b506b60cb81aca20b0e2420f411f823e440e0f081dd03b2279a880c5d10bc5278688081db039a075c4f05101a202279c0e289f4a20307240e98a589e0b030405b8f04a1ff01bc04a50fd833a065c04a50fb80de02aa775c0c3019e036477550f98f521b4a87bc1eb04a6009a87ac337042d43ce00d8608a1e3192c877c42308b52216211805d08b91fd63fa887b110943b617983bca1d707a432c8608a1d31b643eb47f38fe6439e44a87d8a1cb19ac10a90e38db221b2870c83b11261f5a86fc019003e02aa86ec49108f2341a86dc2510571362e70f830b1b15214644e889110a13fde3c08ff6a1b31c8c1de50d78c121e2438f859aa1ab011422950d39556071459350d1873a20a4453881ea19f0fb420b50cd878a1e4221dc4210875432e21184588fe31fc4864c8931075067e0cf89e8a18f078c0fb47918f021e42862c0c701aa034c78250c382e205940be8f388f1f1e043c750bf8f1242fa860c4210c22121421d50bf8e36166a803c611090e19b240cc3650ff6224c40c409d837e104420680b081330264007809c8aef102480344c1879e1a6c3ca41bf833206fa25ec4bd0aee130285ec5ab0d2a3fda85dc1dd03b2073c4f0411f823e27ac0eb8a30823f074c0ed8a8882330464008811e8f9b011422740258a22009400c85510a9e196c23347cb80161f343e550b98d1612b285bc073098e025a85ac067216940f616e903ca16b10ac2a5865b08d542ce20787aaa163189422650af8dce18e433750ad8c2607da293c7010161148629085270b3542ae3a985e90cd9421e0048001210d42a617d83bca14f10ac24c865108d14296022811aa1470114296811aa143224c436509f84be0bb284ec0e102a91eae3c387aa903721ec40d509b8852079c0238026a13314242cd509781d2055284ac4972111135e31584d708a921e64498878a127359c6b2859aa12318cc0238450906f218441b508f912a1fca846c5390add422e24c90898ca242023fcc0e307791f463e887f880f3067403c50878c2219b4827843c90af21ec42b508580ee02aa841c42b08c942062158466a0ff195c32f82baa0ef10ac83b507d83fa009a83dc5ad0b4a2e0283cc787044e196432e87aaa0ef197c233507583d2089a839c0e1029d41c627b85e29fcf16d47f3506f87c206aa836c1110202009a835c0fd0216009a0d5c5b9035541a62db8530a0cf10ac2355065870e0f54172841ea0c710ac32f846aa0b3065c82c506183d2197c113505f8b72041c29b5057832e415a82ec8951069416e44d8806a097065c82550598b7a415e1eb81aca0ab20dc43087f6a0a719fc2514855906a225442a4fe98b7a3fa2828c13d0319412e2df904aa09f20d444a886ea09b06640ce80aaa0970f940d650498d0a1ac2823c2e12075411644086f0a0872044448889ca083094415d501b8bf6180436948a58be217cc3694881914a229c43e47d38fa622021e6c3cd203540fe7f98896a07b0f5420f503b870e107a81cc37d1fd940de1d882c2a06b02340d6503383d607b41de503184a20a22817c7fb112620ca816c4a90b3540ae3c283e30d5a1e6a805c3eb20151fae44d87eaa053405420b502783f60f6c14141c1814e0702812c0e9037d203e44d880ea04710b4217859aa0433fd437a501f80ce119a80ec69704e1406e2d686970f294066179901784a20f6c1de5015913220aa809c1db146d40461ee900f820a3f92806c1ad03520f7408d500b85e20d0a804c10d031d401e0cc813b037d1b6e31784528db3224c3fd40b18db217e436d40af815e005c058482f9162105c3eac7d5105d400680087a4a00b0dd4801c13f03194006456880d910620327ffc2a310fa202e453880a9ffb03840134ffb833207027fcc5090a653fde37887951feb21fc44cc89b11311fb645387ec8fdf22bc43187ee9fe7229c4524ff1883e0e841a94fef86f63fb61e9841e9fd70f6c14248658bde21b444988649fd3065c0488fe787c206b20d5c197020e06aa7f2c1970355) (q (ReplayFast.packedGroup 6 0x19b43079142a3cf3a747b281831ed2014c63a8f4b23ce09e6036827923e302ec02f8f1c98eb3da40b18663094214f463a47e7867205ac85588270fcd42ae31d90aa887b108421e51efa3be08bc7b051ed83ca085a429c1e50c7e214a2f6cf250362028c2f651eb8c7a43ba8c8c1e5236e0a748c851e9851e447a8f3c1630c7a46128f2c6552351462e03281e9069e4432792d1df1ec2058c8c58f24a3c718fc0f282171006209c855c875111e42aa3f3c7df0fce45d23f2c04f23c21f9409850a3a00e19b47b3860f1ee20c8c85151e1805a20628efc0d31d39477629e845ca2ff07948bf51db8c7e465a8ecc0730b35475e0319066a21f184431c86e70cd543e63079144a03f1a1487c4f6b8d0e166a40cc17100d9155688787de88cf1bac3354463a1ce01b20b1c8190aaa11b47b586510856407c2318f6b0ef23dc43b98f730e2e119c32481e500b214fc19f8753111621ec3ff8216826303740b18130a373151c8dc51d58ca2474e2369080a03f407c7a551cd8856019c2a5846888cf3dac40c86510856155423684671eb9058602c81608a8716dc2994463a39a3d747b28819085615542368f6b1d3a01448e9800d00ce3d2c19a84631ee6192429f8489234a05847b38f711e761894229c52d08a5118e8e9801b001a3a747b588190ca210ac2aa846d1b7636e42448f670c4a114c22885b708c6150c2a387570b36129c3044463903210ac7b5855508da118a8d2c0510c9246928e9c8190aaa11b48448f6aa39b3dac40c865108561554236846780d2119a8c3c177061e1a7240ccf690aaa11fc74e469d866e206441a426984d2185c25b869c903f229c40f839c8fcb1f9443d87da8aab15548e68e9d00c6461a231c65108c5474633c8608a39b3dac2aa877b2399473e0bc851b0add465e0f29196a39b3d947b4804b239a3d7444a8f4b00be461c74e48958a7a22528e6ce9d00c2461a8e3c6210d0a1bdc35951c58c021b5a44ac4230c9622548e1c335233115562aa8e9ca34b20d438b908d8ea6423440145378ec60d5a29ac5350b0214da8d0c05d238546363b18552a1eb10a42294895a31a1172446c5b9035117b688e8f1c8bd7224c3f145559ed615542f5842b0ca217b40c18f650ef23dc430d91a08bdb17ac2aa85ed0ef23dc430a861b1eda3d9c8de8efb019208ec7b045ed9eca17ac8e28651085615542f685e501a63d8487a82311eba01b43ee8861100220d410b8f73234a1dac2348f71092e186c7b34853866a085a2f5c17f0ef63da42f58efb22de471a2f5cf651ed2014c2aa85eb1e96034c13c88948bd7182c2f585e50a7a223422e8f7310761dac4498f7110a6185430d856f1eda3d9c28a84290082136422a51c78192225644a8f60a37710a402091ba911b17ac2f485e50a8245b419c8841111a1d4a18ec2a707790c5e18e8317077922568da8894a387191c8c68834a36b014c8d5d1ab00d915562aa877b1ec943d6028889584623d7241ac1e521e915568da86790cfe19d41188f5d03ca01448e18f690856060c23491a5238a01b43ec87df0fba22544138861106a216440082170c923dcc3b585551ee1469619b8335234a3dca8e1d1b5230e471c1188f5d0c96014403791c30ede3dcc8df8f4b04f2472e0be806c8d3b1a0434e51c981ba04c28e3c0c71df54716328842b006246828e1c1e50fba2184400821523830a3c05651bf88460cfc8b69199231b463442051bd8856188402084972377136422851b98a86166a8dbc64321dd46d60698f60a367225441a917c899313242cd51b180a6191a86ac6f723514236413888e90cf225443385ee911b218444648879126221a2aac651211a125c7b3842100621552846c42b08d2423428a90d4a35f079402890f58c9243d28d6c421006210f28d5c7df104e210c87851a98d0a1b5a84ec1852139469e37b864d0dad46962a58f4aa1ab145c28d8f6721aa3cea8d1c259077946867b3849708cd439e8738834a33f00c48be519d83ca192419f8216a33706cc78e519983ca192c10b5197852a08528cac28f01654646420918d0429191e21186470a761172792cf251d3a02ec2408f1d00c63da2792ce9d009602ec78e806100c6017c7928f6923223d2a8c9c4110bae06fa8c8c4230a7a460422e518f90e619b28b8d171100520f682e883ca31b2184400518b801a005c3068f6d0c2209f47b384d9012d4626306866ca30f02ec78e51858fbe209c42190eea30719543b386010db9460633682ada19221b213cc02d1e7603840188f67085245bc0148dbb1b72034c05d8f611e3a01bc01381ed03d6068c1de81b7055a44720d1c279034644ea8bfc297042945f6210861b0aab145c21e45538aa616242aa517b80d241da8bcc5090aa145de28c843c8db710a436d5175809e04c4001806ca2e705940365165867e45928b8c82710ea19a28b7c02f00563bea8b6c6470a8211728b5d14500a645a6439916780da0d6643087dc86af0d5c1d48358a2cb07948af516383ca0cdc10b90e30cdd4586008800d029d43a60f2821521d201b28afc63f00b2085a8aec42b08c505860f280dd02c20cd410b813122b71ffc8acc87b0fc90cbe0318466865b0cbc1d0832ca2af16bc8aac5cd0bc5454e09e85d50aa1454608385b90a65055e1e283c107862d120a9c1570032054a8a7c0e1022940362d785e28d73) (ReplayFast.packedGroup 6 0x18fc2a444678c1a119a1a5c63f0695190e32191909463014434e489580ba2252453c3cf2299226e0238a30912307a483c488b879e407242cc42910b1220e23e90f890f70cdc8d2486b80a2461a134c6e304d121a6028919690c701748df4861884645b242fc05d238521760f190ac89831e04260485b8b7a40d23cbc7810f2d07d60f181f483f3078c0fc41a18322068221bc421086d10e62108438887f108421f484d86ba402a0dac193036908460f2821088bb108c22e421583ca0852109c1e50425070620681c08f431e0c3d047a78f061e9a3d1c7830f450f363c083cc8f271e043c947958f021e523d2c7830f491f8643187e0904f218c42647df904e1f7a252c8610949002e430800a90832184420484b9106212a408c89110211f3e44d87ce9093226c4244821914e208206fc8a701bd204e4538812908b21ec44545ef90d617ba411c8690bdd15f642e857c9043216c2be47e190be15f2252c84509490e76411839c8f9f20841ce40df8fc2037a005c7cf001522360cb888c9ebb015c8db4f4b8b6a440279dc05d23313c9623f91b0865f10ac1974f1d83d244e230cc1e7227d07de30c81f69df701748784e9d885a42e23e6c4290f9936ee200903c9b7310a48584c75832e3f9a075c19b01d51c963c4872484bb07ac12e44ad885a12b20d3c197034d06a60cb81a8835f065c0d7420b83ce082a227c429089d115621484548d1f1e2c3474469885611a217fc1ed05fd144e2178512837b06640de41c38332070a0ddc19903751e6e3c2879a88a310a4228444d88521132449c65b2399223e034906090eb10a484845bb8b7640aa42cc4d308a1213e1d883ab06a520f60a68219015d116631e84232302116241dc5090a99200e099802688d70c048a7428d890e11aa13ec611042f18fc0f2827d042d0a1e14383a305191fee8be88550ae51f9e3708666826301640f2813122b6457a229c48708a51196215853908c91f9632b90808fc71a1435747dd907a43ba2aac63d0aaa42848a247658c5646ea3a8c40720311ae6180811a8bdb209c401455583ca108c3fd883b042e1174198853902a915260f282970dce439226bd0e30cd513262e990b286d3104c1b4446b8072401c8278452869720d413ed0e30cd909e6308863d2241089e2de86b882c73a740b184930005037644d884e80073a742358f5d00a2058c2358f5d0c7e089c215834b1d3a155479d80031e9615142a480dd1ece132443988610fba05fc13c40dd82c605fc89540039d3a03742358f5d02c618fc8ef8f6102da44ac7b380030cda19bc8c4860f0dbe3db47b8827d22de135c036400382c63a741a5846b1eba18fc0b681e50a7221b4439889310c21f8c3fd87dd042a01b4147800322de17b409745559d3a0d2c06e853923c21f7c4138859239e155226bc7dd10c220048b2876d1ee511ae8f780dc88a710843089176844f0d2c29c8e9d02c6198c7b484a1084618f4029845d108220ec430889310e61f5c87c91e11ee23cec8a290070c163d9c214804508a503761a591df1ec23a747b2846b01ba012c028804f009a3d747a58f1d03d2197c1548227029a031c88e8efa81bb3d94235842b1d3a060c0b1834b01ba1d442a2854b0a923dcc31d912b1ece132443988610fba09e2264c04502c636ec6dc866d2312182c3078f6d1ee214b422a84d709911d467b2846b02c6198c3a8806904851d461a581631eca11ac74e8f4b0fce3dcc3a8865b23be3d843f291430bca18e431f86711ede3d7436f82ab044e1d9405847e582c63a747a5818310da21cc44988610ff61f74429806d23ee3d723a8c1630cc607a412140dd9eca11ac74e818302c60d2c29c91df1ec23cec8f087df0fba209c430885910ea223c40091cf0ae23dc42ec80dd0a9615240338f730c7620d4855866d231219bc7ae83310bd23db436f81e90cbe089c3a882e121661e643e440dd869614e474e8f650306058c79d91e10fae224c3f187dd10c2200423591df1ec23d2c3f388530fca03747b98f5d066204bc0f48069221a0aa48cd446b9d3a060c0b1834b0a72198c7b484a1084618f4029845d2256210441d8f6710c2224c43987d70cda4624036860b1eda46ec8b7434ba3be3d8474e816323ce11ac1a58f730c7631d40c280e11e4a019c117909d1eba0cc40f28051042e200c413887521453c9663a816306963dcc31d846b23ce3a743318f690942014c323853b10822654430837710e64274803866d21f200347b3860b08a63dc263ad1e723be3d8474e822f1eba014474e834b1ee63cec0b1863b23ce47843ef882710ea19b430785558eee3dc213ec79904f90d2e23591e71d3a0d2c2aa8f3b23e242722aad1e723be3d8474e81630eda08bc7b88f5d0c1e18fc028866d0aaa4782235ce9d02c63d2c02791dd1eba11ac7b9853f067e478a235cf4b1d3a05b48f3804f23ba3d748fc806d22de3c940b18f4b18ea196c8ee8f5d0c7e3a74027816d22563d9c214846aa3f3058c31f87df0fba209c4308875100219b48b2860f1ee61db47b851dda3de479a8b4c42323b944ae0189169200d1d460f482ab0d0a089c36a83310f3a1d42074d0bf0b3603a4289427d84fa44aa8f3c1630cc6479c12147e78a7e1f9a8fbd16f23be3d8474e80bb1e3a47d6154911ea3cf479c8f9c06920c544f6072859a8a5314a489e514382c6))) (q (q (ReplayFast.packedGroup 6 0x195c03190670bce3c5c03791bf048e09048d882b724a60d1c05985d5037d493e79b806f00c6036c32b90671dc6493c7ad925100a23e04929d1b1056e05340595251a42a3b8a927cee3009e45ca926c63f00a240f48f682f107e60e76151880d0739470679b806301b63b8c06580d723823c5a925c0630fc9439e018818308c7118c8be4453805a47848738452a493057c18e806ca1cb1474872524780623da277dcefb0fad49164209168a48718fc3365241851e149a91fc63f200d48f629c915ca477207c4028270a38b17ec8e251e3805a12248f15239891644e222dc63308b51ae630f86b8a46f17547fd471d8e3a0bfa918c03d085214b40138455010e0472915c81b06c94816020844ea39b473437784951fb547e6319804708a93a760398e9c9e6f48e479b51f5806201b28c7c6df0bc9418e07285129fc3036c77190670dae02c429c86010be6060c2b785150f5a1d0a3e5c4812289036e06d86c79e2e179e0638ee288b7011c87a431d8fae04be86491688247108c0f1804f005621bc4368873211e43241ac885d08ba01b4091807d0f95036e8fc8fdf1dc6124c771812f00a23e0406d822f2449036e8fc80db048e3b8c097804d1e6e01447c0804b23e904be09791f91fbe036c7bb861324563f8431c8ee300da0d648c7412f82fe3b8a06dd22b1dc648c47a480db1e6e0134097806d02ee02f47d782351f3904be06d8f371fc247e47ef86390fae0d6491b887910e63e74373866b0bce1b1a06dd2311e9200fc0f3922b08b63f4c21591f91fbe3b8c0378063004e036c87d81b1240a418c03687d70db217ac18e8539028e04bc7ad50639dc6013c0288f5b1f02051c831523188b63f4c0d1d23903463cda18ec063015a419c147865f2461068e01f842b03ce018c037802701c63b8c7388e6d21f602b420680d31f3a068c18e523981763b8a91bcee3009a47e47ef8fe10fae1b641148f8124670a7481e522b88b63f4c771802f00623ddc7e28633245e48ac7ed4f659eca024a917c49510b1116e77180531fc247e47ef8639245e00a4020803f007a3f147bb8f490c2248cc22d523582be01b2919cee300a648cc1ac8818a46747e47ef8fe10dce3e7436f861110021fdc8fd885d1f5e097c20e82ed045e0a3c918d03d1f0148be7f08ee300a647e47ef863921de48ac7ed8ee300a6210c42087df10e648548fc8fdf1dc600bc018802d1eee3f147a4863309a61154916c52d11063f8a915c0d51dc548a611a920b1f5d489e31c86e508b547e677191f9244b034c7ce52238c3e478a910c6250936216236dc0450db521660208858a2ff19148bf521f9dc600bc11c8f76a42f0c3490b521d80ce422290dc47f1dc547e677191f9018e3c5a90cc61f0875481e3289206a42f18740fc521582fe01b2909c4a70d1d48461798354a41f3b8c02882311f01483628c91daa3f308ec7d7920b1fc208c47c086451dc6014411b8f7704763ebc907821523f20a3c14e8f5b241a3cda907cee3005e20041ac806d08da477c9078fd2a3bf3b8c8ef847500823f12907cee30ca20cbc05d8f36a41b017c88f520b82fa3b8a7f3c28f1fcd482630e87791fc5481e24c832ea40b05e477152039dc608cc0c18faea3bf3b8c236847b08ea477a900c1651dc547fe37784790cd547f68c3843aa3f700e418581f8a3f3016419a91eca243017431f861108e64482504c03b08e628240fc51f78afe15428f8c5f1210147be09b80ea8ccf423c3334a09a11e21bc8a244df8b12178a25ac4e71f8a07bc7ce8f17050e137c13284b51411479e01d861f23c60c2c41c87d103f1478e28c843ca39b1b9c8e651df9fb63f143128858a3bb14f423b845c86cf10541b351db8c3e431c82a843ca39f0f5420f83ab051147363f28fe084fb0cd413e51c3820a0f742de8fe4a3833e748dfc2b1223d1ae601d843d03f2145435c43078fb21f5c84786d903f2431c10a91ed078e0c1c12483f30f9e20541a144e580a2478226fc4df0b0613928ddc64b00ba0a5c7f34439807210e28dbc64b00ba1b648e08214a3630adc32c9074a123009c0a280a8a0574244815436782de0d9a8d2c63d1ef945ae8b590caa2d3016c8b4519b86e2107a8ccc2f3064d096612c8608a32f14fc3a9466790de199a363c2990d8d464629684548d1b1a34038825ca30f413c33351818c9a46a28bbc5bd217145be25990c08873146421c516d88160ef28b5c857107d42b6323853b2159458e80d8766868b0d140aa485380b2214a8afc3230a5d456e32b9066a29345242f2514d9df620ca8a4c86d1df7432477d5143882244fe2eb8ffaa273184433651378c1a1ba4335512b8662085a886d05d10de401a878c60f0cd940ae01a902aa1d31bbc2f250e58c3610f285ec62508a142e61eb8fe4a163100c0dd50ad907e42ae42b8570a0f3146483c467185f203aa337c5bd0351179633885e50cdd428e2e881bc8db714b436d41c38bae070a850c4a900f136d66da8db70b3542468279034899701cc2658e9ca0f340d4308803910de417421e506180aa476a81ec63f042940d6308866aa05712d48604fe79fce3bea7bac6ef0dda3dd280ec40706a540662e88ffaa01716d40d44fe790863dce2f682149ee3194423440e9a04603a27b7c63f22c53db602890e89ed312048b54f67832e45227b2c1e7226d3d863c090bc8a93) (ReplayFast.packedGroup 6 0x9a929c5090a6149461929202a49f10242ea814d037d4926251849d0ca2419a922c409027606ea916c5d5027a06f2914c5d5027a06fa139c5910b161542137c273072209ba52cc1d9039e296210fc21f06ad2196432866aa3bf16fc8ef52258cc61df290fc6290d6218043a152038c62082a160c5bf24050af616083ab0579474e083888ca37f0f748df4afda3a62bf461e521b84320d5a907c1070a612bf60e68afca41705040c652098b6a4042901c10523bf0f947f248a784920b2445351d395fa1f1c8e950478802411a8e9c1cf18ed1e9e2e583fd0e9e1e9a8e6c6c123830ff42e587a4a37f04140d3519b8d2a461627588a0a2e716ac3ca5163849248ea870c0e5208b1c7c28947ef859639aa3d3c12b0f4e1fbc0da4805903e2014136504381da069a7fec249059609c27f6c69b0b561e5a260c5ab09813f8e1f281aa9fc31dc42a94fdb8e5a3cda7e9c22322591a7e352869f0c113f161ff919a8af70f2c3968792897f2284378857b097e21fa7d7c6c11ec13e7636087a49f0340a43c94a39871a28e27bbc417202a1e527adc49709713d3608685329e9316d463a8fe5007a021407c80269e6f0f2c35c87928b9f173c2f14f178a1a03aa771c38703193a86810878e9d2f06348c582449d2704141954e7183f60ca2737c5090a9d39ae36088a0873b17d41ce4ab189de3d82450d0450f4912fe42484be907f19548b1482787fe0dcc20f48198ba215da363c65b22b91ae682183148bcf0ec4142411382263f92265c69b156112d63a787a2892f209c450439d8c021aba1b5c3ff06d63fb21a3c21905710cce2da81ac860f019c841423b84760c1c02e805b1d250c1e11d8ea100b23a5a11dc04f00a2014c7a641b980a211fc325806d21c211720d2c03b242e41548be40e98b02149407441a3807a04740cb81a50b35036e06d8f37034612d49258fd3060e192c7c0823104663e740dc823a860f3ddc7f080db1e6e12d49258fd3068e3b8c1838f5b230a45ca11dcf371dc61b1c7ad823b1f3a032478b806f03de036c11e80610bcd08ee06d8f37096a492c7e981a3046208ec24b8f811f5e1f5c36c885e860f3f8c3638fe101b63cdc25a924b1fa60d1c0d1809f0d7639ac737805f10321f643eb908f0db2431c0fc81b9078e3e74118823b237e3e047d78f171e760854181826106660e720dcc0db1e6e12d49258fd310321f5c36c883f0fb2423c82e83071e92038402f8f770d8e07bc0d18ee31ce239b416280c91e2e01bc01e80b30372132c7e286b9030a04ec8d8823c899700f431284cb1fb53f8e1838f490d8e12d430f861d1f8a1b6c7f14819892e20647ce44979eee3f840d1823b092e3eba40cc0d31dc50c1e3638fe101b63cdc25a924b1fa60d1c0d18ee31cd639bc7bb8ffd1f5e08cc7c0864b238247341838818a39b3ff47d786c72412068a8e0c0db1e6e12d49258fd303463ff47d782331f02192c7bb8fe1068e49247714ffd9eee1b1c7f0834703463b8c0bb806d0fb2423c90b87751fc53dde06d8f37096a492c90d8fd28d8f036c79b84b524963f4c771847f03463ddc06d8f37096a492c7e9822d1f023f841a38efb0d8d3f8606d8f37096a492c7e981a31dc600a40178031005a00ac90f8f771f8a3d2478b8faf03ce08b4214806f23be3e0444a8f5b1fbf017c7fe4fdb8a5243d241fc3471e6e036c14782b71f0220763258214896b19fc0d14497868e3b8c905806c868f036c0d1864d1e6e3b8c025804f00a2014c9078f5b1f023f4c90182b7045a223c9258499092e3ddc83392531fb6050c03784b483473cdc06d8ee30346012c027805100a63d6c7c08fd30cb20adc447883d20cd068e1a38f77107e3f4c7ef80db0cae3cdc03191d31dc6068c7a4802d103a0d6443985e51fc23e748e684531f893f861a38f77107e3f4c7ef80db0cae3cdc03191d31dc6068c7a4802d103a0d6443987db10ae419c29c924b046a08a47d78f81241618fc33686111f8a12542b885dd1fb520767f08ee2834720fc7e980db0cae3cdc03191d3068e3ddc77181a31e2e00ac40e83591fc3489403692291f3920767ef91c11f8a1844771883f1fa6068c78b802b01b6195c79b806323a60d1c7bb8873103a179433686df0c7e3e0415b82290456223c7ce8faf0662489490583650fb60c0442b8fe10ef9470641f8fd301b63cdc925849523823f6a0d1c34703463dda912cee3249e032478b520181c60bfa41fc3471eee3f7c7718457240200a4018802d00563f147a48f170c6620fc91690f523f2134c250483f9fbe18f47718481240200ac78b883f051e3cdc0378873015a017c9228f5a907f3cdc771920100563c5c03780311f8a10a40168f4900523f7c240863d068e3ddc0f380db244a117441f884322b217b43ef903d1f02018411591b1004e3ebc19880e11eb605ac8ba52259e6e3b8c900802b1e2e01bc1a38f7700623f14214802d1e9200a40f39251004e038491252519e6e017c912c53d1eb546c603091b0a4033f7c31e8ee309020d1c7bb91850d8f3b8c036922924490d1e7ef8f37013e036c35d8ee31cd639bc0f7802f068e3f4c02984810d8e01847c08241058a4944900806ca4a3184c01787d90fae423c36c885d03f240f41e382492499480679b805f24023d6a363c6c703de3cdc06d806f237e09042f3c2b701590d1e0f78f3701b6)) (q (ReplayFast.packedGroup 6 0x902733c869024538be82680bd1a9638bc690c0510a91114e3f887d10856338403492a7007a399c05e84531a41399e034904d0176353a229c45300d202f471786390dce41e2229c42b254e00fc01e80690166350c2298e5b9bea351e05e8d5e88a7048c0cb84d50132097c6a3804d08a5351e9068d469a8735c405e8d429c5f16642c785870b2a413484947f18fe2338402084e70332128c57e47f19cb633847338123032e067406b80930fe241547174e678fa210ac9538ce10246065c0ce809b0502090272dcce10246035c3ee4d799b6235e4316828104160c7c12247d199c2034c3e88df09c5f12bc26a84d91bea43046f647f18246097c140885d1b551f760cb819d1c5d1f460298123032e06747178123032e06743ee809510d2024c25784d91bea097c1408ded218236ac41c87d110b91f7631e8197007e36ac3f880411bda49fc31e84af0fba10ea3f8c09904be21743f890ee9c9f097c04d4e4189aa13647134e2f805200c40178ded1b56136470cc281013537fe1d985950f321c926edc61108751ea634287a90df21b526e1cd471eba370a6dfc49524f5367e322917f042a0a746a74d85892a34426b1c6850cae1bec36b4d39891238aa688c4d110e9239e6b885191bd921a626a90fc9067065c0cc846b91ce071448641239a2220cc7208053024638bc2358dbf0076453423688691b3e05b4036914d1066048c24f8e411c5e11b43ec87d720ba43248cf8f25255121a605d8d6300be4132419c1231c5e11ac6df803b229a11b4419921510d236142358dbf1fce393c8a684991cb6048c717861f007611b40cb87d906b241748478873233e10f40fc927d1cce14541808e6d023242d43b6818c90d33f9c727914d0932396c0918e2f08da114c419c04b009a49b2235c46b1a2200fc8ca446b824638bc8a6846d1fce393c2358e5b09323444720803100a608e470c8237045a060c0368dff1bb61f5c95986d910d111ae68881231c5e18440f3914d08da066c0cb819d006211ac720842b004e012c03384531b3e36140b6806d0fb2417421e919f0a2a4a24733446b8c7a048c7178611018e014c0918e2f006245342368197033a066469c846b1ac6025482684af00c210ec0578ddb10660a3c95a446b9a72065c0ce80bd2559048e7f38e4f02464abc69c41239fce393c8a68d1108d636140bc81231b7e06740cd909b0056125472080530936396c31e846d033201b43eb86d921924a2c8b485391b3e017c0328d631bb6418479d8dff066208d40c7815288d7048c6df80471fce393c8a68d110056125472080530936396c236819b032e11ac036835910e6220c733852d251111ae0238d110336065c0ad8183022a0c7c70c41239a2200ac9588d85008a3f9c727914d1a2200ac9588d850936396c30984951c8218f42368197256e399c441886f02463da48478d9f02b611ac0fc52b7a56236147f38e4f229a344424d8e5b0c261254720819b032e14b408b815b1ed14ac67f38e4f229a344424d8e5b0c26125472081791ed145368a6926f2562358c03192b6a5634ac47178fe71c9e4abc05b8d38a56f390423f8d10a56b1b6410a52b3a4e2367c02f80bd1ac54ac60cc8afd091234428a6d14d1a72413405b8d62a29b453472d8fe71c9e06649578e2f1a22122c57e52af8082134c87e514d9fce393c1db83a5032e422c7208d11255e08c411b8ddb1b7e453469c828b08fe2a3c03f8b58a29b00bc7f38e4f0e22488427f8e2f095e11d48a69218a55f3f9c7278d11211639040cc80b9244238bc23a8afca553399c3b58e6ca54f066c0ce81e900d2009a7f3d2a9254e41340308fe71bb54aae15880ae9fcf3904325805d1a2211ec0cc8fe7015d4a9e9538d3909ce4aac6ff92af033a066403182db01514abe2cc81970b0e067404c80930082136a956cdff04ea024a955c0d71a214aa66b180bf1a214a9e0658d10a057121481552a58c1a19aa951c5ad07a21e52950c80910594a7e43a84d1051149c60b6853d0371338693880d3019a338294ec197033227828d3c685234d34be1db83ad1a5d4a6e82682b8a5331dec11e52978912123c713526982ee0c2c5104d2f857649a25c5c02b006234ba28ec51d061e2e2a928c04324a14a5624f8afca5271bec8d45291891211fc711528f88da1f942498d0508e63402946d28d09161244713528d9a1212146805077a0ee09028c7c873231d453e022914ea517014c22e5289864a0472943c68521d54a160f381e9047d4a0e214842b093d457e0cd81970b0e165408b915f02294a066f68df524f718ac93d527f8c22184c6f680471b5549f631d866ca4f71344228527980a6472a93bc5f90d6d49d60fe8048a4e71b8433440b9817249c669480c719f149be0cc8afca4db41346b15195818e34e2434c19d0332192c43491949a4341346a140b99a42338482680b919c934860648d20a4d712dc245843aa39311fc2478e38816706740cc82b7016521de43b88370875057e027815f239149a60ce81990165465610a91951ac5199e333885ca4cf2174847886f0cd1499602e84730a9134860ce8199017a02ac6904a5983c22962931c21906ea0912930c42f0856153a92fc62b0c5214ba92ec5d50ec605342a8525b8f161a2c2cd525983d607a415c52578b7201dc037859b074e06b292ad04b007a477a0a5c1470296) (ReplayFast.packedGroup 6 0xe4c2be449b805e184c7b440e381c61c7223dc0512079114e3089187233d0ede0229190876718343f343ad833606743e843a58cae1b4a14cc31103f10a5602e922683470034840415189ae0852062c335042d02d626886ae8007000c0a88d0919f202d40628ce482a302d40018ce102460edc0cb83ad09aa054414a82b9057e068c68682991a0a10ac9538e5b005200f401f8d01251e33a467880990a32097c8ed42998006068c68680b5075a0a5492c815119c2066422b847d0532010494a4299833606740cc802725062bf20d1c123016a0edc1d68295057e1bec34282b902a2000c67084d5077616640cd858f0b2a188411692212116471c3578cf11a02341412f803b08e2476c28a85170a323464674873b03450a560a880b50006048c14a84530e0a194c11691a9046633f467092211a0233c40f48ce519f2066c0ce8d1505320e946828471127e479c013803d19d10e9667e92211a020e942c383b30b2a10ac953803d0eea33a429883270a3a3462229c29503d2054400180b519ca33e467081231a1a114c68a82990dce18e423d8d0508564a9c72d803d1a0233a4243907888f7066c0ce845708fa24fc5d780270082127a229c29502461964949429582a2000c05a8ce519f2048c67a829500aa114c682881d1002210423d8d0d08fa190c3238d151a3a1bec8f2447b8006048c0a880b519ca33d402a84531a0a338438292211a0211c432191811a29114e67a8ce119f2396c7368d011a2a11ec2298d0c88f71844243854888a710ac0cd819d1a42009c0f3929882a33384091800d10d102d667081231c26003443480031c26018c682805f19da018467a864b009633e40918d0908ee46ec8ee88631a2a210c68e85ed0caa207414787a88167187c01d84528137017432140158076187c8634003824602cc00a800301364a4423d91c88137338400a80b50246035c05e88691abe018c8264003802a000c7338ce08007000c05a809b01ae38e204dc09b209a1ab405a409b816a018c356400399c2048c05980150006054401780b50136035c0b1409b824602cc00a800302a2115c0cb819d03320a0404d84d91bfd05460178031032e067423d8b8b1b62135470c4003802a048c6708869000602d400a81510d5a07a422b819b033a01840138429093a264a0a8c3b7075a066415d80af0d59000e67080b5024602cc31086850dee054435786b109aa0a04001812309aa193437b86850dae0a3c24d82b70d5b035c6a3449b82461354257805301ae3754720881d205e4862001c0d7000505460918ce1002a065c0ce80950d5a024a00ec01d21e502d609180b502a1114e21d9055218d02d624d80b5093a3384091801508a5126e091801510d233820a8c015016a37c40a8926e88f7126c93d415188da11d423d9280816b005409180b5091e12246fa8dbf1bd902d60a880631a9e1f7405a8d288fbb05440338d9302da0eb42158015254e0edc03182b91b960144059865102461f7403687d70db2367c86a8e0482a310ac00a92a71b96014405981230336065c0ce80b9004e1f748de81e71bda36ac30f84891cce05446c9816d00da1f6482e908f2432431c2578e4e82a3079c11e8df50b1e161c2ca8151030a14c447385e30bba27120a8c19b0b0e06640a8915f24a635c44738179118d005600680b900821fc46f68489001a02e401e87f11ae200fc6d580411bda02cc00a823323ce379a00ac7f1002a37c400680b31a4237d405f904d1a9d005600680b9007a1fc46b8803f1b5601046f680290026005409180b30c42014c6fc8de7046635e46e58e051a5e190c6a747f1801a02e401f8041005202cc3f88d4b1a7235fc71182331ab6014c6a98d4302ee355c0368df90fae43246e14d43801a02e401e8d429aa702f46a94df99bf205dc8b387f69ab702f46ad4e23801a384e05c819921f537fe24e8afc9aff003405c8041252134e60598d4b0ca6003405c80150246188434286f71a7243aa6a5cd7f001a02e40098015024602cc3108d79001a34bc05e8d4a9aff003405c820d007e4a640594d798d0a1bdc32686091a7335e480f8dfe8fe3003405c80b30fe20834690803d008234e470980d71afd384e020929700a200fc01491e10fb2417406b922302c535e6357808f0d6134e606b8e268fe302cc006908b1a721fc4059800d017200fc01e804101ae08cc6bc4df98c3e47ea6bcce271afe058c8f38e129a7302cc69080d71ba9348600680b9007e066c2c785950332429c11e838d0ee60ddc0a785508fe300348ea80b382463384059846d0eca1fc4240848b251a388c733800d007e41da3f8c0b319c2048c23687651a711f460f3803f004d02ce05980d31bf1114e26c90fc816733840918197033a1f4421587f1016600a4018802f005a4a9c7208d790136396c140800281671fc43e88ce108a638bc6908fe71c5e10ac95380b30082424a690cce10fa21fc42298e2f0856348495380412181348667087d10fe2114c717812303360674860909b1cb6058c7298df51baa184c69050c1a09a424e6f68d57817a355a72dc62b245d38be0918e41001a43f2229c7f10fa233840918453001a018c4348e5a88a7114c3f887d11c5e3f9e7f39093209a351a849c1231cdb0edc1d68e6c9fcf048c1db83ad1bea39b694d8d629c5f114c30887f119c238bc6fa8e67007e)))) (q (q (ReplayFast.packedGroup 6 0x435a70cc58b1c31352e12483c70f9d1a9e3538d4aa57b1cb458d479787961e5a95dd2510485194e1bb86528613416c3e7830904d939b634b83cf113239b48ffc5790f2939b612483cf0f02416c3e783031cd937b66f68cab17021a6466a4deda3fe1a546f651ffa3fe2dfa95cc1ff05054ade10c83750b1d4ad60ff8286a55b16dc27192ad09c1453614186850c5a1aba177c021003602a214fc39b05de453414f52b3803e006405652b18eb645e2957c75d0f554ab62208502822b00f408a47238e46144417f52a986ba30a2953c2fb06a50c4e1788312a54b0b6c10c840720814a6e29885330e7a11428eac40d0bfe181436991d485fb0bf41de5299803e004404a4f378e5a16a407a8f36a20b10041ea82db22094a5e1e58d20a52b07f412352938e52219a947ccc3177e1b0465f528d8d2a12fa81dc40320754a0e172840307aa4412092c1250f210d5617c8354a5031d3c426527f86ee0d4a93dc6510c1149e633f8244a4df0be43294ff185620bb24fec21905c2100c7f8479187ee1d3c4fe84b4854b2094451879085430a941cc82a0a4db1cf439986d0a4b3188c3a1525782660bfa929c73d0c1148ce2778fae8da31b3c368503da44640f404b52318cb21b4a913c3c304e1488e00b800d012d3e761008f9ca43313cc63b4497897a125c260520f85c61f22906d0731fc947fe34d8ca8a3f7095c04390a0a3cb098c3c85069888241a28eec6290d61476e03282bca3ab07ac0f482baa3930f3c16b86971116471e8a58790a37b18b435851a38f16468a896c2b32259467e28485b7088214ba8cac5f90d6146460a48145004d0bde3c482f6a30f00f401f832ca13316dc84c5181882239028b9c00d0159459e288859aa2bf020c34c85a7097d453610683509b9734e41ee81970b7a470c3f882271b9634527f6c6970d8239926d8c4c1229609ba274c4e918ed351e1798d46969f36c45a78ba684df020c34d826e84bb09741de485b8492216a5a7c2cd05922d3a68ccd190f2904260848feca27f017c0a750fd896621a2151c3fb0d820a8a81cc4031ff534662ba87a490b70f3c42d914b1a313f4e20190389bcf09446f344bf89de0b441fd86c1097d180e09f8fd28bfb17f430186d2a1e7196436a50e58b16021403c50d58ee2354a860c2f306a1429e0df805f1ff5043e1ed810f0116069a849c89720f33fcc25a50778b1206fa82ad11f0375413633f8242a07b00440aa4e2f8bae38ba7f7c2e51fdd40be236866ca04b171c4e2486581160a0a3a6c7490e9a2192810c7f50e5d22462eb84111121407e1d48e40821b1d04086832ca02f19543b3500f8d2209c27f6c20106593f9e1d5828a9f3b04241934f658822175c7274f4d80be06227a4c14108be154a78ec10d05ea399a6eac1ed1ba93a4e1ed840d237e403c042808b0afe16140e08e53004d39c635390fe84ab1e2c12a83bc84130f6c104873f0651200e09c88029cdb1a5c124826c9ccf04cc78b4e5b8a124542729c19b05ea405a6fac0a71be9081e10381090659393e8df8e419ff601bc6bc4e398bae15da717c3bd1ff6389e03a8d7881ff03fc08780269aaf16dc6ab4e2387da0fbc5674e19895235e2709c24323160632448c89100c244fa702c2cd05b22f326ffc3b107460ca26fac0a5004d37c60df902502a9275633f877c93a7274c4ea86089bdb1a5c5b344c98eb613226f3c2db0509375617a80269a5316dc2208d290a5d044e2de83dd02261fc47f281c1044e372e07f802684bb129c254825c9b3f3f946cf81ac84b340cc12c83bc9b870fbc1f58ae69b630b341698b349aff0fb46bf4dab80c6127a6cfc03d012d364e0d68fe5007a446a6bfc3eb17310bde17b83bc9af306fc7fd8d7180be02b26afc04108a9356e00f81548e3f1c7c3044d578882136a6a9c5d708221eaa368c6d10c111ea62dc87a89a331a6c68c4d4f84aa484a6a5c3e101220a226a3c4090779350e12a868e9a730f740894d2f8d2a13bc8108d209a53164426d4d218d2a45ca68ec4410a691d863048759044a0d4a3acc7590ec2182268cc08304e134561ee8fe499fb07ec12346cb8d921b2c30447ef87f61fba074c59101d133e6317923099eb011c7b2451d88e61472229c49308a50a5623c829499e318fc9524ced832e495a674c0512395339623f927899c311e49134a098c3e28225c5c63d23fd09e62398278844f003c11349c587f63e722f6c2df0bd91276034849c876718e41d9493f8c1e49f214cc61d0531239e284920e918f0f7474944e5892613921a2c05124650656073834481bf065406f44a5884a1292356c5cb0d5912d61fb84b490d300ec90c481d80ba20722bdc5a90af52186244919e807300e4872485b879e3fb2089c5b90225016e02d8860907b100c80c47f1832e216a0e0c199038115261eb81aa863718b42a440e38636038a1dbc62f076d186602386188fcf100c91447dd90ea1d9414147d1835a495404b47a99fca06b4037906c8d5b0ff43d14653843244b225ac5c70969190e1f08f488bdb08743659040868f101c1a345e787e21b0416788a08b3315fc2c487411e99163e09d840906a1161e7fd8afc8afb0f6c2f38e70838710440e14549807e0a04105451d806218447b4863d0c224514018886f10da4174864843d0aba4a2a26bc83d2361127632f90670baa3c740df4395872a) (q (ReplayFast.packedGroup 6 0xc7468b86571a0e11f44314335a2ca1b6443687ff108a0cdc31f86690bd2465a18ec78b0f0a1b7c3708d1305c709dc8de42ada2ca1b64436863f0f161e243c381e72636340c308930b0cd2341c36f842b0c1218b468986e1025f1b4c68b40c58aae08dc09780c51a1e33dc6778d1f0c7e214c32d86d9263621b48038d02818b10ac3c58597077616342c281e7018a37646c88de3009e05ac32d90d7263618c46e88de105c609f2062c051018a18dc32d8e631b4e214c0b588010db20d6443684930c9d09f624591f4818b0144215878b0f12079c98d86090c1618c413e831d0c7e0144062866d1b323694156886e863b09f46ce8e2d1cc205ac018846285c71f64156d05d10c109f6249823b891238b2097c557046e0ed41d78351025e4c6c995823b055a0b8c6878cf704fa340a171c2ad063a0b8a156c7890f0e36746d38d9b1b324c643b3853908ba0ab4985431d866a05ac18e885f10a638fa18ec7890f0e1ffc400915906b245d4036853900621d9c71b42e39bb236446e98dd102d61844923412f8476155c11b863705c6376467b8d911ba6120418e816b0902031c0368d27005a09d46b692511bc243c4097886c85c718dc11d8557046e0b8c32a8e631a3e369c724848110a605ac40086d906b221b4327c0c700da43c46a0802d1cee09d49288d8c85c718dc11d8557046e0ed41d783510cc20b8c19a8cef1b3a366c24091a511290b8e2c685930a9e18dc8f686d910da1ffc40d85f1046e1e2c3c28c33112a193c14782db05c61ac45cb8c351a1e345c68992738c1a49ca5cbc637172e343c8c48d12972f17c431b816b1eda2e5c1b24c338c6e38fc61990f10ed2391a619c4931a0d193e31b91ed0db221b440083590ffe206c2f88237112a193c36f82e7186630d4997c47d1a1d30d60b5848106ca4c54180861898671794687816b06ca01b45cbc3010052082a44accef1b3a120487887691b49193e327846d1129193e2c683af0c9e2e5c68b8e5f09024c1a5cbc787172e14f461a4b978d8214f4619464f8a7a2e5a2abc2450cea079c1da83af06a20914313864f0f161e2498d85570c114cb66e78d971c22218c710455788564cac33f858d0b2610ac2ab83b5075e0d443c38967132a268c3a78e211bc60cd46d3532ba4c2340c23f8e24a4c311c42448d068c9f1e2c3c4858d0f0e193c3b392610c114ca6243848d1c512a2652c8a88a64f11f42438e24a64b1c5c8cb53238cb6152c3b353218cae1b7298fce070dca37da98ec6e51be6195c703531b8f161e240f384290c66182230ac6150a2e12cc21b53198c7a18fc6e953178bca1b7c05853159c7e38b423a8d0ea62718443078e34a623116c27b91f880af015c8f5530f8c5e4b8a986c37723614c2e308847322894c261eb81a68e5f193432c82408c37145c30d872ea1df11bc259861721de000421d41518c7e0542983c1bf15f94c162e88403037d221601886170879151e2a386c690ef192c4424269896e00d443b82688feb1fd40fc530382d23a5264fcb750d36327a980c1d914c14bfe2e68e6ea5fb16dc29747fb8a2e1fea0d7c5b5035d4b8e2d78ff8a4bf003c00692e29ed7497c357878b1ed504961788124a5f70b941ea8fc4a5f310342eb9143037e04cc6fa52f18e764bc297bc35d082d3396328915c90631e0c1248831138927f61b789fc89d313b427443f5805e3392113c197044d04ae1fa812aa4df0dd4937410987020422733c0fd1ccd0a6601b82988aab01742aa509180be42421fbc3f7171d2e761f883ed07d62e728c6c6db064d3cd61e7879285eb050c8c6410d870a043207dc0fb05e93a2e06a80c31d153b6e76d80bb1e694bd632f86089abf0104228468f89b2357a12dc25b0d1d4bce4158416a5e30f7c3cd52ef87520e7c1944117803e004404b40e581ca045a862c1e721894bb62df879a9a8f06646a3518781fe3f92862c1eb050939f68c3911a85eb144417a47d18b7e412c03787d08c47188c31383289cf3189487a40cf9cfa431406780d91cf137561ee8dd506560ca40f380fea5cf079c97351ef8bee181435b42f585ea47ba93bc5f124ed4bae0f081d915054ba61d480eaa5cf07a411e52e58c5611326afc62b1abd45b63c382f322d9430602f806121812ace16982cd156532862d185a10b3e3282929c5d913e9356e00b8d5a8257172409581b48e671ccc92948079ffa201c4e252e3a0d6063a970c9c525bf40fc69052dda07e1e5296dc13f04460d5a96cc621209137e61e58ab091cf16e447342ef806237e2011c2ef0046182296ac619041618b426d486583fa21928b9c08b0206069a1a6c34d25a939f68628e7d019a3aa2811c00f22e51c7e007800d015502a6811871f0b35008e00e802301514b5e24f8502a5ab039c3904aad955a075c6344aab98ce075c55547218e420bfa969c38d03194b168ef80f9258a4912968c6290e854b3e0eb8a9aa59b314c965c1cd16254b262de8103259149be09a926e95132a240eb81cd14bd2a2654481c515e920be41784b4a02b0f141ae857b202a433a539cacf038a29ca5f8cfe917e10a962bd8cae84c30f1c130830d06060a922c7c58f0552491218ac3c1062901f6125807d04e14b2604681a8a58f0be432952c5a4aa37d2961c13b03151e5e1e287948d731ae43cb52c18eae143c2a652bf8eae1d7c34f50d78cb6) (ReplayFast.packedGroup 6 0xd2c1b48365090217a42f5802b0c9a18343078e69074a33a2326c02b0bfb060c7b4436986ca14b41b445eb8cc609142f5931b0f0a18343078d3f1cd209d426c92768bd70584331824500b60d2c1b285e90902448a2f4c48100a64c6c2f4802b1a4e09d430c92511bc2183c441886d21923c946f186551bbe3d746708d4d1bae134c73e45e9830617a47b482770c1e49446f043658902014c1b28d6d005a47842f483a586b2463c17143658306120402984572636198c1d284a12356120401683651b021d948d08d871b1a183432a82951b110e960c184812636011c1d2802d06ca09d426991a1223636346a28655013636221b4c48100a6115c98d86370c66011c33187890f0a115422d8743094213e418081fb064a134c26883650bd2060c0368f6d0fb60a3c40d836905d917a66ee81830c1a3da2232cf7d21e10e9624091b486cb00ac0168d228697016c331824502c233dc98d847d2342347c32a8d17063a452202dd31b0c6610a4331824502c21e2c2cb83bb0b1a0ebc2c283b503ce016c67b8d0721ae195c1a98d1f1a2e0cdc18e922518564c6c31b82e70e1218649288d13060233ac939817b245621c202dd31b0cc609143c2834b00b6390c13b82e324ee1c2c26c8e3b019634ca02dc34b02c2198c122805b0c6610a43c58597077616342c281e721ae0d9438482e286cb37741d280da86970584331824500b600a41b2931b0cae163431981e7085216143c585970776435c033860d0c6e11941a580c71a4e48bc2abc0d51bad1196306931b0c6e378c73a8051092646240a88873053a0d646b484e5018e36342328d4086cb18340b08663048a016c98d86370052374c1a58e490caa39141b2886d10e61b641ac83451aba017c27280c71afa34cc232c27500de33d21b2d31b0c6e18341a58e490caa49cc722434ba2e246ba02dd31b0dbe0b8c02d8dd31c86014430686e11c8a19541a58e4880b74c6c31984290f16165c1dd858d0b0a079c86b865700b639d437080da80b74c6c32b805b1cca377c30680510697124c1a5405b8c6610c437086e500b639448d7922f100234ec1ac802b066b124c6744161805233fc6e781611c1e4c6c1b28e110ca2195c1228e171c3a0cd498d86571c3a194470b8067008e10a40f3846510da21cc36c8359068a35542728d7501c2009c03780c71a59119698d86571c3a194470b86370bca124470a8d8524e6386a1b2c1611c1e4c6c1b286751c2d0d960b08e0f263633fc6e780510cc6120412291490c6e1e1c36f82e31c361b843748e1d1c2a462443686d9248208520b0c1611c220d9470b84638a3a33fa1b2ccff02c2384423a8dcf03ce08dc3138deb06ca193423143659bd6373c3c587890c120d94231d1bb1c390d9633d82ad8f0e17f20b5c3b9075e1aec14b82bb0cfe24ea0b0c78b0f12079c21581611c2e189c93d41619b9e079c0148cff00a2058471086490856198c245824502d6195c70e82ad206a0cd636f86e105c6386a156c05110e60d640bf827c82d718443248cff0062108402881e50f161e243c381e70c1218b43188e1b1c3e48e438b886f10da219c82e86d90d0245bc10a8e1d1c2a0a3c38086d482c310ac3c585970f120eec2c685850f0e224c2a5865b21ae11b43b3860b0cf20cc410b8e168053155c11b802919fe373c70b8d9700a218fc0b08e2102d60ab4707913910e60d640b6827c855b33fc11b8e1702d601443c58597077616342c281e7085218cc86b8e11234a16340f384290b0a1e2c2cb83bb0c66435c7088cff046e385c0b5863f1106387c15682772312386a156c58d03ce10a42c2878b0b2e0eec31990d71c2249446ba802d24e105ae24584811c1e384432d931a82c300a467f8dcf00a2365c2ab82371c2e459440086d906b221b40b08493127e387c9288d75005a48d20b0c557046e00a470b8dcf1b2e459436c886d0c7e33fc17382771c3605842408e11066a49cc70e41618c1a373c6cb91650db221b43a2863f265a19ac19a86e11c390316015860d24d500a62ab8237018a0ab40148dd91b3a014432491af02d620041ac84631c5a00c4036846d262a28c4180816106ca480c1058e610be248f443d4161801a010c6c1846502c1118e11b8dd902d60d9430c830114610d9611b835184ea013e0638d368053155c06282ad0052013c17183651bba1834370849306a10d9602782e30c760ab402891af10021b641ac886d24e636840b58a3106020d9413e8e3086cb0b8c30c8275018e34ea027c63b055a1b7c173804f0bca19a4248848b0902183402d83390e2638a219cc6190602060c518405b9bae37446e98d851bb9013e436887110e61b6440d8359235e3644027833902d60d9413e83010c323742014c0c50aae0ab4014805b0dfe377a02dc05b074b01442498f6e8053016c17183a50c1a36840148ddc874b18ec334886d0db20d448d784631bbd0d4631d866906a201441a5435190e60d6443685eb1b220ce40b5853f22e9016e31d86df05c60d446ee8d911bbe1834231866d10da432402d83a488c712041d2c3351ba50d4636f82e30c76014441a86d910da00a46d18da12312120419a8d9a85c71e2c3c282e28053014441a86d910da20041ac863b02d628c41808493069601b406391890c1600a4105827704ea34ea19ac78b0f0e0e92156c2371a1e33dc67782ad066a))) (q (q (ReplayFast.packedGroup 6 0x18cc1dc83a70b0a164c22d88590a660a2404d42038406124433586ef2639080e6fb8e3b0cae395437386688073011c2498038818b18343078e691cae36147234039803e08d402380c501a600e20b5c78b0f0e4c8201cc63f00a237bc018861102d6382c336861110de21cc82e8359235a00e413e85151ae6056c021831f023603840b28d9482d718443c48785064218c43a18515087a413c92140c5808e007c11c82350f16165c1dd858d0b0a079c2148633018a05ac10190d71c1a24fc3bb8e0a840705ac98d847b051e37cc87c8e0b04221db41018660842318cc3c4878506421d0c29684e51ae505ae98d805110da43240b58e070cae47ac6f9416b868a35440b580d51bed05ae436863f02d6031c695416ba19218cc917806f1be645a48db805f1b290316028917f018a05ac06b8e5482d70314023931b003e1954064821102d6058449f817704ee0c6c8748d3484ef43a472841778c661e2c3c2832103f639a469f84d90d6d05ae023801f0c7e01448f69061018a4c6c32a816b08f60a3c101833110da43240bb421181ae3962101c78706b221cc98b416ba636195c06b8e3a818b01448bf804720c24c6c23d828f0c7e031443680c902d6195c32a82031aba3924699916500de35c46cd4203a636011c31f906100a245fc062886d10e60d64064816b0caa43248f68331003e05de43b85390c7e45a42728f251b4e36346b4805f213905ae86486331ace34f4917806f1c8a46dc8b4805f1b450316028917f263618cc2148047003e08e43c58597077616342c281e7018a195486b8e4511061db473940c582c201448bf931b02d6195c062416ba63619846c28e6482c31bac67840c5a63611ec1478787262e198204dc31f0c31013e32b8e3e809b1e2c1dc83af0f0e195c92582b90db9011e00f8239046a343c014c0d31bf5007e1d783b50052058400f804d018a09146ec804f06a6398c04d8e3f02ee011c1a8820302d6360a0bbc42b009e398c19b878b0b2e1e242c2878703ce38b40bb82e703fe09dc13a82db0c1239742718d370cae12dc5c88e5f18461b0461041778062398c8d7880106b201441018d8302ee12240364203a4a21df20b5c17710d628c473083012405026e0b0801f018a37640268029048a013c73191af10020d640288457013638b498a80312395026e062801f009a00a40b082451bb2013c22b87872636198437f809b05b602c204dc3391cc5013e2c6816b03ce16143c585970776080c716842921ae38fc23f82031c5a4c6c32a8e5f0b1a05ac0f385850f16165c1dd842921ae38fc108809b1ac2017c070909b00de013a108c0511b063bec8f0420382d610c401882ad040633a43ec905d05c6397430b821123c649446c142e38f161e1413b86b724a212bc21c8d82840710c410182ad88da224c98a42039cc200c4430805104050846018805104ea34dc25b843b040720e43ef91ca82d701443c487870be218b431882050c66080c72e8e611c5a00c41088e3f262a192c0b591ed06621d9c29c8183037108467168e6100a21e2c3c487871126152c2368767066205ac8f682110c8a0a3c72f86d50e02128a0b5c0310ffa200482e8359007222140368d830a2a056c78240c58cea079c313802b046e01340b0878b0f124c6c30480c51c4a00c4995876f1ba63924097d1af10020d6467440c58b1a0ebc3c383b50b26031423a876f06a604bc33f89a312ce1d3c2a68994825f378c70683b9075e19ec33f82ad057639d414b893a818b03143b78e36818b37448d7880110823c92026c01f02c2079c68782370c4e19d498d8d0300561e2c3c48609009a016e3b78d1e809b33ec67b878b075e1e1c1da8745066e0d4c930896702d619f4097402b8f161e24215927a803f058401483af076a198c122802b009a33dc681863f0c224484683805b0002015467390b506a6347c19b801f248619a4236831d2496345a00fcd1f0c2218fc3c4878510de21b482e86d9110e084c147801f0a721d4c38b8487051a346c21e8ceb0c620d9200fc0670c220e9c2c28307223e06b4056846d244a003c00f8d5b087a063c28a928880b74484683863f0f121e1c91f886d0db220d48f68d1f06624c8a026c02b0cc609140b08029009a014c13c848100a618f46e8805b1c6e0b8c06285e485c71204029863d0f0e21b436c90c9042a47b422e828f066214e48c18e330136356402f911f018e34c202dd1af21c60b8a026c02b0cc609140b0802903ce01346e8805100b646bc36c886d09260b8e31f8f6f018b462436f82e31c61016e71287890f0e38dc02d854b0cb6224c305876708da44aa026c16100521844245804d066a031482e886f0cda490c98c90b51bc503160b0804d091618441a5835910e6490c062434b82c20134062805102fa09f219ac48b0c2218ec336886f10da417436c91af018b21846f0404d89161844018878b0f121e1431883350c7619b4437886d10e6417436c8359235a10ec8d78515095e1d0c10081fb064a1adc6b68ddd02ee03140368d27009a446c6a643358c62122c308878b0b2e1e241dd858d0b0a1e140f383350856182486b86370cda21bc439905d06b246b41a583658a2a0c943a14335891618440188dd3248621cc1ac83348697378c6c6805102ee09f202dc78b0b2e0eec2c685851c6e389421590d680570584331824500b6) (ReplayFast.packedGroup 6 0xd163b78d5286730ce474080bb1ded0ce606380b71d0d0cd619a80c701a63c2219acead019a39fa192c0b7017639fa13bce85018e3bd2134c27704d2264a190c403246d0c7e20090da863b103491442ab8afe3f92134c46d04d210a421582ab0cf60c6e23f849309123eca171c5d30b350aae155867b085610a4171828188e211f475e4269850209a2155c28108da09a62818268850310a4155847f08e210ac99582691a020a02171ceb9055b121c76442ab84d210a4215932b0556341414042ab84d210a4215932b25220a06216842f0bbe17842cd426984d210ac21482811d7211dc75d4281890611c47634269891209a213ec40d037d09e616c86f284ef10ac214867f093d09a62158429091e11fc7d8422d803a02b2108c6850d120afa102c61d00761fd430d42038c2619aa100c3cf0d2e168c3ca4177807610f20b5c65d0ef903462f187c881930ecc72240c58c2a41744379136803f45ec00f409ba21a45f202ec74910cd01363c58787055643ca018c0310bf900e663e86c118f100b60168d07091e38ea016c47f08ee342a014d0dd1a16120471d401f8f161e1c32b804d0e021b4a002c01f000a11b48bd8005005a007c1168d07092638fa002c029005a007c1148df301a60012014c039000a007c114822d03ce197c01a862d0c6200a4062805d0136380202ec6df0f161e1c02e40c58062034c70585e5236621ba04dc78b0f0e1b7c37086d31c0d017637586e70da6399201cc039000a007c11480d31bdd00e6002802d003e08a40f38633006a034c6f940358f161e2421592f4800b00b400f822b045208b43c5878903ce343c683842b0cbe4c6c304860b0c5a18c40ff82051a2633fc68d8cfb0dd61794438881b10de4174681842100d2197c30a851722fa342c21b8005006a12bc671805d1a2e18e401c405d8f161e1c37e86d2807333ec35d868110ce1c5c68f803920ea462c198836719dd00e61dc83af22360afa016c01f045208b40168d0f19f618f402e809b10da432401c8d032636197468f853b219500e6062801f005a01741168d0f0c7a08a467d822b19fe026c43690c922d233bc03284570b0a164c0f3843100720a3424f8ceb0086032431686311a26346c297851701a231fa064c02d003e08b4687863d045633fc1468ceb008600e468584570862127c30880c500ba08a467d809b10da43248b48cef00ca21bc82e84230f161e243c381e70192344c068899d191a265c87586091a2e088432e868118361d3468f40d19a1e18f467d809b10da43248b48cef051a33ac0708d0b08ae10c424f86110dfa345c7ae826919ce338c03780270f8a10544bc40c98e0e1e2c3c291bd0d5e0a042578ce3006a376a062c02d003e08b4687822919f61e2c3c386df0dce48c468b409ba28a4c2c2f2860b018a340a01cc01f045a00b4687861100ba18f41148cfb0dde2e2c815886f10da338c82e90c921de00e43168d12807318f43c5878523d643bc0008d131bb60a0401c405d803e08b4997802d805a007c114822d005100e625786b6805b007c114878b0f1218f4240802d085218cc87580390f161e148c485e50dbe017404d90af1caa02d4732409b8f161e1470080b51bed017637786e51c0d00e6240863d00a63df2016c481003e08ac1148039005a37ac7078e1f00ba08040fd930b006221bc82e8ddb095e032405e8d2d22363552016c05304f200b202ec6310f121e143a185152616413c108402d830600e471a801f045237bc240863d00a600b402e928a805b210c42087df10e601b40638467005a34c47188d7b064a0c6a02ec539003e14f46cc80471e4a38da023c7890f0e19741a787668073120431e805308c9007e01c801f046a37340698cf68073011c01c80d11a0e11f401c809b10da1b6400f823519f60344683805d22fe345c40e828f02d6195468f90c90c8d05ae3c587870db9034601c8047013621b436c863f0f161e240f3842b0406034432b816b263618241478d030c62085484385171a35034601c8d17003e08d401c8cfb013621b436c917f00020024023835b10e2215c8308ce70c7e05dc1c683890706080c13b886f20ba07943b887771a3e346c307871722fa219c68186810c32125468982811a160344671427799f60ee41d787850f0e492c15d8d17052e45fc5d98b9f142e2ed45c3805905e21e4479b81df0ad9080e01c801f046a011c1c1846d07720e9c243848d1a06342c319922f253e18620bbc2131e760a3c14b8d0702d6345a062c78b0f0a1b7c37786eb1a1602d4689409b8072026c6818633003e08d467d80470c7e1e2c3c280c52312179468986df0dde1abc2688d0a818b00e404d8d03003e08d467d80470c7e11b406286690c1a344c6888161891a342a062c6ef0dd6342c6888d128137007c11a803919f6011c31f8611261619b43348d0708da1b9c0268d168073007c3bb8047018a4c4c02380390db221b43e5809a818b011c04d848100721b64436801f046a1ddc06290f91c15031600f804700721b64436809b09021ddc0648161110634fc0bb831b1cd1026e01c86d910da011c31f801f046a026c13b87772636080c30780c51c161244874409b813609de3bb93130926490a108c611091646b204dc4e701361ddc062409b8eee18fc13b809b042212546f94277a05e3442108c09b08da12540b08e428137)) (q (ReplayFast.packedGroup 6 0x17643b88055009e015c249822f19ed015e2c683af0b0e4c1c117805f1bc633dc30a849b24fa374c4388857210614e42b84055800a1e143c38dad083a1c4c3e487770ee2176402a805d045e015a02ec005092633ca02bc3a70b1a0ebc2c3930700be33cc04d828f22120bb202ac00500aa08bc6d44055800a33cc10680051b921e1c249817f00a2026c856828f1b6e358c2424029819600a4027c777016500a602a804f00ae032c02e855700a20d6c002877f0052490c437886d10e6423c36c835908f60fcc3b88dc919be00bc0fc885d00da0bc46a5881502da0d0a014c0cb009e015c02a85570bca031401480cb009e01542ab863f03ca423c05f8866818b015c4c840298052013c3bd80c500ae032c02a805d0aae0cec19e863f06b61dfc3c287870e2e1d243368c8f10da1ddc1c486d919ba39cc620847b05360f148688416817f00a4027877b018a015c065805500ba155c19d833d06b600143bf87850f0e02fc6478241083a31041e28417105220ac44c80d116be0b6c1738bb5191a093c35f8cdb103d0346126869323fe207a05fc63f000a1dfc336886d0db211ec361824f1caa371466d802f03f2217405f83c72499017602a80cb00ae1dec02780c5000a01746e28ddf0c26014410b405d80aa032c02b800501aa0144068805d0ee2372206ac04f1bae035402a40d18c72001402891ed0db221b449f805d0eee371a02ec613042d015613480cb00ae1dec014804f018a0d6c002877f19f6342c67b8d1719e6336420e81e50c7e1b943098203052a21bc4368d0720ba423c36c887900aa339c03180d100f601bc06b8009000201640fc885d19de0f1c12f88931a3e0174109829b02a20a3c88e82ed029a1c242348d130bfe43f484880411a0505463bf8787183a30343cf86c3082e219c4148719103d01761e3800903ca083c19e82f102a2017436241518d061a0491d40d7800a33cc31f820310de423c06880630c2647a40a840d1800a33cc3c585970b0a1e14671803303ee2174689825f0e1213743584055853a01540a840cb8ef6343c3bd80571c9a16342c285e30bba05fc51c40578ef6015c726848f1a1d0316062858d0b0a1e143c3841d0dfe0342059c0050c26183c6e3409b800a36a46e38dc908f6438c49f405789260582027c0290ef6015c02786ff0099013e2c683af1bf637dc0278587092233ea027c58d075e492c8d8804f06924c1a02bc0290ef6026c02b931f1bf5015e04d86df00ad026e3bd8029045e37ec6fb8e07013637cc0028dad0c2633840298cfa813700146d681e31c0e37ec31c86131bee026c0f48785006a080c67d886f211e02cc01781f91bde18bc3158e0b1c021c543408c8b13364a4a059c0051b5a184c01d91fd0966380431484531c15026e117917b009d015e2c685850f0a1e1c20e80d0809f37ec6fb84791be500a6162804f01661dec002842d01ae032c01481631eea36f46e08cf31b6e12445ae860d17161c5443682412192015c30b8d488053026c014826510de21b484790c910ba000401791eb1a0d09968748e511c761bac31e82028197035c16280b30eca09947268d0f019634da132c02916b1035e002842f0eca035c0b18cf30196349206bc2651a6a035c671442f858a10bc06b848a8c2f1e2c3c38659056e1b72245c00519e6099c689442d8ef610b2217c42f1ca110b68bd846e816700141dc83a705061d94211404f8ef6013c04dce4d01ae343a027c04f000a1e2c3c280d902c638a401d80b31caa18e4373848b265210b425786b70c52026c72b448b800a058c714803b04be2174847886f2652443a059ce29000a058c3c587850df2342c24580b304be1ad48ee84af1cae21a482e886f127e1dc472c40b389161be4002816300761e2c3c280b310ba12bc3fb86af106e18a44308e568bd71e142f58c7a890b00e46e2446f858a03160028240809f1dec002804f018a1ddc31a40c59c5a4ca41348e2d000a36cc71882671c521bbc1dc82c5074e0a143c5878916ba248c38a872f0c11013e2c2859709b60b143bd80050c36185c3bb86350c5a013c37580c502c610bc01d9266818b013c00284850c4e03146e3404f84d200141dc82c5074e0a143c587891b7a393413384b30dda2d5c5b4892508de1c5402786088c5b09a42c2859709b600141dc82c5074e0a143c587890c6e18243168dbd1c9a099c25989248c5b07a431f93291bae12cc4c746278dd6185c01d82670ccd186e7288e5d090a1ddc1348e5d000a1e2c3c486351cd2186c31b863f0c1207a46ee461b800a370401d809a8c2b05fc67b45fd997a2ef43608cb8807300e45d745eb8076417484781770e5a07e22f4c53b08b1007600e90808bcb21bc921456d873e3f922a5c5090a5d14b61348289050a01bc83e44dd8d6a18ac26e415da1863a3c0ae8e94875b09a43169286817309a41d680b889cb0b6437a44d985a20fec73544b785ca40ea240c5c3138911d61ea904688cf0b841d9446587f620c222bc6970fdd10f61eb8fc488771a643f744398076187c21bc47323f910be002816304ce37da211c3b9084510b6308803b23f910ae1ea903a88534b748e04423800a0a1220ad32726290c7e16e831e87670f5c20f43a586ee486a1b4c409027648421b3c41124510d966908695113e212c25e4351882235e21a7c3c51f010d2e1e590290af5) (ReplayFast.packedGroup 6 0x9a46fa405b84d2096202bc2691d25015613487a880a709a4321405184d21a7a027c2690ec1013613486ca807309a43ac403184d2052a017c26920d500b6134906c805309a487b402784d243aa00ec2690c1100561348026801342042fc84ac800f0b849074001805a45ec1348015005e00b40f4801d0cc6001c002878b0b2e1e242c685850b2600046da863d001200a418080310cba1824305914510da43249458cf28063164c2cb80050b1a16146da80091b5e1e243c2877d0c5e1b6c3a18d6b0a2a05ec8b5856e805300b400085930b2e00142c685851b6a0024003801d002a00bc33183a7076a00a43a2854d17ca46343be402984d200b400085930b2e00142c685851b6a002400e802f03d21e2c3c48dc90cba182430584588013001429c853b0a7a37240238d8e800309a4003801d005a005401781e9000a1e2c3c483a70b1a1e1c1da85930c26000431786db0c120c9c31b865d0cda1534437908f00122fb45f281f9044200dc5ea874f1b190026134801d0c26001c016802f0f121e2c0f48015000218bc30486db0cba00242f48e11061635f2004c0391c410006134801d000e00b400a81e90cc61e2c3c480010c5605ac3044001800e0074309802d005e198c0048e1b1c8639a431e9145061a21bc436908f21921df40fc91690002368422e8539008d00261348007003a184c0168015005e07a42c683af006200a402b863d228a0114437886d10e6423c864835903ee45a40268d2d1b2e01940708008809b0c341fa8d1a806300141da83a7000e0ca400e8613005a00bc01881f51676423c21182e710de01348a280c8806300bc3c28beb0d2e2fa43e187c517ce07845ec4015805e0074003804f0062184c00a8e0f1c4a4514439835907ea340a00ac01508c6384200ac613034a014c28e8e4700a200ec30987890f0a4174847817710d200540fc851506021d0c3148e4304ce45bc34c869b1be638ec3898c8a80a7184c3c4858d0f0a164c6838d1b14124514180886f20ba423c0bb8869002a14543a186290ed2344c2a68d1f0d3614ec641405190de49f43b48e48806300142cb858d0b0a164c6d98db50c2200146d7803119e5013e8bd802c805f0074016849308fa45ec683402d803a198c0038005048500a6723830d1c21007e00f8029167a1a545a140298d361a5c5f9401f97ea2d1434c8c0a803b00a40368007003a08c400f87751a35007e67b800519e633fc3c58789074e0ebc1da8727061a0ca402d82690e8a0cdc1a98949009d0076014806d000e08c4002801d003e00b40178dc6803f00146d48daf07720ebc1da848f091211fc0b18db31b6e481c00f86250ede00ac6a482c31b8a0d4c6e4829d066e24e2017c0051b5201446d785970b1a16142c990e71b6618940178db523421dbc6e4402f800a36a46d783af076a1dbc01583531b920cdc4b2401d805201b40038231005e0074016876f016a014c710809b1bc5014e01780530ede02d43288005076a0e9c1948055030602cc1868a30816b387c6f0812f1ced02ce6f0830d034a25346e8862500550156017870f1c3e373c02880550fb2485202ac2690c3a1e2c3c4878520ba423c8be90c71c1e097c31280550c12386c4cc8697133d014e01780531c22373c0bf81b90a761dbc7104053805e014c7238dd30137485c3f98ce880a700bc02983f50fb21f5c84790c9242e191c3b78e76805b1dd4014401d80520074995802d244211fc0638d32803b00a433c87890ca21e2c00e406d80521e24003878b04d24b9c027405d8f161e1431086ae80af001402b8daf1b8e0c3c6b540579b160c341888d7480ab188438186b0809f19d48e84039800a37241858d8c8053001400382430b1a0ebc01493071a1e015c11d8039091e3932014c1e91a1e01940278893006a00a424480548053385c01480559c5a18bc3be402984d200146de858d075e479c014404f80ca07a40028dbd1a1e00bc70b8e3f00a6015c027815b00da1f643eb908f2192485c73087690c8e398a027ce1700ae343c02a804e80af38fc23f8d0e80ab00146de8e17074e0ed402a86db065239841868183144101560028dbd1c2e0e9c1da832724d2360a027c2691a1e38fc02980051b7a16341d78e2d082a0bbc014cd8301c2031c69b803d0013009c0378586800f1dec01480071a1e1e143c380d31bf6107438987c90eee1dc42ec8e611cc605fc0048e3f009e122471680398176031c6b08d3700720cba027c0051b7a05fc017858d075e161c3fd832f1c5a17c406388591a6d0026029847f2159001e00380090ef611ba004c0050ee245ec0278cf31a3e341c309863b00124514436853b2192432a027c0d3000d00e62f88858801311f468340078ef6001c0048dcd19f61dc40278e0d092649f443690c91e4a45ec6f94009800a0834120400780520154027841d0e261ddc3b880570072124c31f87130f161e1468d8d1f0e2e11f42438d071a06007c68b8007211e21bc9398d130c5602d2003c63f03c61e1414c8ceb008a36fc68981f70dc21a049398ce310de21b426988670db226a4003800913ba21744538214807309a431f858d075e1e1c336886f10da423c36c805d0b0e4c1c57e805f1a360a6467580e1030a1554683801f065e345c2ff85eb0072340c0228df480bb00bc23d885d051e427a02bc41d0f0a1e1c01487130f92))))) (q (q (q (ReplayFast.packedGroup 6 0x18142fb832502460b94358432583320c94011c2e10362106430285ff0bee181c011854b039e15543dc86050bfe1b5405181c508c640cc0cb84151ac9118e2318d668aab028c30385f70c0a06c42ff8023106607b481986d513b21b046b3454b8f8e073c4a1432585ca0c9229bc5b9005a3fe228ec0a7014a005406892c685570aac0df44dd8c021aca266c0672129125e34d849689670b7c818449b87ca4bb2008c011001a0552248c0ed03410cee21c833a84271004109428188fe0a02092c35f024903a62c480e8866b0bac19a448b8dee4b6214dc3790535083e2ea820e84cb103c13244858b5e152a0a8c4cd02a1108e1d38422806b07a401a447b8d46353a184c00519e509ae1e3830884c309ac1304397a14e37c214fc397053d11e61658e6c8137470c04d404f880e013a237cd5b2079044e1ee811281d31654074446b87023e72233ce4123a5119612886a683db07ac0f68787080a0ef2231c6c1138111761c18350887310e43de845983c226d218ac35d05e20c52229c73b0b7510e63df897e886f11ac0ec81cf11a510be2e184d8885b10b447e81e1121910b60e781cd1311105646c88e90d8223c21fac37b12fd0eb62d9910084d31d741344399804235e21bdc1d711bd0bbe1c682ee84c7098c1c692e684c7098c1c192e684c7036413181db06f50dfe1788f3686f70784466426983d207b4205927e845b06643c38411206503660f681e701b20e7c134837f06521dd411642939fe6207c14987a4866b0e2417742978b463cd2134c26901b2100c4814269839e1efc1a880d908020ffc20284030c0a17fc2fb860712562764486896f1286255c4eb81930b960bc41e587c508ca274a06cc38901b20e9c20f422d86f64a1206cc7bf0712107c1eb80d911ae1f1c0ec892a81b3107c06c83bf07a60f5c11686970c0a17fc2fb860705de1f1c4e981d911d108b64ae92850cf623b44ed819103d207b43e387b30ede275c4ef927f0b8608b41788465128e09a40e38910845b25cc34b897081b3000c81983d70026008404980d9066a40cc1eb80130042024c30285f70d6247bc11680b7019e12bc36f85ff03d207ac00d81e700421c1437d84d109f20aec84080ad1e463c8478d8f1f1e4e192c21c422d895e1b7c2ff81e90036079c77c8efd045a1c1426884f91e0e3c0484086130c7e00ec21b8f02845b18142ff85f703d207ac30380211dd61be415d822c81b3000c81983d307ae0d440098021012618142fb80cd01820cd435891ef07321be406c81e9019a3bfc0f582bb052e3c521ccc5ff03d207ac00d81e700421c1437d84d109f20aec84080ad1dd23bcc7778ee71dda3bdc3099264852f0a5c4a181d911b10d660ba817f03023a3a1a8c7c704c50d0e0ba817f02d23a3219ec89f114620243ea92270732105a193c3a71fc9098e13188c303b625fa14ed0b70b35098e1ac81d706b20d0c14e82630f861ef41e283271fd20cec3d882c505b6073448788f9120248cc48a4327839a234a14ec2630f860d641c687bd0c0a17fc2fb801310320d4414e895d13b60c9c4b9894707820d7417883eb082e20ac40781d711da16d47f4906f07c21ec422a89cb1fca277c36a80ed0d820c5428b8fa4853b0d640eb8359078a1f0c131835110321f1c1d682c511be3d2c7f4906f0f62139c14e8971127225a47d78974853b0a744ac8945202a271a14ecb9d078a0cf414e841706ba24dc7d7894e875b1f0c13187bd11be0cee30285f71fd20f8435790c484c71f0c1ac838d0f7a18142fb81e70d620eb4942841507ea20642168263129225c448e86971f063d8c3ba830d1f35098e3c087bd0c0a17dc35881570bfe098c3d8835d23aa25644af893712361b5436086971f31098e1f586050bfe07a40f3876f1f063d7c7bc84171bca3e1c3d888290676475440f86d504c63e1449689330d822462216c15703ce2574498897307d60d741788f831ebe105c6f28de904c6434220ac2d305b224b21d6c38d03d2079c12187c30f8e0bb43d882c50c0a17dc3de86b106b2055c1c681eb03da19fc3b7818d031e00041d683f50332103409e83bd07ce041c4dc89bd082a0cf414ec95f053a25d41f58416882b0fc419e8417082a246c1ae891c882b1a5c06d896b0e9e26c21fac1cd12050eb60f481ed20390d663e3897e86a30b6c3d891d4864b1a5c47a4277864a09da1a1c7bd13790cf64158899135a15ec4a84327858a0b6417789da86170ddc4ea42ef8cf64a1214ec98b06ba25d214dc1430a6d0a662e992b0852b0b844b14269800e4752133c4f71e95080e2038251057e065c1f083bd05f20bec101808501160052132c6cd0f5509661408eb8849f005c00680948477103480c42318bae0d4210bc40d0371085616390ce841b0f5c2da8333041a3f9202acffb214e0152109c38908cd083e28881470aa1083698281a51079080e12882b920620eb414141f7870a062a0f2c533229e14ba0f1c5d1038106e62e89019029a06fa0d2c06f007a05320c2cffb073e06b20bbc063210505b685f85210e8505ae7458eda82c3173441d41518d0e01cc256414d84d23f7a0a5c26925f104be134925e822709a48c340ff84d2375206bc26901fd0356134873281a309a48c840cb84d2200a064c269257d031613492c4817f09a436840b584d249b2059c2691b95026e134811280db) (q (ReplayFast.packedGroup 6 0x273a313d1d3124e241c1f0828b2326069c12981030195186e1c2832c8c231084213872d0af6214428f460f8f5e256a2e2c7af1391106620c860f06ce18442e287b311fd18461b385a30f02109c21287b3130625ec47f8fe92386064c490894b10420f3c39688970f25183e20c89ab131a16f496490592172021c07c838b0bff482c00a44198bfe1ecc4e88559139906a60d48418887326cc2ac89ae883326cc30786110ab215842e185a30bba10640f0861a8833152421c87c5083212e230dc98312f641bc21b89208c231584462460f936615642b081e1039e186c30888ff0c1e152445a461ba0b219bc4c18107117d18464d985610abe07844628087011a032c3088ee30bfd18462a481ab020e25dc1cf907720d112e62108427084a12e4425889f072a1e52307c9090ab2241a2ffc9870ab2260a0d4c1a90b86168c3c08427084a183c0d58e5b073e0efc39392290bfe1e4a307c1a90b8626bc30787e7027a48a4916839f07d21034302861b00c602b403781ad0b02454c3a287a311522264308461b8b86154c3a287a3115222642bd81e11295183e3078617820a0e140c745ff8bfe225a30ac1cf11f5183e2e185a30f02183c44b86118af6254a307c427084a17fe4108193120906a6462856b0ace06a44d744158ace26ba0d4c1cb035217fc48241a98f1a183c0c281df12ed06162ea8d390a1216e40cb81111ff23f9429881a90e7a0e7c1d3844502da06fc0398030822317542848101022206146768031002a117c20a41858baa14242dc8197037a3fec0c28031075e4762307c1df11fd07b612481ec886f1a6c21b460d83be260a305c5d50642100c82591df0c1306940df46079c824162216c4eb0859181609e810503ed17fe2ea80548bef07844c145eb8f66245a2f4c0cb01b1179608381ab2592474c1d080871cce032c00a839f1e9a06ea2ddc40d00da06ea2d9c0870b0f032c8c945718bae01522b7c02d111901561eb840300a9036620180d92171155e0ef89808aab079c4db4459a326412c8ef81a5228504c619f81308873269c2a488c0886f108421285ab1eb613020f3c1e708b10cde2e69178854300bc00a84490a61079e3e181e684cf00042cd41e783ce076c46241e7937610dc3d889c305b217442bb826703ce0fc44d2896d0f7a26fc1e2855510523fcc40584b5136648a409e922d0872103404e809f135e24f480a86c112a61e841508385066e0cfc7a84555882e075c1ae88e12386254a2a7d15d210617c400684508a9711442424439a45a04f48bc8509087114de32d832e841b0f8463a80851fca022c106452d889e113400691f084cf10dc13384af03ce1f0c0eb88eb0a3b13fc7a54463a2a610e62a7875f065d10de0e68904885b1084212843683cf079c27d842d137510de1e285ab0a5910b60f384f708b22694133c2670f7a26fa1d6c5b507c231d40d28fe484cf0f142d5853683cf10b4482842d03ce099c1d689131e9623ba133c1d708b1079e22c81d703ce099c7a5851c84cf16bc216910111a9079e133846303ce10dc22c85cd078a10e429bc421084a13bc296c6951eb63482231c42d08c63d2c482451d885a2412231c7b108b20f1421688d511e623942e884631166206446d841b0f8612d446e92df11d5118e0ed845888bb0b348674267885a16b42d585a9134e238c133890688b31f1c4c044398836237221bc7c311d510b63e381cd1301106e2d8907088331a544e444158baa39ba1fac3d321d90e665e080a316290dee12883a105f20a14259803f00290d46261913d21490cee379888123810cd616d8346864b174406881be8623134497242ef87ca1f42151c3e103590a561788fda84d30ea481b426390fa21fc7f988991a3108b6188902103f1004e0098536842f004c28e41a580260692106c013042d06e600981b88407004c1014055802601520f5c013041907a6009852c829b004c0a6414b8026052a097c013025d00ae009802a8227004c08940a9802602a206bc01301ad035600980d481a3004c06840cb8026032a064c0130191031600980c4817f004c05f40b5802602d2059c0130165026e009809a80db004c03640578026015a028c01300a1013e009804e809b004c0264039802600e2018c013006100be009802e805b004c01640538026014a07fc01319f10076009801c802b004c00a405980b2467206cc57f037d008e3ad8d52802707ac011801301b217640f480ff117907ae0f5802283db0fec80041eb81b225fa009c02303d6004c22e92e683d703644c481e901fe036445e41e980260cec13141e78b6a455206cc01301b20cd419d40ff80260bba011c37b12fe0e241bd897f002603641ea841f08061f1c21b402184920a8a00dc6971fed004e00982eb003626d43e180139372004c21c89bc8027004c0118439064a075c46f83e10042075c46f81db06a2482446140218f9208b4216401b83c225fa009c1ed032e008c1768439058a07a40f581e70026001c3c3840f04d240cc1df8459123e262414a86970b4613d41008ff7112e227c35d87ed0fa6132416186f5130a027c331812b11fa4354121401383da07a4009801b03ce00841a8838301fe1dd41214325804625fa0f6c3f50047106c21c86050bfe17dc20c802305c20c940f690330daa0b94358839911f224547f688f4873316341cc43258872) (ReplayFast.packedGroup 6 0x98a25cc4bb093507ce25c82b883e3022c00a400b83e207cc005427181061a6413843d58d521a8400e42639976098c3e383d50a3d10ae33d838d25290f563e182638856098c32283d516f20b5c3e28cd2885719143e286450bb6098c1ea85eb08560b142008387076617f2215c26307aa18240ec842a8c1319142ed8263058a0f5c81d45eb8f8a17ac5e482d7166517ae16882c916f510ae3048aa887ab191413185db0bd610ac55383d5058a40ec0e28b20885717ac32282630bb610ac2fec1cf03b229722f5ccb70bb6191423a86450bd6073c31945eb8bb61914131842b858a10aa2e2c40d04a20f8432182ab0b7601b406590e51ff50aae09980f90555147e131860f18a1098e1318cba896f16c42ef84f704cd12961ea84b684c712943e385db094a098c62881d70a3e18342e8840d1ff606fc05280cb25922a6228fc1d70a3e1f0c65c451f953218342e8840d1ff602940df80cb10320f14904820d0206186c805807b19262fe46138b6d1a420d7419e426384c61f0c25244d5873e3902131c26318a2075c54c44bb8e4e147a131c64d094a176c2da85eb05da31441e285c5039a12ec05885fd162244045b68cb909ce1a5c7cc86f11fee135413185a923a6332225dc62b2202139c25d865d1792229c652465d89ce186c32e88a7177919762e283c5176e329c360864f84c61bc225dcb3316f62df425d8b648bd748242da8fe900a60a8c03d864f039a17ac32ac13925a5193e5d28c6317c2319462386c11bf119363d884a5996e07642528a988c97042c0c544a58bb6191420986310949191e2dd858901f219c2322c645196d17161f885c48c8b0784628464387c245ca252cc51094a32da31ec3cd0aeb452c44544a583b22a640e784a50ae9161e1c990588aeb1ecc2c3862b20b201ec3e285748b0f176c2c38637a0b24b2404380cb1dc5161e3e287b30d6a161c28080b10bfa3f6430d8cb8894b1294319cacd1fd22c143d98b250ad61f14591456b89da1a5421744a58bb63fa42b585490f661f142528bb7194a326c6538bef0bd3120481f857a8ad718548df8105010a17a2252c5fd177a32e465e83fb0ad5015e25280568017002c02b463187ae411a316c1fb04861dd4196462b959a2c144538aba8c5317ec30086278dae354a30dc6950d2e2d9230ac10301164c222edc5db148511be0aa846f01c2402a308c7892151183e16c8cb8841b16d4106460d839a2c422edc1db0bb5015e02b88228bdf015c2f7400b80ae002a2edca430bb6074c54c460985ae29a21c8c6c1071f1a5427782d11ec21bc41c8838f1ffd176e2ed81c9162115d65928b23159a2aec1e786971ffa201c4048575113e1e522fbc2e50aa917ae5928b23160a2b342d5928c8bbb48143e6900a8bb7163c0f58c5084d722643c08797219a15e4135446585be11922e2c3ed179516ce03691fa8b1f32dc0ee8a428b0f13d42768ca48ae30bcc2c7456b8b86466a2b3c0b11f3d1596206823b037e04cc036432588120c9403790188aaf477c0d2904a86f701441bd455587fe0dbc1d944bb8d820b3a25cc0e700ca0552167c3c5059e3d8221cc65b0871117e317844c80af015c0ec85548873419c85a843780c6070a216c75f0eae0072213c6a90f35109609e82988833100c2ea86090641079e09f839280af079c02b89b6872b1624286810b05ab01b47fd405791c20b541ca82d50872015c16a89bf083210940e78afd0aca241a212d1df01f24954825813d245a01bc00a841580c6105220cc057137e10640e781e10f7e23fa20cd1df027a412c92a922d01f201bc00a845f082b3f849054395882a23121c9c087011a005216ac057137e0b547f188c485ab1efc2ab41a983560e7c91441118222477a02bc1a900ae0e4c16a84190ace1ecc4e642d587260e5446888bf1192156446582d503a222d216ac5d30822493c85387af1176233c1f5842d11823fa405988b711720b54210c35d06950e562b3860c87271e341ca839308331ecc46843938ad615840e585eb0ae20e4a1cac78d072a15ac2b081df039625dc4c3818511fd0e560f088be872726840c289d080af07842d18425084e1e042ed81a90726225c410819300ae10642a491d3072a25ec47f92c90b650e4e02b85a3072615240d58107077e1e4c3938e5b03c225ec4c38d1d0abe25da1cac1e113190e4e02b81e10831015e2ee85db0b461e042108427084a10dc25c86950c22015c4108847097601ec8e991bf0b8a18a202bc0570bb6177430885a309721a543488437095e064c1ca85f70c2a064c1ca91f90c4e010404283930b0e241a1c9c5a307261e4c393857b0c1e041430d45f7924e24d447b855906ce24a21cad06f0a92078449040578bb6177430885a309721a5421b87810842109c21285f700f612ec423884b10420e543c9872720be064c02b8615939a245c2ac857b13a218144b040578842064c2e28105202235dc2bf851b124e241c042841100ae35e22e2c5c50af6183a2fbc5db0bba18442d184b90d2a10dc8e991bf0c5217dc2ac857b12aa0d9c30a45f7a3a627243db85f68c23168c25c8695086e1084212889f109612ec03d91d3237e18a42e285a30c1e184407681a70f5e0f844974627a3a647e43134629939a258431589348c4f46fc0c985a30c4e18a447b88fb0c570f8482186108c53156420892290f5e))) (q (q (ReplayFast.packedGroup 6 0x3b4c23e8ec68cc3011422842f985f203f478b41678baa19820b2c16502fa059c74d41659d6e05947a847a98596458a3cfc79f19851e8639b801c8f3f1b045df479b831a1d3685a877c87870f0c3a6446388c648b23cbc80f10560852135c3c506ba09ac979477f87e220ba0ffc67903fe091a3b2c5ab1eed1d8620592ae8ebf1dbc7094759808a0532167ca450f8e0b3a19dc6c105a20cea397d03f13890eb61e583d113c90b3e16787c314890b3e51e8a2d148a1d7c523912f059e0eb42068a18859f1ec4277872f059e1d621d6c5d1203206fc1d6910a8ebf29148978a47145a28f43ac8a0b078a348444f87d310121a5416c88a7143208ec27786f50cc6020c137833d03de0d6c12182a9048d1d663de8a488e9b1d347fe47538d8210a23a6d2a104291bb62ea86ec816f16ac34a8391016e12fa39bc40704320ddc01c92a687470e8c12b8d9e8e673eec2448ed284b30c6c12c40f793ce28bc07b8a1e8e5f1b04525472585a21b3450a47218d822862116c61d04591c662eb84111c4e450a28cc66b042e0cd2276c7bf0d6910ee92a8f0523bd074639081c789da071c0ee87190baa07442ec850101f6291c0f0808303b21a6451689e900aa182c52086b514923c4c24b84190a323d120e8c0fb1415072e34c8c6c838f071c0e589f8838f07440e58a2d0876072c10981c68e47010c12041df957e1a6c59641d58432090a0e5c1df0396075205cc00501710756578843b042607540e58a5a8877445c3d9843b0e43077451e4715839e07744fb443b887613ae0ee8a1888771c6488b84eb03ba10ec190809f1496182c07d8715090222b440680210722283a38aca53114e283221dc1dd1496170c0ee871901f61c5421d870f8bb22942275c1dd14961c640ee85c301f61c3c4f6843b89d610ea38cc7c5222d1c560e789f08e1f07644f141c7838e27a2265c69909951c2e0518b168e13100c1c483b28e0b2cb42608abe89b31a5434c8ac0810302040418a6684e30b5c138447388e6136237fc3e10dfd1c0e1c6818e88570b9c2154021859600821fac3ff07e91b961f786e4866b094419a40e98b2603a20b6c62f02d909863c08260867b0f0c19e409b832e026a380c3ed07e20fbc56940f381e62f7a376c031037d08561e182148cc300c40de44d996960b2416b8ba889571b0462a425b8956096a239c2d9059a0b4c59b437b9f963f5c2398fbe8173094405c42e38dda0b8a18fc72109b10bee3af8660844721d43ee82848173088c17d80b90779080e16e831f0446080a17dc2fb044a0dea171c78705c51bfe88381f08dfb1e2435584228df7063c1db849e8df348742a6406180c209122cac5950dd9066e0cd87f88d0f1a1c35746f78ede127a377d0bf24b119a628486688ddb164c39183bc80f3094c03c46e98926121c75d46d78dae2bc2373c5090a9a019c8bc46e587e20fac57646e18c420902217c4f5085d1b761668a748db3142492e46d781462e8236ac5510a9a05043f246938ebe1a4a231c13d0baa118a278c4f109ea31e2369c02f0a65109e0cd916687c70f8c39b84268d0b1a14044801480530a24143804300511b4602f90728d7f354c92581c2826f050409b86be8d9b0b3416c8a1a8d9701dc25646c5848647e424f46c383f60b9c7f546bf83e2412a354c75f0d510bd617a917b05351ade2c091f68d571aac351801c8d0b1a1400a462d870618b2195c7690ee20caa1fbc3f107f60fda341c0850d051ace852849e8cef19cc33b801c8d531d5c3b486808d4f143c2a846a18012166a34fc3cb0f251a4e28480d5085a111c97e468580524282341c08b006119ae12882db0cd519c624d86a90d4210b4338801c8d030f5424d467d86ee08f2338c50f0e4919ae1f0886483ef05040fb41f1810a07c2334c3e10b0214441518fe50116046a333cc4b188a15ec5ed428384a20b6c141465d8756429c014462b8baa10347fd81bf028e01b230dc8990af6313a18cc1411dc503ee18c80fb0bff07641cec1cf14b503ee18c839d01f6084c929439d81f611d41ce45e9802a3d243b885fe83ef04dc00a410f826e03e40c540fb873a0c640ee81cf03ee03ec4f98fe9039e07744fb85d90f661efc5018a010ad63bc207dc10f01f5136601483bc83ef073c0ee831913f20e743df839d0f8a15243d981cf1fd20c640fb8b0b158e2c245868ad70bd22c0a0fbc319073a1ecc3e281cf162e073c5648b150ad62c6207dc10501f646fc0428015028207da1cec1cf03c22bc418cc1990baa493c31583e11fd20c6420682511ff606fc05285570062022c08781a70546010c2c2828305160ef416f839d24010c660ee861b06321f9c3d98a4a8633077430d862b0b86175420181bf028e429c19087e70c163fa41f081990f8a292432e810f0052390482b93090b0a0ef418c91090d2228648a384d9148d19763f38fe90cba288c514856b142519763f38a190baa01543f38fe90cba28fc2b58a4c8cbb1f9c2bd88971fe6160e2408a4680f3021403c858305450dfe1af837e8c37186c88b420f8c8648b409e8553041e454c0318581002a01bc151464d80c60052322c1d90c6707744f4462ba506440c30dc13d25a5183e0ec8a848c1b076426ec1e11509038e0719201093617d426e4609897617f63df82628bd7087412045db8032003408d451f81763aba25dc6450f7a) (ReplayFast.packedGroup 6 0x58e22085b71a3a0e5429740ffa16a1bda003c1d901c61d040038a7101fe100c3df838b1c322a8409784b5115222b444c880d04220a5c858872702c6032a14bc2970b321a7c5364297852e2a7a108c09f079d058e2db85d91ff616242978163088e4ab434490a081ff11cc54283c10c8a0df207ec5bb01fa062a003c5d901c60b541c5812f081a1efc3a085b7055a06340c781390266032c036875309523fec2c48163240603fc10884db0a0619fc003421185c208420b1c2ad25fa186422084d309e2058c198830d1e5a02ec75943319db202ec79942d581c60cc4156849b0e720f9c2d984bf081a066409980cb00da1c7416a45b381c6042c381449b81c610bc24d84bf8b7603f40c4449b81c610bc206874105e20484099806d1ff6162497e844109361e441be449b86ba157c541442f8216112429a425587821912071c0e304aa1ecc25f42558c4e038a104c0eb0411038e2d9842f0936038c2e186370f8a2eec1fd8b6b19220954658463781c612fa2e1ccd116ee328c4538bc6885f10bc0718637097d16ce07187bf097f0784627449b81c610bc075831d0c120ab404b8ca1196a126c5fb83cb058e078425f8c4f0f8a309425a88a911321e5494b8c9e897f03ac3188c448937038c21782ad1966025e075809681c7038c24d87db097e1564304842f245a48a41cf8d930b02493c3f383f70166170c8a987450f4622a444c857b03c2315a25fc42f09360bbc91684be858f04ec1bc82c70206061a155c379258503ae96480eb026616cc06540eb881a16ec0df80f90556162407540e3885e126c0f084bf0fce48b418e8c4d16aa2eb417788a718e1025e20681990f0a477c92a904b018a0f9404b8257077a1eec071449b885e16f425f922d24520c74959839f035a0c561c9838d24150b1e2bb813b0c8d085612482c707820d743cb8215062a20ac393905b201e126a2ffc315172510be21781d903c217fc54247db863a12fa3a0c2ad14f519161ae877e8c4f0d9c25fc559097e12ea2ffc7e7097f15642fe448183c229e21e7ca9d0042299a189c48114e10ab618991170c2e0c4c1808a5901660f3c3a0810905590f3e189830114b202cc206922909761564217437d83b20784546431386260df41e983cf0c02182469c81dd097d0f3e189864486fb449c189c3d306020c4c82380b286270c4c0e783010bfe04148e1930900f61ecc3e2837d09d61f6c5848575156d0df610985fe80370f3c00d431386fa189c3df83128fdf076453647058452213a2d2c705161116662d185a514d90c6e02f91da85ab3fec12b9110800f001c12342ad881a3c742cc82d4850319fc829877d0d621152089c5bd044e044a12cc25906360a0415641f383e60ef23efc21d0cea09123eec73f0e6a1da43ee41f3876207ca3eec0bf1aa5084610891dc8ecf019c129475384ae42820e3c1c70166073c0ee90bb1a7215644fd46b18bea17c43b346898d121ac22d0c67f048d12fe2ac8a4083a3168c54f41c7838e02cc0e78b10838f1d4c27580b303a21f140e780fb038e1ecc0ec87dc838f03ec25781c70b420b048df807b0f661f6c5968b3109b212fa3eeca5714c629841fd82548fb7229c55f856b158507460e7875309d602cc0e880fb0f661f6c55b8b0d0f7e1f14585858f16111f6e8e187d983b2296a3e5c7cb16311f460d2818c83a31d4c27580b30f8a07443df85d901f627ac3e88a510fb2416403d85748fb307744f8457584920b2c2ba82008fa3077450047cb8d822c523a9c1e10ea5188e311877c8ea702cc0e78af08e331a5c1e787528c1f1b040f644eb8166073c56440b383c202cc2758b8917421ccc0ec8a708ac34acc2b044eb816613aa18fc1990c860f841558577214e460432e831f034e0ef46a992010f5e4712059c60f0e32078405984a517b91c6630787cb01661f4438c81d914f51c663df85d907ae18dc35a801f0fb215fc6c987190a023cc405d8ed48fb3100c2ec87190a0239043ebcf13018e3b523e8c7c50f9702cc3d4c1e117b91d5678285db20a91c6627a8bfc8c1f02cc1b442538872456c6a940b384a61ecc059825303c2175c2088e4f0c1d02ce05987b304a5158603a8014885f076454b40b384a6175c20881992286464c8538719256602cc0aa916d07ba440a059c1d10166440a12ac2cb04a9094e21781e103b2158439987e706fa4024129473386fa189e082818e8ac3185c542442f83b2078421787bf0ac110be2b081dd13ce28d42df92f10f761a442178a328ac344540ee856113d21f143138a3d149215ac52346279fd229245058a470b1f1a5c217456187a617644f78d390ac2163c300c5fb03a112062408a9c8bf716f485c8419035909762cb825c8ac315842ac8a4e86d3077451242558b861b0434c918484a72a642ac8a968463094c8504209a32604cc8a183670bae1e1c0cc85bd0bca08c403b859b0a2617ec30087550f5e189a01cc3db070a066420482f306d2082412a803886ab04148df808b010a032c0c3431383b22a7a182c2f1078e20ac182880f06250a862db82a0860b1e04414882b103e22648f24303a35217c4824426d826a0d52130c2490d2e1e04136830304c21ea2136c781100a0c148e3826c81d70e84075430b81aa0c2a0b9c73302e605f474847339d6a05c47a146e98f961ba439947cb890612342478ebc8f73)) (q (ReplayFast.packedGroup 6 0x73c3dd8c68839f3fa423982ed0f3a02bc05883130dae3ca206ec0dd0f76315a06ec0fb01ba1ef462b40dd800e171c3c18af518d231245d38c6703260ff47f191df039e0b442778c5b01da22a44578e6b0a0e169c06e87e10d2212c425c41cf800e473463341c7998a13cc63e40fd815e02c41a28f2881f703ec07e87bf01f505560038cc281fb1ecc66340fb98b21ec407bcc53000f078400340b3870a07ec173867b048d001e0ec80070c6602cc1098224816708941e780070f8a077407b80b307960bf420181c701f63fa482c85bd063e181c03d858901fa28643c682630b46160c45488990f261c9c2af852f0882281c2c78a3a81fb055450e8a550aea284207dc2ad1432291c05b8a3c81ef0774387878d225203dc7f48715016e05540e78a0281e72d3462e84571745001e07e800705aa0e72003c0fd079e1e3400380fb04c641bc7f4837501e602cc2ac83ef19221e3400380fb04c61f141b488a911324a5c658436986d232c425a80b717290fbe09d837103190dd607e837501fa0f3c0e780071fd241bc3c680fb04c60fbc2ac8b0287df073c003906f02aa0fbc58f8acb0ad61f1458e43ef8f1a001c07d855904c50f9e20681bb037e029405385890afe1b4a07ec3cf150a001c837878d01f603f413143cf879e2a7c1f381dd14910f9e003906f01f618242ac8cb2879f1efc112ca8503ba28b4003906f01f6182407ec559189d03ce2e2800681730de409d864b01f901461698b84809b09442038611009a0b7c12884070c2203cc11280b900a20a121bac475000d06161ae818485fb1f9c17e436982aa32d218fc4030b7a0f5c82c90b90fe21d5216ac4a5000d0ab60aa8a4a81e303c4542420787c207c48184155863e1e1c1b482ad05aa06642eb84110166464c8a181c11ca61d4403680fb02aa0e143ee820685ab0da43d981e10bb22a2415680fb09760f6c1ba82d486d3078418f87b307ce0f3c1b4800703ba287a1b4c31f016617141b443cf863e1ecc1e743e783b212021e7c1e1039e2b5218fc1e103b21ecc18f8a84872b1c2c568437d85a60b6455f43758356494a18fc1e10f660c7c07d800722290c7e3d98375063e44521bac7b30976494c003906f05ab156416a431f8822175c1808787000e171418f435785b20b4c5ba421f85b20b4c506413f86ea09b40f8813f043d0a861f782a081ef001c07b81cf13e227fc2ba88a700f6416438a40f7839e2802079c2df208103c607b80f101e50d46841830700c606ea078c0f101ea2a1a108c21123a50d3644c87eb07a24a8c0d0869100f6473a1a2c4ab18b10cc61fb8bad07e6305a189c4ab17410a4e1fd878305250c365718421161d0c2e34a835d1eed0c0e1b68570852b1b7c39241858b520a52088c11103090bfe17f90d284cb0f0413241139a72044a17ec3d70c0109762fa873684630f5c2fd422d89d62e320e3c301038d0886044823081c7133c1a84037806e08b2003c1cf000d02d68018014800f001c07180b50a921f620e8c89904b902d60e780b5039e088418181cf000e2c5418581d1000e038c3d9859f09ea0b5c00d81c30426038a0e8c2fd03a10c2e0e780070fb10c0e3e280e285ff073c98042fd8f7e038a02dc2ff00b50be63e8818e85ab073c57941cb8d36072a15ac1070a12084444642ab83ee4b4a150c3ed15a109961f592f684bb2cfc2bd8b6a84af134c29840e3839e07840714221800e2c3a0e8c007162d070e3e58ac8826b04d417c41638d761d82071c00715e102d60038ab8805f0de496d840704da0052003c0070f66001c20885d701c600bc233860c805f001c071802f020e052c8e98041016900be00387af01c6001c21281630bb214040e180e3055a0aac1f380070c12074405380a5005e10443c38199031e492486a844508860ad400a82fd017d02d629a8769016a354a0e8c55f25d5070e8a1800682c7001c3d980e3000e175c20881c3084a058a0e1d1d301d639020b1c0e3000e0aac0e181630f5e139c278844109460d143b5848b1a51058e0e182ab000e1ebc071800702c6354c273841109e20c0c70c8d5682c7354c20885d704ca02d40b184f08387074400381c3055a0aac1f3919308221e1c0cc834d1c5d074600381c308720aac3d782ad07ce001c20885d70f0e038c2ec91930b6e066409c8133069a07448d183bd0b22095c01780cb089214d43b591dd25ae136a0e1c2ab000e182407182ad0bb20b543d78d5307ce10443c3819906060bb423991c504ba0c340e182a12566408c17f913b06f20d5c9568221094e0c2a186c13b24ad09761de825d0d1a4ab216ac0071aa6038c05a842f02950aae3d6800685431afc2818f8f1f2e15047a741d18b6e166c25482a0800f001c0e887e70bf907460718007097606a43064007800e074415680e30a921ea408382ab03c2303c083818902420bc43c8835b031d0a5e08387028423041c2dc91510a621cf46af41d1800e038c2a481e118b1001e30687c501c617640038fe30a921f22003c1d9153a001c30687bf0716074453e8201827606320e8caa10e8212d4454889903a2299494b87ee83a322641008a9e800f038c2f281d9000d04be16b860e800f13741c587bf01c6001c15685d9025e084453e813b0aee491407e858b22764ab43488aa103a2299c1e38a9f0f2a225c7f98312842302cc53b813b01f9) (ReplayFast.packedGroup 6 0x15fc2ce807b159e15dc39983551eca2e645d38b3517a21d3c6bf83c50d36171c96e87a280f7001c69c8bc5202216748e18bb9237e01ec1608bcf039a2e9c3d987c517a22f3434a84ef01e62e6425a88a91092226425e85170f1d03ce8088585070a04141ee819705e646642aa83f506561c1205bc00b016e1ccc03e40b7816e03f40798385238646fc1aa90110afe16747b2812901ee0764393901f118d07661e282cd042607640dad0930f2504a600382c1198103ce005807c816f002c1bc812907ae1efc3d983ff087a0fbc3e280b7020a0bcc8cc832b045249fa05bc0070a922b6c6048c03180e30142d480b70e3203ca094c00b01fa15dc2bf901100f903f600392cc81e72fc45a0407d800e2fea005c00b00fa20640f580f301fa1ec43e1812b08e6073c0838ba3178e09545ca40fd81e601f400581eb103203f439687b10af6225c44e8ff31022073c07685ff171e12d45d640f380fa002c0f588190a7204a40da80f3044a1f0c23981cf020e32d412a8c2484c3327c34b869516c5089607981b50a72002c07e807d025207ac40c87c308e615ec80a889718563fcc8128c2e81e706d429c800b01fa01f409481eb0f863d2c2738225039e041c63085c701e5089603e800b036a03f40f585d11696156c112841b187908964538c42842b428c0df8209873e364a0e7c5b50ba2402c26a8fe4836b002c095807c82531ed4094407d800e2efc0038209039e0b340da800700fa330a109c007195a216c5c1420983ce002a100c007195d079e1bc820080fb1ebc03e41e1800e2dba0ecc007183e229c5a341cf800e01f43e28c5280fb03f43c6800b00fa104c3e4800707da082471c91932286048404f82cd026a405413288291016204c42687451aa61aec8a081cf071e332c8378b7e839f001c64e906f16cd058e2d5830a80fb001c07e878d001604fc3e4854907de01f40aa84b511522264152407d800e30ec615807d186104fe00387b318a504d60038c2881fb002c07e8135103207ac3de87b10f8604ac5cd8bab17a611cc12a4135800e2efc07ec00b01fa20640f587bd0f62315c1668cc704aa30b2095c65500a504a68c981330822450c3c385b50ba2065c7208d7923a601dc2cd90450c52144a07ec00701fa04a466087bb000e002c825807b23be03b492a82cd082604ac1768135010e032c09f8163036b09546144163800e2e0c10a8c3a827f0de40c64135800e0f942df8d93251e02c42808f2901863e52095c00723be03e482582cd03e2055412a9005185104a6003800b08b2330207ec00719821efc07b400b80161f0c07e41279606156c57d40fd81fa00860038b12801703f40058021024e041c09487b120de1c04559812b15a609545628379031d04ae3d8906f02562cbc55f8255114e2ba406e8b0882571ec483783cb1632095481288a911621f5422e8479026a037455a4129800e041c20983cb1c462b3c59382cd20de474c55e82ed00f6092434b91c907860c3c6b78260824f03f4564800b059a008407e81270f621c0420983cb02521174132835b02560bb405787cb0162380c794839904c22ae209ac135027e2c244538abe827f409405b88a908f22ada09acac3114e2c32095c0531fd2400c5748ae1016e2bb2094c82910563fcc44c857b163e409458e4127800e104c1e5878d0602388c58d8acf164e1cb42d482cd0f920d3c80a8ae7024e2af417682610d2e382490f8dfc824f001c3ae840b1fd204fc58382a3156215fc0b140dd820e402c1bc80dc81fb073400540ef86962c7a06fd0030725002e06f87c30015037e00587c501ed028e00380a3177d037609a81e70315002e00587c71742002c3e380dd001600841e58af70f622be42e381cf25c22bba06ec00b0f8e002c01087b101ba0bb423980a301f9037662a8fe920de17241808c590f1a02dc4e2903f0ccd028634b86951691002e003802100162bd45678b270a921ecc58d8b2b00fb15ec2e3872e8017001c01085c901ba2e9c5e689410a921ecc1c58bc517a215ec1fe8897113e1fb47f98809096a1ab48e08b990e8a1d2c3a386bd07fe10f413682c50bee2cd480285871772002c09480a10369002e34b83cb00fa141c138826f0736002c09380ef01bd037600380dd0a92314a06ec0070146172401083cb01ba03dc3d9838b03b215ec44b87ed1fe604ac0f08c3b138a30da0f0c3ff087a0b140f041d9800e076466641e1800e0fe40c98781112e228c3f68ff3101606d4090829f104a09245bf89c5170503760038021014617241e580f70f663fa406e857b112e1fb409585f7187630dc9708c1e81bb001c6658ccd25c23272010c0210f8603720eec0071981037606e80fb800e4b2a010c0fb1786037407d82a1059a07740f085c7039a2cb436087a504aa22b4575880d06f2400c0298ac1072a00820f0c0dd01f607743d88cc683bb001c0e68b2881f703ec3de812f800e2efa07dc7bd000e037407d81cd164e0b3412a8ae71fc6412c8ef8b1b01f240140f88393157a457c58340fb800e03740e687ad1655037606e87c501ba1f1c00380dd03ba3fa407d85c70f7e33545948bcf1702028c09741dd81ba1f1c00380dd01f6171c3df8cab19aa2ca45e786c105a213bc1fe80a30f4e228461c85f71bd907660038ccb025e2dca06ec0fb01ba073c0ec87c118ad076600380fb01ba)))) (q (q (q (ReplayFast.packedGroup 6 0x14c00b80190f8602fa017c00b0c1202cc32183e1005e1d6c35487c9019212cc04280de805f0e340058609016602ac017864307c2031404287c905be12cc38380ce805f00bc09b91df2096154c13980f903e2016c02740ab80161824059802f0b8a094432183e10f5a174c20784c90b2a1b542a88f4903ee02ac03c402f8c860f843b18143005e1adc04281ac81670e3405940b5800e03aa059c00b0c1202d43ad86a9016604ac3e480c924520eac91692b307c2482c0f882e7051103ae5df8bfb195e405461440df871a002c30480c583ee063205fc5e909fd02d60058609041e02ce05786430016182403c82aa815709441f0800b0c12065c20787af0992437c87d90850d9e4aac15b820725720a6c35785bd05c501a60038e0480b705040318552809f16fc1f1801908c201a402d8269009e19c202dc5bf07c61eec3c283e1032e406c340805b0eee1dd41578244809f1cc43cc8d430039002e30b800a803f02cc3e4400b803e1f1c02780ab003e002c0e68ad901ba040c38140ab97ba013e00f87c7003e1f0c0274097839a2c5a028c5b5020e095c8e9404f803e02ac02791d30b6a041c0288777031d01462a185350b12134c2f1404f803e02ac7f4800b01d61ef402787b100a2025c07e80b4812f007c3d8804f0f7a002c05580eb1fd2014462b8c0f096a186c454405198b21b9404b8c2f017e0b6402840bf86ba073407740ab871a02aa05ac1cd15c502ae00f87bd009e14e405580bf0a3a03cc06280b5078203fc07e8c2b15fa07342798ab5024e037c57240ff81fa073457540fd839a0df412a40b5816a02dc44b8ff3096a30342ad8c1081e7041c8e9922301f9031600f80bf01561ef43d880c501e503f6805818b022e0562062c00b031e040c06e80c481e731046388c6118de2d5462684f30796037e219808306c902fe00f800b009e14e414b80be81bb17442b240c5839a2c6205fc7030cfe040c07c818d017e0564036823a817f019403386c4816f02dc33340ab803e014c0c6806500be048483780ab0b6a0f847f280ed0016094410687bd009e1ec416d824505720c6c33183e90d7602fc06284e70bc617040e387a51156205c9408c2b09e6073456f40c5818a171c3d288ab115a205c3e9928104f230aa062c097018a30ac0c28cce818b0f0416c8f61039a049a05fc01f20de1ef43d88c590b8e1e9445488990cce02d405bc57b252e317205acc3f0ab6317a055c01f00a60634005806505b649e204bc1cd1661013e14b801f001614e402792c91fd20de42da819724de400c0628015066612a41d080fc809f007c05a85dd012e1ef41bc800b080e20643d885b50a720864801805321061ad41d180bf058a037405b8d9301560ac41d0825b06a6097402787690ede18d205bc5c705861aec05b83f10f4a22a444c8afd039a169427988a109b2049a05bc0b718ae0f2c57884290b5216ac62240dd846e096457e40bf8b6a0e8c10c8407068e0aec38f88a5041608f205ac01f06f2002c05a80bf06660e8406f40bf803e16d40058379016a0e8c40c8539244643ec05f40b7816e09842bd88971fe6470457b84d915dd02de6368b530d32312a05ac05318ea190c04280190169025e00f800b012e037483781ab0742037c27f82110b12403204bc379003e16d40058539032e02dc04b900b0666040c07c83a10c06005407984a901fb101c10c83530ede411412184b725a903ce00f809706660e8405b87bd06f2002c20387b10a72086432980df06a60c1c2ee876f0486498c12c81ef058a323c5af8db118e5037e1bc84070432413432983530c3203fa04bc3790016025c062d26f01bd025e00f80b70f7a20643d885b500160e8c91190fb080e08641a382c3058a1aec66383cb1632073404b40bf86f2101c10c867f0586456c36240b7a00a014a04bcc6f1562313200fc007003e2fea03dc00707962d1c5b98b830e5a16a40da401f801618c400380c501ee007c1e5800b012e01ec0758465016e2b9c55e835d05a61dfc3d78b2a80f7001c05f87af00f6307c6568b6705a6095203dc007079616ac03d8b47170606d4396829716e502fe00383cb0b8a1ebc0e68b2b15ce2c1c2d581b520de4af204bc0070f1a002c14787c901e603ac6e180fd039a242c593837d15ce2af4178835d04ca1a5c1a58097105220b41358b1b0e4e1cac39488130fa60934083853522a2347422385890a162bfc05f84f321661bc427287450c7221341a085ef025a3dca07ecfe901e7001c00580f30b8a03f464a807b800e4aa403d40fd800e1e346f683cb16fe2d1c5b382d906ba0fac3b240f3800e0f2c6e181cd164e2b9c58382d902c5031600582c701f9025e1e58417069e15e4182407b85a61a6c041833d0981007e0038cc101ee007c005807b018a025c3dd8007039a0df412a8ae6818b001c03d80f7003e002c2e287bb016e2c9c57382d904a902de0e680f680f7001c00580c52599007e0ee87ad02a9002e005807b24122e2403d87c7016e01ec904800b01e6171c09487c302563d2c23984e703b2007c2f28bfd0b8e27142f388a90d2e074200fc3fb0f1a007c7358b43114e2fca0ecc3fb16722f8c34b8e6a825301ec904800b0252073456c4129a4122f72079c07b0f6248240058c00816f01ec904800b0f7a2ffa03dc007001602dc11683850582470c8088bcf1772) (ReplayFast.packedGroup 6 0x59203ec1250aba080469c807c81170b8438440718f8a07ac04b81eb01163fa40f081eb00e2464c0aa82d700e242c420181bf014e464c0f580070b82027c0f6812e814f01c48588403037e15fc82b806f01b200f41eb806d014e0a9c413408b80e242c420181bf0afe415c03780d9007a0f5c6c9808b00da0944053408b83d6100c0df83d7216215fc6c990572566022a038c3d7080618240058149032e039c81c858d0afe415c85c803d01a201c41de8195083e05140f8858705d613b40a281490b0e07ac304800b01ce0f5c81c857f20ae07c42c690b9007a0344038819708060ef40ca841f05d6030c3df816c8187052407381450b0e07ac3e28609001606140bf85011d0a030c76a40e786e61f142fb81eb0c1205140a485870aae039c35a816d001606140d581811f51039e0a481450b0e07ac3e28500814f100c1eb8197014e40e40df80e7029a0ef42c290b8814f100c1eb857f0b1a066c85c408b81220214201808b0dda1824005818507ae065c0f890a70b1a175c28081ab02fa071c20e81d104a2029c10181f30b75074605880071f2a034c76b41c79b7602c40038faa82fb0d6c0be8dbb0162001c76b41aba24a025a0d4c16d0d6a3e4a0c9c1eb0191001e003928e830f001c3cf4185800e0b3a0b6c0071bd905ae0038b3482c7001c66a4159800e32520abc0070ae5052e0038bd68287001c61d4137800e316a096c007199904ae0038c808253001c6244127800e319a087c007168104360038a268213001c6044107800e28aa081c007168d03fe0038b8081fb001c55e40fb800e2d9a07cc00716fd03ce0038a9081df001c5d340ed800e2912075c007190d037e0038cac818b001c66b4095800e2e0a030c007191101360038bb0807f001c5ad400380064a9416d803f01be0e8410c8407009a031414382390ede0d4a026c2db04320ddc122403f85b6000c95284070bda1b243d086a52569000e001851906ee0b6c19a90fb00be01843b783a480070b6c10c800304fe19f2001c33500de0b6c12880eb00060a1401f809480071a443528003009903ae16d92a5066a0864128824f253243fc0f481fd0dc21f8a06fc251229a40c2064c5b52022006a062c6210fc502fe3c4878b003902ae00380b700f24b3c07b4039800e2a040eb8c12803f01e405b8a89017e0f6c0fd83810072043400f9143232610442eb87ad0f5e04e409980ab0192037c06280eb0212052c44891090ebe090c8d387aa81d7175c20891430f0e06641ed81fb0e4e1f7439a87750ed222446bc91090a2608fc3d580770d22166c16286bb0b3a1bc47fa878e81bf41342d082a9112103260038aac818b001c90c40ab800e2aaa00fc00703f6043403c80b7151200e40cc80bf09760f6c1c080c10b8e007c16282db05ce0fdc3e4873b08a604249778dff05ee4a3c0588501026a1e94140874f115a0d4422787d3018a43fc145869107aa19d405580070de20dec64240c587021d7c0b5401f80f202dc544819907b607ec1c0801f0e7615f49778dff05ee0f5433a8cfc803f01e400f40c1800e2abc0eb8c6a80f31f1423a9065080a4bec25282e5016e030417f82d100f21b0405780c9018a147c79440c9800e02dc25284750182419420280790d821efc168838705ca091493c866315fa063c27980ed06761bcc52f8b2910fe16b41a640c58cb241d40328ee280f3001c59581c5155d013e02780788183001c53940bf87b602fc1d4846b070207ec97783ab016e2a24916836701821cec3e440c185ce1b0c7389026817f02dc8329229151102de00c800b0702041430491bf0c8602140fb8186812f001c65f4051800e2a6a00dc01900a22d2c05980df00ae014400d8af080af002c304922d027a48a418e92b3073e025c199401b8166002c30480df0b9a106c17a805101822f7462b8c0f05e2016c3d887c30b9a106c2de915509ce31642e583fd0f020f1c0c992c9095e065c627897d187a31542d4872d0af60b5c34b88971d42006c7f9881f0c72199435e86ad04961d241c680571042031428284a9096d016e083805a8167002c30480c901be17342da9155016602fc15a40b38016182406f85b522aa006405987c30f62032402884e709fe2f745788c5918ae02dc44b889f1fe61f4c35691c10c82313c6218b4b000e11b40ad80830d36125c62a843505ae1bd433690ab10e1037e003805118a5032602880c18f7a03da059c00b0c1248b4104922880a3002c30480b30b6a0064028922d027a48a418e92b3073e0ccc6c98097882a0e4a028c0190016182405985cd0b6a1ef43e191550f62030420d82f500a207341be81cd0dca025c1868ad880a3142402840c18032002c30480b30b9a16d43de81570f86455427387b109fe02fc0e68ad915720df458b8b1907e22c5458080c103863d82060cb15161e2c041a58d2f1b620d6c1ae866303de075457140bf8032002c30481971cb606ac8e988e7088a0e9c85b816c816b0d9c07d40b38032002c30480fb063a014c0d4924f016602d40ee40b38032002c30480b3245a03ea059d1df01f2412c0058609062a0bba055c4e9224a32a203cceb101763caa02dd2c9031219bc04381f680a7001c5a7402f800e31da00cc00b0c1200641c5810f08ea00ba027c0d301823a22017c6150fce0c6400a80af00f1006600586091fd2190c01785b522aa)) (q (ReplayFast.packedGroup 6 0x3ba03dc09700fa0b5c0b5404383c6010c04b82d901ee1ecc02181e3012e0b6407b807905ae0b147e9810f208e0e8495b810305e206c407e83d920f603fc1e487e70c12025403d84b5036a03e4454830f0fd6024e06681a08087078c2068199058a174411d80dd2452010c12884a503fa024c25d838d03fe16843ef82f9019e0a1c27f86a3098a16c405480d3019a08920f1c1e3063a1f1425d800b01ee0b4c0eb80ab14cd078e06e842b0087037418e860903c61744109841b210608ec06680d3058a0e340c7822500861dbc12342299da205e4762422585f239ec29d8e8284271f0c06e819301320b141c680cf031e13fc02185a08423131c256420f841e3aa40f48f8e841f07640f68ea684170e340c2420982fe0612103c5cd2131055e28b886110aa055a101c059067e4232100c721148d00860e4802083ef16bc94d41c5839a071454241f395e2075c52d415788da055a017c489005d07be243802e83db123c01741eb8ac600ba0f4c47f005d077e23e802e83b311dc017417988e200ba0b8c493005d0576246802e8287050c0ae4093a0fe024a0a6c007004104fe209801a82530e34826411382b64a7207acb9d066102fe3de801e815302fc05440eb8c4a1982011c7b1004502d6241802e80471ecc05a813f0226174c3ad85090a9a1b9c21280230fca03ac3bb919f03a103ae07a8113084a04fc36c80eb0ba61d6c284854d0dce008c3f2865703321ebc04b8787025205e483480d50eea4494280868b1f4e3d047d685210c760a347d041298a12153432b86e702520354295925a825327543f24113827e044c3d7841100461ecc9149143232604a40b8814d03a3076c0c241718f6605c20a6c14709ae089c7f4839300623fc43378043019e140c93c877b0481044e3d980b593ea02d409f40eb822603aa082cfe9030903d63d887b301ea05c468a85bd01ee07340ed8185029a008207ac7b10f66174c0b8810513ea104407a80f6838f1cfc31141a7a2f2142437c419b8ad200ba0cac4a3076e1d320c1c7570d4d05ce2d88287262213820aecf550a7e3f420a4c6dd151505160ed8126814f127c06084f7076d01c60538070813f185c0b18099003e1f1404f412b843e28ca062c15d02de031208ac17f02d23a6a086c677048d041e37484a3005d03ee002887508b6130c84c4093a3e6475c15c40119ff606fc1cb8011034a0c9a008cd5b0022024a075c10706ba0432060c4a1029200ba03ac06722b5018612c802e803f007c3df9118807343042b0401f87be1e14075801f06da10246a39245027601d486081730159007e075801f0072035c7e940398582058a00fc0610f1a03ec36f860905820a3c16887bf00721eb406086c10e9e007c2b383850ede0a3c74b401f803e0bb2075c2c101bd018616080df070a414202bc0770c9900fe14780a2805f00bc61e803f146e015c0e98a8e809b4a6408a403f8f7e1f140758afd0f8e015c54787e7009a306404b803f02560f3444b8ff3096a1ecc030403f80f200fa075c7c701d5013617a87c700f200fc02b8a8f02561efc3e287b301d6025c03083cd112e3fcc812804d01ae3f141d092b715f9015e02b800715f9015e61e802f832a2bf4017819b2026118c0a284ff00ae060a0cdd013082612ec0058182832b1f0c017418383ae2a3a0bec51b006d05ee228930f089d04a68c9805f2285028e051802081e704a40eb80f281f7025c041c7bb03b90206040808301f503f607e800714cd05e628485d30eb60a643be854d099a14d20b9c3b1225905c608f83671511058e07b815983ae01420a6c00b0c0a12ea041c08300fe03ca0a5c54b090a0114971411386c20d8c0a540f583b6047c0898184805316a407a802882930524247848d08ee3b220a4c7b9092611fc7e341458b02137a0a1c53b0a7a3d62096c39f1fcd049e18983451759046e28485110235048609081270f7e058a090c7c70f7a31b2089d0a70225042634a8b6081f306d43c8872702420f9a073c5ad096a06d445487270fd6124419640df80a203660e2802081af0b843e3812e81a317c48ca40c5818a060c0bd8e8c818b3a540bc8f388187299434b8a94814f136455b8697161501c60ef8b0880ab29ac2658a9280530d7c178872d0d71001e3d981eb00e2100c00385d500521f9c118818500aa182c9278143018a04b41bf8fef021101c600382310052100c2ea860b03d601c414780a70f6e05b435a8e410115029e06f8095114e031203ec2d1059203e2038c071000e07ac118860b00521f9c0c281550f6e05b435a850103563d140b88ed480e3001c0f582310c160c8403e807100521f9c0c284030baa429c927841901ae027c3db814302120dfc062409f82da1ad40454029800e1f9c11881850c1607ac0148709083a0bac0b686b502e61064045c50103561f5a03ec0a5025d01c600385d500aa07ac1004029800e100c2ea81bf028e429c11881eb07ae1a0c0d38071019e00a4383850080e301c40f582dd025d01c614780070642027c20185d5037e015430582310fce07ac1eb8197204635e4720815903ba01d40d381ad07223c142c28097062e107c17488a703c1001e0f58609001603b4003860900e207ac03e8134800f18240058071000e356c045840303d635e42eb8154800f1c24304800b03d603b4045919303d6107417580b1000e) (ReplayFast.packedGroup 6 0x344a02ec1f100f5014600385cd20e602fa001c0070f86001c63a800300ba01ac00380190122061410d81f1041a08640a9821d07c216d401c822b04661db46f380510d1e0404067405d800e01ac001821d0f7a086c16d866b07c209443ab805d010602bc81892b90d561a1a057c0070cd6000c10d806b00ba020c10c801907c208342da81511bce08ac90680070032024401c818480bb087416d84230dfa01740028771048d020e00385cd00320f842da81970b36109c08d81f1035d01ae035807b000e1734001821b043200641f0820d0b6a07c4288920d0aa101ae00380af041a000c10c801902a6086c16d910507c209447f48185018a034c035867f1ee2020a069c223076e2752057c00304360f8411582330506379c37f868f00d747cc0304003800e0f842da8fe5000e16d403585cf00324414001820d1fd2455404b818480d7001c00c910500060b6c1f0820d0b6a02bc33f84f7048206143d88005035a021406993111136148c24a806b0da24bfc04b406b800e006410685b5032e01ac15e81531d3a0362069c0070032441400182db0cfe09041f085b5035a00143d88185041a065c06980d7057a3a7404b80d98b9a166a06bcdab21f5034e0038019030a19a404bc097097502fe08d8550815f3fa4051c08b09fd027e00380190209025e0ed81c915ba2be40928ad4812b1ec4003408b8f86001a043c7bd000d020e2a981eb0975000e00387bd0005018624f80608073060401c407b98ea001a028c05108d20182028d067093d00e60bf93028043008404f8f888043027c0178ea68037003485e400780361f14003401f82e23e42003c02101da007c003807b0072014203dc03f087900e6003803901b1001e00f87bf003e1ecc0aa800700a2007c04381dd00f6020c06f4087812a007a03dc097079a225c83c8134800f01ec00f8097007e001c3d9838b0766100405780a30162061c79440838fce098a00fc0f70042104c00f87c903621e74055800b02b1007e01080ed003e04fc0ac40218042076c0e9818900a101e605886b500e2070c7324069830233fa01fc7c705d61074172807900d215243df83d7000e0634043803e80073fa4001407981da07240a6403f810601e403d81ab02da1ad40d4841d011600fc17c8f308107020c280403f807e035a043d05922ee1fc404380e11e0a00540a0800a817307b40ec80b51d7102a60548e4b02e23422054c1ed02ba343203fc61303e900669048018807300e436c80a90172002c02881d701ee1efc03c87c503ba025c097807f03c102a605f805101a6074c05440d382c602fe0c880ec807310240d9803901a6047c09b87c9017e10ec8ef904b24aa06ec2ed821720a904de927860901a600e43ce80ab03b6157409b411f81a600e408f40d38072493c0058162807310240cc800700a2074c054857706e249142c680d305e60dac1e983f5060611ac01c40d3800e01440e980a9248a0dc409d818b051e035c069418ba0464acc08e818a83671f1407b8159000e006e0b1801b223106c601187c88343149483141478b6a0ebc1d381b91fc902362da85d1042900462da85d1011a0e4c263832501c2051c2b680108327130c02285291cf106460ed8189800e03da0b5cfa3005e3ad2050c1cd0141013e0959207009d052603b806f09c500ee01d843e825704ac76181791d9d04ae0f4802f1f7104863248202821f06cc587410982123aec0f48fb0821300bc0bc8ec6820746e436340ff805e3a1207ec5e104cd03be0778c990d322dc2061c6610a52005e2f880c3002e420207ccfb703d23b0207ac0f503be05c476540f59dba07a47e640f381e63afc0f78edc81e700bc0b88fc081df1a5c08440e781ce3b2c0bc8ebe81cf00bc0f48fb4818717cc22384ac80ab015453386990185028662b80a116a21a5c0e58c9681a70dbc10c89fd0ede0912066c767086e094a054c7c701d901fe03f80a8816f130c29440ab8156292a059c2950d9a28ca055c7b101d902a612482cb0c79027e0f481791d49020e27e808189f602ac27c87c501ee027c04080990152020c38387131e1203cc0eb869b14cd027e27d87c501ee02ac27d84f90f8a074404f80b281571f1427d80ab016e4462055c4fb023e13ec05540a989f213ec066807b030a07240a680a8819f143429940cd89f61f1403d811e8153444c0c240938256087c16b8a0480f7024c03d809705ae025603c81e081271f1403dc04300f5002e005860880fb01cc108407b9512006e05b801b00d3470c04f4053838a07ca021c0430f86014a021c04300d2014c0c9807d09761ec403d407d8ba20664914813d245a408c95983af20a20e0402b811d0311015e2d785091cde015c2cd407b808601a402981930152010c03480930702014c40c8193012a01f416881210f1a033403d407d8086014c0c98069012a024c1c0847303f6206406780cd00f9033e3de80528127014c0348043032602a402987bd103201a402180f5032602540c880cf175230546368bfd18de0bc425a87810b5a0f442e3874f052622a445581b50fd21f3c40b829106820c3c04940cf808601a41688ba081530b640eb8148812b2a2c1688a6e80f711cc0fd807d05a23054636807b18dd01f65c78bab175a01ee1e880e680d31f1c029c04300a601ec03c806880a71f1402180ab00a501a6034809705a2))) (q (q (ReplayFast.packedGroup 6 0x2ee05882b1015d02e605c8107031a019c7b840b5871a19fc38180c1032a0632038c039225d01ae0ed80f080cb051410080aa80b3442c516404f83a6076c542404b83b6313a020c2a9015d00ee0de81bf081a408a01bc041008a01fa019c2ed08e600ca015c02b02e200bc715402b9a1a07bc680402780ca2a92004c02b03d200ac004802703da3f22015c009004e3b2c0ec8ed4804f002407a800901ce002401381e92442031c787402780123b2c07380f5004e1de43b98ee101b600ac38b845b1cf23a7c022817d1d2100ae06d80bf00d5009e75a81810012039c07a802b2442344c09180271cfe3a4403f819e8057002407380f51a26048c0c78027808e00460c980ea8013002421880f30012004405a802f1da90046328870d0ede036c00484ff19ca487401b80010246040425780870eea0cbc07f804d2112012c034917b004e08dc05d80111d31009e04080ff0862013c0178517021e3a62008cea3067e19242188e9f0c3e004477093250a2e222482e803a8023048c3bc86ef02d60c040b7869c80130024008802b004e02f4038917b1efe00d409181ed1faa130c08180db00b20c1c304853f1ead016632481230a7201a42cd85451eae0cfc02c87ff22b221140af93251e8e1b6c7ee4071817a0024008802b02463394844800d1cf204042618070817b00447e08651243a3d4c672853922f63dec00480350056048c01b91b901b6048438b87751f8500de0348183094e19e400e4009802200ac013812300123f04328832f1e5e00dc0f68fbc806f13fc38880bd1f1900262a78069018603b4007800d210200242f8844d0a42037a015ce5d1c621894015402780223afc76e862519ca4224006802721e9004609181711d7e344c0ae8ed5006e3b8436d8e91002200d4261810322f6036c751812f0a7201a42cd854502623a62008c62f08be1144007800d0a9e0024008403782ba3b546898123006e036c2a381030cb61b1c0619081001a03b2081c0350986040a01bc15d1daa344c0918717006e00d4261917b1d4604bc29c80690b3615140928e98825f1824183853f1d3100de689812310ea3a7c2968515006e3a442a780690187030c3e64005800a0cba072c50901c9049638b81208237046c00f410584824c34123401f820a07a400f41059d4e077c75540f9825e05e407c40a9824a2a82032caa30e9e29fa019c0331f1600bc755401b9d7214ec7624017802e006c84440178212153c000850900d20194054859b002e1144330800d020904266dc844d089e17c40d180c0817302e4084412f81f200bc76641298a763b32092c6c114e1047608e80c980720322082c065020a02a400786a0823f00d40ce902c823b00e4029411b81ea1bac37181179f9e07a476f401180d21482003c011000d03f607e8006811b0234003410d88de001a082c1f7000d0406103800680af015c00340a7814e001a07bc173000d03b60bd800681bf052c00340dda01a001a06cc1cf000d035e06e80068193032400340d5841a001a069c4b7000d033e19b8006818b106c00340bf82c2001a057c23b000d0286242800681334c140034097a622001a048d155000d020e19980068103428c003407fa016001a03ccf4b000d01c68ab800680d3173400340658b5e001a02ac5d1000d01462f18006809b178400340478bbe001a01fc5b5000d00d62d88006806705c40f78ea4804f001c2e6876f034d006600a86ed00624ba2002c5f121e9000e003858d0b0a165c1dd8593096e03f4040800300663f940d6803d006a364c9118005075e40643c2878700f21f1c3c286b505da11cc0508e00800b001c1d790190b2e0eec2c9858d096e03f404080050f160ee43c487870032107411781290ee20e0c1bb818500a2025a00cc2b9057e22940134003806a00cc00c838300050066003858500663f940d6803d010a051c2cb83bb0b26163425b80fd003200d404080390b1a1dc40c2803d07060ddc01f8f0520e61b9c0a9403f8f0e02c40a2811480731f1c003403580660ebc01a803f076500d600387890f1616342c285970776164c25b80fd006619dc7f281ad000a00d400c8185048600e4070806503e100d600380350b1a16141dd85970b2603f404083af0f121e2c25b80330cee06b40028d9305da488c08b901903aa03240c2814f007100d6003858d0776165c2c980fd0f121e2c002810c806700cc1c68007006616341dd85970b2603f425b80350f121e2c33b80050b0a164c094818d009a14bc3be8443085a011a026c6fb0cbe035201ac007006616341dd85970b2603f404084b7000a1e2c3c483b50f8e19dc0c6818f01c2013403390b50efa01540e38035025101563c4800507720ebc3c2811d25a21d0c01e828b0be2419c914871f0f0a09dc0508070809b063c0c680e100c21bec0228329023900ce003804d0602165c1dd8593096e06140ba808300aa01a40b4832319de346c019877b1a1d00ce00383090c3a16341dd85970b2603f425b809119ee18fc817886f211e01fc0fc825f006602646714091800e0c242c683bb0b2e164c07e806506921dc484e8d1f0a9a1c5c24a82051a05015600385970776164c25b8208809b001c2cb83bb0b2616342c284b7030a03f4040800507721e140ba8083009a04647b5828b03a605fc02a408382fe33aa035c53b0c1101563c280550d6a) (ReplayFast.packedGroup 6 0x6640028039031e003c06280b50cfe025400186fb00c21df402286b1107e035c065800900e601dc019400f8026022c0c7818d026604e4828804302b6066401c80010062038c01a809500a20094008800f007a069406b868505d9004600980350ede037c030400f8116004c01a8051012a00040c7818d026641440cc8039001e035c06582ed023e088432e847b002e06dc3be80110cea19e400c801d04f64362007c0390976079c064815b008a042c03087750256003c00d82290a2e009c0eb801e801f031c007853b1e16008c788400f9e32008c78640098026003a003c38d0026022c00480c5000a00e40c28007005202541bb83830cfe1dc401580b100ca036407086b3022212ec0bf81291dc900ae00980c501aa0704086862b006e0182014c013001203140238184800f004c0458009018a061404e8099022900160098039000a00240628007005206f40df827d00c602b41cf806f01060e3402781848053004c0028009018a00a2003c013000a002406280070053047401c91330309001e009800500120314105801300ce001400480c5010e00e40ad81db008e00fc03c8377070619fc3bb800701aa02bc0868d9302220efc06d81db0096315c60780ef00522f72003c08b092a000c03380d9111e038484e805d00560bb43914005811600e400290b500ce001c017803b008e01e484580a30efa0d64070805d24a2090c2d0804105d9011e01c804e8077004c01c811302b600d40628051060e151406984c7009e004c0628001060e151408f8067006a014401c856f01fd00be00381c9007244c2003c0050072001c03880158192014a003c01300ce42d400a80c9013e01e40c280072116031403f877d22f64aea00ac013011606640338039002a0614828802f00ea033483385f90ce6063c3cd83b701d2041c001804d0b361b2c03e80af00670ce405481d7024d00560098039018a0c1c09e8058800b004c04580870072063402389e1033200ec0de81bf04fa127402492b300c60ebc0c28015018a12a408f802f065e4224080850f017a039400285f1006618b43a140478026022c0c68039007e014400180471fd2031405b8055225e06f413e9207006501560e491310093004c045809d01320592023c013007e01440518185093212540ed81c915e202340de827d00f602146d580ac8057004c0648197007e02842a2829d005500c600981850146414406e8109017100be009802e8043022c23982ed004100be0bb83070379002e009827d015e02940e0803500a2002c003856e8017016c005402b807e3d9a012c08b0175008e0ab802e803f00e46274019806a052200bc71b0341004e01c80690026002c02a80528027004c02a9132802701548974005a0464acc02b8004801f14a422a40098ef6002406080390116003c1c680090ef6005c25d81eb016602ac523801f0f3a1c842938012802f022c007838d00121dec01180b100ca004e08b81df02e23b32007c039071a028c00980090ef6018400180af001e2782009c08b09fe1dec00480e700c2022c26884c301ea0e341bb8013003e005c25d81eb0156291c3ce811b0dd6406c80b814301a6017c84b4017803e018426984d101ce022c03492c101f617ac1208105050e0acc909811b012600740cd844701d9004e1bb838d00121dec03084d101ea0aa415882a705b6484c00b80190896021c0098263004a437c89f8fe0804b01a4052806d0062009200cc06121ea1c7c02a80c30976021c0094017810e004c1318693017d004e04581eb0205003e02380b6801b015405b400980120e241c68177060e12ec04081eb225d0026004877b002e0244004c383071a0e2404584ff0ee21ddc0008013001a0464004800f0056164425484c704e6019c4f09275003100ae3bd8389071a1dc40008383011613fc3bb8013001a0024007811900921a44043808b09ce008c034802b13c203f42a28343037e09f452380ab07d202cc0328a49075a193a024c389071a1dc40008383011613fc3bb8013001a0024007803500d2138c047808913c200c4075400f811613fc03484d109a6130c04b80f7025a0b6c00790a713c1003e03490810be243d40078d7913c10026006838d0706022c27f87710eee0004009803506ee01a400480670a8a42042f88049098643d42cd819922c101261c1838d011613fc3b887770002004c08c838900d21dec01589e1006603f431584c7009208d408c806b01e6024c0cd835703a62a1a035c0f100d6442a004c77b07120e340438383011613fc3b887770002004c00680d102320022068c08b0622034419789e1015e00ca004c08b071a0d0c0818008801b0e341c1808b09fe1dc43bb800100260e24113810f001a019c03185db02ce0d0c897410f8002022c27f838d07061dc43bb8013071203fe04584ff1fd2021c84080d1001203fc081ca4714921a5c50540ff83b6033e0cd8c4e802700d40348509019e1b9c08f801303c903ce79e81ef1e7d03b61ab8c5c81c701540cc8021003e004410740b7832e134c041807f07ba02dc07140eb810209f403181490159039e07581df01cd03ae68681e91c79039e0b88d04812300d404840df8986166c05b90e081b7022c62a40a981522a7204cc099232609f40a240c3a5820bec00e4003874e000a00bc107002e030205ec77d0f36224c29b808113c1)) (q (ReplayFast.packedGroup 2 0x21c01c809f001a018401087750136002c0958a4914821cb451240038116001401c804906b2025402380790006003c03280b1002219fc053877d231649e412182ed04ea01ea008c0790146003407c400f802601241ac81db007202bc0e080a50eb200b4030867f019d0026009808b000e41440c681e70192) (ReplayFast.packedGroup 1 0x390002005401c91348003001401c80070012000c02c8013030a0314000803500a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27151 : (runProg 6 (evenMask 217) (s27151,get4 s27151 0) p27151).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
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
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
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
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h16 h39 h44 h68 h72 h80 h84 h103 h108 h124 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s27151 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3505,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z923 84),Z4935,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1581 93),(R (R Z5631 u39 39) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2515 113),Z6476,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u8 Z262 8),Z3829,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1140,Z5133,Z1140,Z1140⟩,⟨Z1828,Z5774,Z1828,Z1828⟩,⟨(R u49 Z2682 49),(R Z6727 u68 68),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z492,Z4218,Z492,Z492⟩,⟨Z1307,(R (R Z5277 u39 39) u103 103),Z1307,Z1307⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z5990 u68 68),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2876,Z6972,Z2876,Z2876⟩⟩,⟨⟨(R u44 (R u16 Z584 16) 44),(R (R Z4523 u39 39) u103 103),(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨(R u84 Z1453 84),Z5501,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2314 109),Z6204,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7625,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3591,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z971 84),Z4981,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5676,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2549 113),Z6528,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u8 Z305 8),Z3878,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1171,(R (R Z5171 u39 39) u103 103),Z1171,Z1171⟩,⟨(R (R Z1869 u68 68) u108 108),Z5800,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨Z2769,(R Z6809 u68 68),Z2769,Z2769⟩⟩,⟨⟨Z512,Z4327,Z512,Z512⟩,⟨Z1348,Z5298,Z1348,Z1348⟩,⟨Z2170,Z6030,Z2170,Z2170⟩,⟨(R u113 Z2934 113),Z7108,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z696,Z4587,Z696,Z696⟩,⟨(R u93 Z1485 93),(R (R Z5534 u39 39) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2331 45),Z6276,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3233 u64 64),Z7689,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3649,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 (R Z1038 u68 68) 84),(R (R Z5029 u39 39) u103 103),(R u84 (R Z1038 u68 68) 84),(R u84 (R Z1038 u68 68) 84)⟩,⟨Z1749,Z5716,Z1749,Z1749⟩,⟨(R u49 Z2586 49),Z6582,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z4087,(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1199,Z5220,Z1199,Z1199⟩,⟨Z1950,(R (R Z5830 u39 39) u103 103),Z1950,Z1950⟩,⟨Z2796,(R Z6844 u68 68),Z2796,Z2796⟩⟩,⟨⟨Z547,Z4401,Z547,Z547⟩,⟨Z1382,Z5438,Z1382,Z1382⟩,⟨Z2209,Z6096,Z2209,Z2209⟩,⟨(R u124 Z2988 124),Z7240,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4646 u39 39) u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1501 29),(R (R Z5562 u39 39) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2382,Z6384,Z2382,Z2382⟩,⟨(R u128 Z3304 128),Z7754,(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3756,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1101,Z5069,Z1101,Z1101⟩,⟨Z1811,Z5737,Z1811,Z1811⟩,⟨Z2626,Z6664,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4159 u39 39) u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u84 Z1232 84),Z5249,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1974,(R Z5954 u68 68),Z1974,Z1974⟩,⟨Z2841,(R Z6875 u68 68),Z2841,Z2841⟩⟩,⟨⟨Z568,Z4467,Z568,Z568⟩,⟨Z1419,(R (R Z5473 u39 39) u103 103),Z1419,Z1419⟩,⟨(R u44 Z2249 44),Z6148,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u124 Z3034 124),Z7504,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z4904,(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u93 Z1534 93),Z5602,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u128 Z2475 128),Z6440,(R u128 Z2475 128),(R u128 Z2475 128)⟩,⟨Z3401,Z7844,Z3401,Z3401⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3531,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z927,Z4957,Z927,Z927⟩,⟨(R u93 Z1591 93),Z5646,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2521 113),Z6481,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z283,Z3852,Z283,Z283⟩,⟨Z1145,Z5143,Z1145,Z1145⟩,⟨(R u44 Z1833 44),Z5782,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2714 113),(R Z6745 u68 68),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z499,Z4231,Z499,Z499⟩,⟨Z1316,Z5281,Z1316,Z1316⟩,⟨(R u109 Z2110 109),(R Z5998 u68 68),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u128 Z2881 128),Z6977,(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),Z4534,(R (R (R Z613 u68 68) u80 80) u108 108),(R (R (R Z613 u68 68) u80 80) u108 108)⟩,⟨(R u124 (R u84 Z1457 84) 124),(R (R Z5513 u39 39) u103 103),(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u109 Z2318 109),Z6220,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7643,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨Z35,Z3614,Z35,Z35⟩,⟨(R u84 Z1016 84),Z4987,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5682 u39 39) u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2553 113),Z6540,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3882,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1180,Z5179,Z1180,Z1180⟩,⟨(R u109 Z1906 109),Z5807,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2778,(R Z6821 u68 68),Z2778,Z2778⟩⟩,⟨⟨Z530,Z4347,Z530,Z530⟩,⟨Z1355,Z5305,Z1355,Z1355⟩,⟨Z2180,Z6054,Z2180,Z2180⟩,⟨Z2953,Z7114,Z2953,Z2953⟩⟩,⟨⟨(R Z719 u80 80),Z4607,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1489 93),Z5538,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2335 45),Z6352,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u128 Z3242 128),Z7707,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3672,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u29 Z1044 29),(R (R Z5034 u39 39) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1756,Z5720,Z1756,Z1756⟩,⟨(R u49 Z2590 49),Z6596,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u8 Z365 8),Z4095,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u8 Z1204 8),(R (R Z5227 u39 39) u103 103),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1956,Z5842,Z1956,Z1956⟩,⟨Z2817,(R Z6850 u68 68),Z2817,Z2817⟩⟩,⟨⟨Z555,Z4422,Z555,Z555⟩,⟨Z1394,Z5455,Z1394,Z1394⟩,⟨Z2233,Z6116,Z2233,Z2233⟩,⟨Z3012,Z7285,Z3012,Z3012⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z4659,(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨(R u29 Z1506 29),Z5573,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2395 45),Z6396,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u128 Z3314 128),Z7771,(R u128 Z3314 128),(R u128 Z3314 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3773,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1111,Z5096,Z1111,Z1111⟩,⟨Z1815,Z5745,Z1815,Z1815⟩,⟨(R (R Z2650 u20 20) u60 60),Z6680,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z447 65),Z4174,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1242,Z5254,Z1242,Z1242⟩,⟨(R u8 Z2043 8),(R Z5962 u68 68),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2852,Z6888,Z2852,Z2852⟩⟩,⟨⟨(R u44 (R u16 Z572 16) 44),Z4478,(R u44 (R u16 Z572 16) 44),(R u44 (R u16 Z572 16) 44)⟩,⟨(R (R Z1439 u20 20) u60 60),Z5477,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u44 Z2257 44),Z6164,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R u128 (R u124 Z3079 124) 128),Z7531,(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4913 u39 39) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1553,Z5613,Z1553,Z1553⟩,⟨(R u49 Z2492 49),Z6451,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3566,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z957 u20 20),Z4965,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u93 Z1595 93),Z5656,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2525 49),Z6500,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z293,Z3861,Z293,Z293⟩,⟨Z1149,Z5160,Z1149,Z1149⟩,⟨Z1837,(R (R Z5789 u39 39) u103 103),Z1837,Z1837⟩,⟨Z2734,(R Z6759 u68 68),Z2734,Z2734⟩⟩,⟨⟨Z503,Z4246,Z503,Z503⟩,⟨Z1327,(R (R Z5286 u39 39) u103 103),Z1327,Z1327⟩,⟨(R u109 Z2122 109),(R Z6010 u68 68),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2885,Z7006,Z2885,Z2885⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4559 u39 39) u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1470 29),Z5523,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2322 109),Z6244,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3180 u64 64),Z7654,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3620,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1022 84),Z5007,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1712,Z5688,Z1712,Z1712⟩,⟨(R u113 Z2557 113),Z6552,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3886,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1184,Z5188,Z1184,Z1184⟩,⟨Z1930,(R (R Z5819 u39 39) u103 103),Z1930,Z1930⟩,⟨Z2782,(R Z6826 u68 68),Z2782,Z2782⟩⟩,⟨⟨Z536,Z4362,Z536,Z536⟩,⟨Z1360,Z5312,Z1360,Z1360⟩,⟨(R Z2184 u108 108),Z6064,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z2973 124),Z7147,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z724,(R (R Z4626 u39 39) u103 103),Z724,Z724⟩,⟨(R u93 Z1493 93),Z5546,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2357 109),Z6362,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u128 (R u124 Z3296 124) 128),Z7733,(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3710,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1070 93),Z5047,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1761,(R (R Z5726 u39 39) u103 103),Z1761,Z1761⟩,⟨(R u113 Z2604 113),Z6612,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u8 Z369 8),Z4119,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u8 Z1211 8),Z5233,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z1962,Z5852,Z1962,Z1962⟩,⟨Z2831,(R Z6854 u68 68),Z2831,Z2831⟩⟩,⟨⟨Z560,(R (R Z4438 u39 39) u103 103),Z560,Z560⟩,⟨Z1407,Z5460,Z1407,Z1407⟩,⟨(R Z2238 u108 108),Z6124,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3021 u60 60),Z7349,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u16 Z787 16),Z4691,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u29 Z1510 29),Z5580,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2412 109),Z6412,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3328,Z7785,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3797,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1119,(R (R Z5107 u39 39) u103 103),Z1119,Z1119⟩,⟨(R u44 Z1820 44),Z5752,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R (R Z2654 u20 20) u60 60),Z6684,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z471,Z4186,Z471,Z471⟩,⟨(R u29 Z1255 29),(R (R Z5260 u39 39) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u8 Z2048 8),(R Z5974 u68 68),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R Z2864 u64 64),Z6893,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u16 Z576 16),Z4498,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1445,(R (R Z5486 u39 39) u103 103),Z1445,Z1445⟩,⟨(R (R u44 Z2267 44) u60 60),Z6186,(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨(R u128 (R u124 Z3085 124) 128),Z7543,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨Z900,Z4922,Z900,Z900⟩,⟨(R u29 Z1557 29),Z5620,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2506 113),Z6458,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3581,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z967 84),(R (R Z4971 u39 39) u103 103),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u128 Z1641 128),(R (R Z5664 u39 39) u103 103),(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R u49 Z2529 49),Z6514,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z297 u72 72),Z3874,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1158,(R (R Z5166 u39 39) u103 103),Z1158,Z1158⟩,⟨Z1850,(R (R Z5794 u39 39) u103 103),Z1850,Z1850⟩,⟨Z2750,(R Z6774 u68 68),Z2750,Z2750⟩⟩,⟨⟨Z508,Z4314,Z508,Z508⟩,⟨Z1341,(R (R Z5291 u39 39) u103 103),Z1341,Z1341⟩,⟨(R u44 Z2151 44),(R Z6018 u68 68),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u49 Z2908 49),Z7034,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4574,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1474 29),Z5527,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2326 109),Z6256,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u128 Z3195 128),Z7678,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3641,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1030 84),Z5016,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1734,Z5700,Z1734,Z1734⟩,⟨(R u49 Z2576 49),Z6570,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u8 Z356 8),Z4071,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1195,(R (R Z5214 u39 39) u103 103),Z1195,Z1195⟩,⟨Z1945,(R (R Z5824 u39 39) u103 103),Z1945,Z1945⟩,⟨Z2786,(R Z6839 u68 68),Z2786,Z2786⟩⟩,⟨⟨Z543,Z4374,Z543,Z543⟩,⟨Z1370,Z5432,Z1370,Z1370⟩,⟨Z2189,Z6082,Z2189,Z2189⟩,⟨(R u124 Z2984 124),Z7177,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z768,(R (R Z4634 u39 39) u103 103),Z768,Z768⟩,⟨(R u93 Z1497 93),Z5554,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2362 109),Z6370,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u128 Z3300 128),Z7738,(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3732,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1083 93),Z5062,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1786 u39 39),(R (R Z5731 u39 39) u103 103),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2614 113),Z6624,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z4134,(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨(R u8 Z1221 8),(R (R Z5239 u39 39) u103 103),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z1969,(R Z5874 u68 68),Z1969,Z1969⟩,⟨(R Z2837 u103 103),(R Z6860 u68 68),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z564,Z4454,Z564,Z564⟩,⟨Z1411,(R (R Z5465 u39 39) u103 103),Z1411,Z1411⟩,⟨(R u44 Z2243 44),Z6132,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u124 Z3029 124),Z7386,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),Z4706,(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨(R u93 Z1530 93),Z5598,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2435,Z6428,Z2435,Z2435⟩,⟨Z3352,Z7808,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z244,Z3818,Z244,Z244⟩,⟨Z1135,Z5116,Z1135,Z1135⟩,⟨Z1824,(R (R Z5764 u39 39) u103 103),Z1824,Z1824⟩,⟨(R u124 (R u84 Z2669 84) 124),(R Z6719 u68 68),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z486,Z4198,Z486,Z486⟩,⟨(R u93 Z1292 93),Z5267,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2068,(R Z5982 u68 68),Z2068,Z2068⟩,⟨(R u128 Z2868 128),Z6947,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R u44 Z580 44),Z4516,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u124 Z1449 124),Z5494,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2301 45),Z6194,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z3093 124),Z7567,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z4929 u39 39) u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1567 29),(R (R Z5626 u39 39) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2511 113),Z6470,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3506,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z924 84),Z4936,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1582 93),Z5633,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2516 113),Z6477,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3830,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1142,Z5138,Z1142,Z1142⟩,⟨(R u44 Z1829 44),Z5777,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u49 Z2694 49),(R Z6729 u68 68),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z496,(R (R Z4222 u39 39) u103 103),Z496,Z496⟩,⟨Z1309,Z5278,Z1309,Z1309⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z5992 u68 68),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u128 Z2877 128),Z6973,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R u44 Z585 44),Z4527,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5502,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u109 Z2315 109),Z6212,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7638,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3594,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z979,Z4982,Z979,Z979⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5679,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2550 113),Z6534,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u8 Z308 8),Z3879,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1172,Z5172,Z1172,Z1172⟩,⟨(R (R Z1870 u68 68) u108 108),Z5801,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨Z2770,(R Z6813 u68 68),Z2770,Z2770⟩⟩,⟨⟨Z516,Z4330,Z516,Z516⟩,⟨Z1349,Z5299,Z1349,Z1349⟩,⟨Z2171,Z6036,Z2171,Z2171⟩,⟨(R u113 Z2939 113),Z7109,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z714,Z4588,Z714,Z714⟩,⟨(R u93 Z1486 93),Z5535,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2332 45),Z6280,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3234 u64 64),Z7692,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3651,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 (R Z1039 u68 68) 84),(R (R Z5030 u39 39) u103 103),(R u84 (R Z1039 u68 68) 84),(R u84 (R Z1039 u68 68) 84)⟩,⟨Z1752,(R (R Z5717 u39 39) u103 103),Z1752,Z1752⟩,⟨(R u49 Z2587 49),Z6584,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),(R (R Z4090 u39 39) u103 103),(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1200,Z5221,Z1200,Z1200⟩,⟨Z1951,(R (R Z5831 u39 39) u103 103),Z1951,Z1951⟩,⟨Z2802,(R Z6845 u68 68),Z2802,Z2802⟩⟩,⟨⟨Z548,Z4402,Z548,Z548⟩,⟨Z1383,Z5439,Z1383,Z1383⟩,⟨Z2229,Z6102,Z2229,Z2229⟩,⟨Z2997,Z7243,Z2997,Z2997⟩⟩,⟨⟨Z776,(R (R Z4647 u39 39) u103 103),Z776,Z776⟩,⟨(R u29 Z1502 29),(R (R Z5564 u39 39) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2385 45),Z6386,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u128 (R u124 Z3307 124) 128),Z7760,(R u128 (R u124 Z3307 124) 128),(R u128 (R u124 Z3307 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3763,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1102,Z5072,Z1102,Z1102⟩,⟨(R Z1812 u103 103),Z5739,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2628,Z6668,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z440 65),Z4163,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u84 Z1234 84),(R (R Z5250 u39 39) u103 103),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z1975,(R Z5956 u68 68),Z1975,Z1975⟩,⟨Z2844,(R Z6876 u68 68),Z2844,Z2844⟩⟩,⟨⟨(R u44 Z569 44),Z4470,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1425,Z5474,Z1425,Z1425⟩,⟨(R u44 Z2251 44),Z6150,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u124 Z3035 124),Z7507,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4906,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1535 93),Z5604,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6444,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3422,Z7846,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3536,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z934,(R (R Z4958 u39 39) u103 103),Z934,Z934⟩,⟨(R u93 Z1592 93),Z5648,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2522,Z6484,Z2522,Z2522⟩⟩,⟨⟨Z290,Z3855,Z290,Z290⟩,⟨Z1146,Z5144,Z1146,Z1146⟩,⟨Z1834,Z5784,Z1834,Z1834⟩,⟨(R u113 Z2719 113),(R Z6746 u68 68),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z500,Z4233,Z500,Z500⟩,⟨Z1321,Z5283,Z1321,Z1321⟩,⟨(R u109 Z2115 109),(R Z6000 u68 68),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2882,Z6992,Z2882,Z2882⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4550,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u124 Z1458 124),Z5514,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2319 109),Z6224,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7646,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3615,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1017 84),Z4997,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5683 u39 39) u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2554 113),Z6546,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3883,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1181,Z5183,Z1181,Z1181⟩,⟨(R u109 Z1917 109),Z5809,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2779,(R Z6823 u68 68),Z2779,Z2779⟩⟩,⟨⟨Z531,Z4350,Z531,Z531⟩,⟨Z1356,Z5306,Z1356,Z1356⟩,⟨Z2181,Z6056,Z2181,Z2181⟩,⟨Z2964,Z7115,Z2964,Z2964⟩⟩,⟨⟨(R Z720 u80 80),Z4619,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1490 93),Z5540,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2337 45),Z6354,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3263,Z7708,Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z88,Z3675,Z88,Z88⟩,⟨(R u29 Z1050 29),(R (R Z5035 u39 39) u103 103),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1757,Z5723,Z1757,Z1757⟩,⟨(R u49 Z2591 49),Z6606,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u8 Z366 8),Z4099,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1205,Z5228,Z1205,Z1205⟩,⟨Z1957,Z5843,Z1957,Z1957⟩,⟨Z2820,(R Z6851 u68 68),Z2820,Z2820⟩⟩,⟨⟨Z556,Z4427,Z556,Z556⟩,⟨Z1396,(R (R Z5456 u39 39) u103 103),Z1396,Z1396⟩,⟨Z2235,Z6118,Z2235,Z2235⟩,⟨Z3016,Z7312,Z3016,Z3016⟩⟩,⟨⟨(R u16 Z784 16),Z4666,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u29 Z1507 29),Z5576,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2398 45),Z6402,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3319,Z7772,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3774,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1114,Z5098,Z1114,Z1114⟩,⟨(R Z1817 u103 103),Z5746,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2651 u20 20),Z6681,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z455,Z4175,Z455,Z455⟩,⟨(R u84 Z1245 84),Z5256,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2044,(R Z5964 u68 68),Z2044,Z2044⟩,⟨Z2853,Z6889,Z2853,Z2853⟩⟩,⟨⟨Z573,(R (R Z4482 u39 39) u103 103),Z573,Z573⟩,⟨Z1440,(R (R Z5481 u39 39) u103 103),Z1440,Z1440⟩,⟨(R u44 Z2260 44),Z6180,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R u124 Z3080 124),Z7540,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4916,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1554 29),Z5615,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2493 49),Z6452,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3572,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z958 u20 20),Z4966,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1606,Z5658,Z1606,Z1606⟩,⟨(R u49 Z2526 49),Z6502,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3866,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1152,Z5161,Z1152,Z1152⟩,⟨(R u44 Z1838 44),(R (R Z5790 u39 39) u103 103),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2743,(R Z6766 u68 68),Z2743,Z2743⟩⟩,⟨⟨Z504,Z4247,Z504,Z504⟩,⟨Z1329,(R (R Z5287 u39 39) u103 103),Z1329,Z1329⟩,⟨Z2133,(R Z6012 u68 68),Z2133,Z2133⟩,⟨(R u128 Z2886 128),Z7011,(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4560 u39 39) u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1471 29),(R (R Z5524 u39 39) u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2323 109),Z6246,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3181 u64 64),Z7662,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3632,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1024 84),Z5008,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1723,Z5694,Z1723,Z1723⟩,⟨(R u113 Z2558 113),Z6556,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z352 u103 103),Z4051,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1186,Z5208,Z1186,Z1186⟩,⟨Z1936,(R (R Z5821 u39 39) u103 103),Z1936,Z1936⟩,⟨Z2783,(R Z6831 u68 68),Z2783,Z2783⟩⟩,⟨⟨Z539,Z4366,Z539,Z539⟩,⟨Z1365,Z5425,Z1365,Z1365⟩,⟨(R Z2185 u108 108),Z6068,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z2975 124),Z7149,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4627 u39 39) u103 103),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1494 93),Z5549,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2358 109),Z6364,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u128 (R u124 Z3297 124) 128),Z7735,(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3725,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1076 93),Z5052,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1762,(R (R Z5727 u39 39) u103 103),Z1762,Z1762⟩,⟨(R u113 Z2605 113),Z6614,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z4122,(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨(R u8 Z1215 8),Z5234,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1963,Z5853,Z1963,Z1963⟩,⟨(R Z2834 u103 103),(R Z6857 u68 68),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z561,(R (R Z4439 u39 39) u103 103),Z561,Z561⟩,⟨Z1408,Z5462,Z1408,Z1408⟩,⟨(R Z2239 u108 108),Z6126,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R Z3023 u60 60),Z7357,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),Z4694,(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨(R u93 Z1527 93),Z5586,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2420 109),Z6416,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3335,Z7789,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3799,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1121,Z5110,Z1121,Z1121⟩,⟨Z1821,Z5760,Z1821,Z1821⟩,⟨(R u124 Z2662 124),Z6692,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z472,Z4187,Z472,Z472⟩,⟨(R u93 Z1281 93),Z5261,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u8 Z2049 8),(R Z5976 u68 68),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R Z2865 u64 64),Z6895,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u16 Z577 16),Z4506,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u124 Z1446 124),Z5489,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R (R u44 Z2268 44) u60 60),Z6188,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨(R u124 Z3087 124),Z7544,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z901,Z4923,Z901,Z901⟩,⟨(R u29 Z1564 29),Z5621,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2507 113),Z6460,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3585,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z968 84),Z4975,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u128 Z1647 128),Z5668,(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨(R u49 Z2530 49),Z6516,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z298,Z3875,Z298,Z298⟩,⟨Z1161,(R (R Z5167 u39 39) u103 103),Z1161,Z1161⟩,⟨Z1856,Z5796,Z1856,Z1856⟩,⟨Z2754,(R Z6775 u68 68),Z2754,Z2754⟩⟩,⟨⟨Z509,Z4318,Z509,Z509⟩,⟨Z1343,Z5293,Z1343,Z1343⟩,⟨(R u44 Z2152 44),(R Z6020 u68 68),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u113 Z2927 113),Z7083,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4575,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1477 29),Z5530,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2328 109),Z6260,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3209,Z7679,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3642,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1033 84),Z5017,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1735,Z5701,Z1735,Z1735⟩,⟨(R u49 Z2577 49),Z6572,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z4075,(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1196,Z5216,Z1196,Z1196⟩,⟨Z1946,(R (R Z5826 u39 39) u103 103),Z1946,Z1946⟩,⟨Z2787,(R Z6840 u68 68),Z2787,Z2787⟩⟩,⟨⟨Z544,Z4384,Z544,Z544⟩,⟨Z1375,Z5433,Z1375,Z1375⟩,⟨(R u44 Z2197 44),Z6084,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u124 Z2985 124),Z7207,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4635 u39 39) u103 103),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1498 93),(R (R Z5559 u39 39) u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2363 109),Z6372,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u128 (R u124 Z3301 124) 128),Z7742,(R u128 (R u124 Z3301 124) 128),(R u128 (R u124 Z3301 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3733,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1088 93),(R (R Z5065 u39 39) u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1788 u39 39),Z5733,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2615 113),Z6654,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z406,Z4143,Z406,Z406⟩,⟨(R u84 Z1228 84),Z5242,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1971,Z5938,Z1971,Z1971⟩,⟨(R Z2838 u103 103),(R Z6861 u68 68),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z565,Z4455,Z565,Z565⟩,⟨Z1413,Z5468,Z1413,Z1413⟩,⟨(R u44 Z2244 44),Z6134,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u124 Z3031 124),Z7390,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z4714,(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨(R u93 Z1531 93),Z5599,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u44 (R u16 Z2442 16) 44),Z6430,(R u44 (R u16 Z2442 16) 44),(R u44 (R u16 Z2442 16) 44)⟩,⟨Z3355,Z7810,Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z247,Z3823,Z247,Z247⟩,⟨Z1136,(R (R Z5119 u39 39) u103 103),Z1136,Z1136⟩,⟨Z1825,(R (R Z5766 u39 39) u103 103),Z1825,Z1825⟩,⟨(R u124 (R u84 Z2672 84) 124),(R Z6722 u68 68),(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨Z488,Z4203,Z488,Z488⟩,⟨(R u93 Z1293 93),Z5268,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2073,(R Z5984 u68 68),Z2073,Z2073⟩,⟨Z2869,Z6951,Z2869,Z2869⟩⟩,⟨⟨(R u44 Z581 44),Z4519,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u84 Z1450 84),Z5495,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2303 45),Z6196,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u128 (R u124 Z3096 124) 128),Z7592,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨(R u84 Z920 84),Z4930,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u29 Z1568 29),(R (R Z5627 u39 39) u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2512 113),Z6472,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3527,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z925 84),Z4955,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u93 Z1583 93),Z5643,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2517 113),Z6478,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z281,Z3847,Z281,Z281⟩,⟨Z1143,(R (R Z5140 u39 39) u103 103),Z1143,Z1143⟩,⟨Z1830,Z5779,Z1830,Z1830⟩,⟨(R u113 Z2708 113),(R Z6743 u68 68),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z497,(R (R Z4223 u39 39) u103 103),Z497,Z497⟩,⟨Z1311,Z5279,Z1311,Z1311⟩,⟨Z2083,(R Z5994 u68 68),Z2083,Z2083⟩,⟨Z2878,Z6974,Z2878,Z2878⟩⟩,⟨⟨Z594,Z4530,Z594,Z594⟩,⟨(R u124 Z1455 124),Z5505,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2316 109),Z6214,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7639,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3596,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z980,(R (R Z4983 u39 39) u103 103),Z980,Z980⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5680 u39 39) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2551 113),Z6536,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z340,Z3880,Z340,Z340⟩,⟨Z1173,Z5177,Z1173,Z1173⟩,⟨(R Z1894 u39 39),Z5803,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2773,(R Z6819 u68 68),Z2773,Z2773⟩⟩,⟨⟨Z522,Z4334,Z522,Z522⟩,⟨Z1353,Z5302,Z1353,Z1353⟩,⟨Z2172,Z6048,Z2172,Z2172⟩,⟨Z2942,Z7110,Z2942,Z2942⟩⟩,⟨⟨Z715,(R (R Z4591 u39 39) u103 103),Z715,Z715⟩,⟨(R u93 Z1487 93),Z5536,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2333 45),Z6284,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3235 u64 64),Z7693,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3668,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 (R Z1040 u68 68) 84),(R (R Z5031 u39 39) u103 103),(R u84 (R Z1040 u68 68) 84),(R u84 (R Z1040 u68 68) 84)⟩,⟨Z1753,Z5718,Z1753,Z1753⟩,⟨(R u49 Z2588 49),Z6588,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u8 Z363 8),(R (R Z4091 u39 39) u103 103),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1201,Z5223,Z1201,Z1201⟩,⟨Z1953,(R (R Z5834 u39 39) u103 103),Z1953,Z1953⟩,⟨Z2809,(R Z6846 u68 68),Z2809,Z2809⟩⟩,⟨⟨Z550,Z4406,Z550,Z550⟩,⟨Z1389,Z5441,Z1389,Z1389⟩,⟨Z2230,Z6104,Z2230,Z2230⟩,⟨Z2999,Z7267,Z2999,Z2999⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z4654,(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨(R u29 Z1504 29),Z5567,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2386 45),Z6388,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u128 (R u124 Z3308 124) 128),Z7761,(R u128 (R u124 Z3308 124) 128),(R u128 (R u124 Z3308 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3765,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1107,Z5093,Z1107,Z1107⟩,⟨(R Z1813 u103 103),Z5742,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2640,Z6676,Z2640,Z2640⟩⟩,⟨⟨(R u65 Z441 65),Z4167,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u84 Z1238 84),Z5251,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1976,(R Z5958 u68 68),Z1976,Z1976⟩,⟨Z2846,(R Z6879 u68 68),Z2846,Z2846⟩⟩,⟨⟨(R u16 Z570 16),Z4474,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R (R Z1437 u20 20) u60 60),Z5475,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u44 Z2253 44),Z6154,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3044,Z7514,Z3044,Z3044⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4908,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1536 93),Z5611,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2490 49),Z6449,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3540,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z936,Z4962,Z936,Z936⟩,⟨(R u93 Z1593 93),Z5653,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2523 49),Z6488,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z291,Z3856,Z291,Z291⟩,⟨Z1147,Z5147,Z1147,Z1147⟩,⟨(R u44 Z1835 44),Z5785,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u113 Z2720 113),(R Z6748 u68 68),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z501,Z4234,Z501,Z501⟩,⟨Z1322,Z5284,Z1322,Z1322⟩,⟨(R u109 Z2116 109),(R Z6006 u68 68),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u128 Z2883 128),Z6999,(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),Z4551,(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨(R u124 (R u84 Z1459 84) 124),Z5516,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u109 Z2320 109),Z6228,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3158,Z7647,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3617,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1019 84),(R (R Z5004 u39 39) u103 103),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5685 u39 39) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2555 113),Z6548,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3884,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1182,Z5185,Z1182,Z1182⟩,⟨(R Z1920 u103 103),Z5810,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2780,(R Z6824 u68 68),Z2780,Z2780⟩⟩,⟨⟨Z532,Z4354,Z532,Z532⟩,⟨Z1357,Z5308,Z1357,Z1357⟩,⟨Z2182,Z6060,Z2182,Z2182⟩,⟨Z2965,Z7120,Z2965,Z2965⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4622 u39 39) u103 103),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1491 93),Z5541,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2339 45),Z6356,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u128 (R u124 Z3291 124) 128),Z7710,(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3677,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1051 29),Z5038,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1759,Z5724,Z1759,Z1759⟩,⟨(R u113 Z2602 113),Z6608,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z4102,(R u16 (R u8 Z367 8) 16),(R u16 (R u8 Z367 8) 16)⟩,⟨(R u8 Z1209 8),Z5229,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1960,Z5846,Z1960,Z1960⟩,⟨Z2822,(R Z6852 u68 68),Z2822,Z2822⟩⟩,⟨⟨Z557,Z4430,Z557,Z557⟩,⟨Z1402,Z5457,Z1402,Z1402⟩,⟨(R Z2236 u108 108),Z6120,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3017,Z7323,Z3017,Z3017⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z4671,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨(R u29 Z1508 29),Z5577,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2409 109),Z6404,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3320,Z7782,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3793,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1117,Z5100,Z1117,Z1117⟩,⟨Z1818,Z5748,Z1818,Z1818⟩,⟨(R (R Z2652 u20 20) u60 60),Z6682,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z459,Z4182,Z459,Z459⟩,⟨(R Z1251 u72 72),Z5257,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u8 Z2045 8),(R Z5966 u68 68),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2856,Z6891,Z2856,Z2856⟩⟩,⟨⟨(R u44 Z574 44),(R (R Z4483 u39 39) u103 103),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1442,(R (R Z5482 u39 39) u103 103),Z1442,Z1442⟩,⟨(R (R u44 Z2263 44) u60 60),Z6184,(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨(R u124 Z3082 124),Z7541,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4917,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1555 29),Z5616,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2494 49),Z6454,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3574,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z959 u20 20),Z4968,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u16 Z1623 16),Z5659,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2527 49),Z6504,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3868,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1154,Z5163,Z1154,Z1154⟩,⟨Z1845,(R (R Z5791 u39 39) u103 103),Z1845,Z1845⟩,⟨Z2748,(R Z6768 u68 68),Z2748,Z2748⟩⟩,⟨⟨Z506,Z4250,Z506,Z506⟩,⟨Z1330,(R (R Z5288 u39 39) u103 103),Z1330,Z1330⟩,⟨Z2136,(R Z6014 u68 68),Z2136,Z2136⟩,⟨Z2889,Z7012,Z2889,Z2889⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4568,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1472 29),Z5525,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2324 109),Z6248,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3182 u64 64),Z7663,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3633,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1026 84),Z5011,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1729,Z5697,Z1729,Z1729⟩,⟨Z2574,Z6560,Z2574,Z2574⟩⟩,⟨⟨(R u8 Z354 8),Z4055,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1190,Z5210,Z1190,Z1190⟩,⟨Z1937,(R (R Z5822 u39 39) u103 103),Z1937,Z1937⟩,⟨Z2784,(R Z6834 u68 68),Z2784,Z2784⟩⟩,⟨⟨Z541,Z4367,Z541,Z541⟩,⟨Z1368,Z5426,Z1368,Z1368⟩,⟨(R Z2186 u108 108),Z6072,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z2976 124),Z7150,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z750,(R (R Z4630 u39 39) u103 103),Z750,Z750⟩,⟨(R u93 Z1495 93),Z5550,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2359 109),Z6366,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u128 Z3298 128),Z7736,(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3726,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1077 93),Z5053,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1763,(R (R Z5728 u39 39) u103 103),Z1763,Z1763⟩,⟨(R u113 Z2612 113),Z6616,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z4123,(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1216,Z5236,Z1216,Z1216⟩,⟨Z1966,Z5864,Z1966,Z1966⟩,⟨Z2835,(R Z6858 u68 68),Z2835,Z2835⟩⟩,⟨⟨Z562,Z4447,Z562,Z562⟩,⟨Z1409,Z5463,Z1409,Z1409⟩,⟨(R Z2240 u108 108),Z6128,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 Z3026 124),Z7364,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u16 Z790 16),Z4696,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u93 Z1528 93),Z5588,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2421 109),Z6418,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3339,Z7803,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3800,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1133,Z5111,Z1133,Z1133⟩,⟨Z1822,(R (R Z5762 u39 39) u103 103),Z1822,Z1822⟩,⟨(R u124 (R u84 Z2663 84) 124),Z6696,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z475,Z4194,Z475,Z475⟩,⟨(R u93 Z1286 93),Z5263,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u8 Z2050 8),(R Z5978 u68 68),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R Z2866 u64 64),Z6896,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u44 (R u16 Z578 16) 44),Z4510,(R u44 (R u16 Z578 16) 44),(R u44 (R u16 Z578 16) 44)⟩,⟨(R u84 Z1447 84),Z5490,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u45 Z2297 45),Z6192,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u128 (R u124 Z3089 124) 128),Z7552,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R Z905 u20 20),Z4926,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u29 Z1565 29),Z5623,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2508 113),Z6462,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3586,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z969 84),Z4978,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u128 Z1650 128),Z5671,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u49 Z2531 49),Z6520,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z299 u72 72),Z3876,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1167,(R (R Z5168 u39 39) u103 103),Z1167,Z1167⟩,⟨(R (R Z1866 u68 68) u108 108),Z5797,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨Z2757,(R Z6798 u68 68),Z2757,Z2757⟩⟩,⟨⟨Z510,Z4322,Z510,Z510⟩,⟨Z1345,Z5294,Z1345,Z1345⟩,⟨Z2156,(R Z6022 u68 68),Z2156,Z2156⟩,⟨(R u113 Z2928 113),Z7087,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4576,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1483 29),Z5531,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2329,Z6272,Z2329,Z2329⟩,⟨Z3211,Z7680,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3644,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 (R Z1036 u68 68) 84),(R (R Z5021 u39 39) u103 103),(R u84 (R Z1036 u68 68) 84),(R u84 (R Z1036 u68 68) 84)⟩,⟨Z1736,(R (R Z5709 u39 39) u103 103),Z1736,Z1736⟩,⟨(R u49 Z2578 49),Z6578,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u8 Z359 8),Z4078,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1197,Z5217,Z1197,Z1197⟩,⟨Z1947,(R (R Z5827 u39 39) u103 103),Z1947,Z1947⟩,⟨Z2789,(R Z6842 u68 68),Z2789,Z2789⟩⟩,⟨⟨Z545,(R (R Z4391 u39 39) u103 103),Z545,Z545⟩,⟨Z1378,Z5434,Z1378,Z1378⟩,⟨(R u44 Z2198 44),Z6088,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u124 Z2986 124),Z7228,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4642 u39 39) u103 103),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1499 93),(R (R Z5560 u39 39) u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2364 109),Z6380,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u128 (R u124 Z3302 124) 128),Z7743,(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3738,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1091,Z5067,Z1091,Z1091⟩,⟨Z1789,Z5734,Z1789,Z1789⟩,⟨(R u113 Z2616 113),Z6656,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4155,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1229,Z5247,Z1229,Z1229⟩,⟨Z1972,Z5942,Z1972,Z1972⟩,⟨(R Z2839 u103 103),(R Z6869 u68 68),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u16 Z566 16),Z4462,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1414,Z5469,Z1414,Z1414⟩,⟨(R u44 Z2246 44),Z6136,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u124 Z3032 124),Z7493,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z4715,(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨(R u93 Z1532 93),(R (R Z5600 u39 39) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u44 (R u16 Z2453 16) 44),Z6432,(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩,⟨Z3357,Z7834,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u8 Z250 8),Z3826,(R u8 Z250 8),(R u8 Z250 8)⟩,⟨Z1137,(R (R Z5130 u39 39) u103 103),Z1137,Z1137⟩,⟨(R u44 Z1826 44),(R (R Z5767 u39 39) u103 103),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u84 Z2673 84),(R Z6723 u68 68),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z489,Z4210,Z489,Z489⟩,⟨(R u93 Z1299 93),(R (R Z5269 u39 39) u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z5986 u68 68),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u128 Z2874 128),Z6959,(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4521 u39 39) u103 103),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1451,Z5498,Z1451,Z1451⟩,⟨(R u45 Z2312 45),Z6200,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7597,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R u84 Z921 84),Z4932,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u29 Z1569 29),(R (R Z5628 u39 39) u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2513 113),Z6473,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3528,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z926,Z4956,Z926,Z926⟩,⟨(R u93 Z1590 93),Z5645,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2519 113),Z6480,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z282,Z3850,Z282,Z282⟩,⟨Z1144,Z5141,Z1144,Z1144⟩,⟨(R u44 Z1832 44),Z5781,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2713 113),(R Z6744 u68 68),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z498,Z4227,Z498,Z498⟩,⟨Z1315,Z5280,Z1315,Z1315⟩,⟨(R u45 Z2084 45),(R Z5996 u68 68),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u128 Z2880 128),Z6976,(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z4531,(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R u84 Z1456 84),Z5511,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2317 109),Z6216,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7641,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3613,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z988,Z4986,Z988,Z988⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5681 u39 39) u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2552 113),Z6538,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z343,Z3881,Z343,Z343⟩,⟨Z1177,Z5178,Z1177,Z1177⟩,⟨(R u109 Z1905 109),Z5806,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2776,(R Z6820 u68 68),Z2776,Z2776⟩⟩,⟨⟨Z525,Z4343,Z525,Z525⟩,⟨Z1354,Z5303,Z1354,Z1354⟩,⟨Z2179,Z6052,Z2179,Z2179⟩,⟨Z2946,Z7112,Z2946,Z2946⟩⟩,⟨⟨(R Z718 u80 80),Z4595,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1488 93),Z5537,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2334 45),Z6288,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3237,Z7706,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3671,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 (R Z1041 u68 68) 84),(R (R Z5032 u39 39) u103 103),(R u84 (R Z1041 u68 68) 84),(R u84 (R Z1041 u68 68) 84)⟩,⟨Z1755,Z5719,Z1755,Z1755⟩,⟨(R u49 Z2589 49),Z6592,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z4094,(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1203,Z5226,Z1203,Z1203⟩,⟨Z1954,(R (R Z5837 u39 39) u103 103),Z1954,Z1954⟩,⟨(R Z2810 u39 39),(R Z6848 u68 68),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z551,Z4414,Z551,Z551⟩,⟨Z1391,Z5449,Z1391,Z1391⟩,⟨Z2232,Z6114,Z2232,Z2232⟩,⟨Z3011,Z7278,Z3011,Z3011⟩⟩,⟨⟨(R u16 Z781 16),Z4658,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u29 Z1505 29),Z5571,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2394 45),Z6392,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u128 (R u124 Z3309 124) 128),Z7770,(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3767,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1108,(R (R Z5094 u39 39) u103 103),Z1108,Z1108⟩,⟨(R Z1814 u103 103),Z5743,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2649 u60 60),Z6678,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u65 Z446 65),Z4170,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u84 Z1240 84),Z5253,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2030,(R Z5960 u68 68),Z2030,Z2030⟩,⟨Z2847,Z6887,Z2847,Z2847⟩⟩,⟨⟨(R u16 Z571 16),Z4476,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R (R Z1438 u20 20) u60 60),Z5476,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u44 Z2255 44),Z6156,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3051,Z7523,Z3051,Z3051⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4910,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1552,Z5612,Z1552,Z1552⟩,⟨(R u49 Z2491 49),Z6450,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3564,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z953,Z4964,Z953,Z953⟩,⟨(R u93 Z1594 93),(R (R Z5655 u39 39) u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2524 49),Z6496,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z292,Z3857,Z292,Z292⟩,⟨Z1148,(R (R Z5149 u39 39) u103 103),Z1148,Z1148⟩,⟨(R u44 Z1836 44),Z5788,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2731,(R Z6753 u68 68),Z2731,Z2731⟩⟩,⟨⟨Z502,Z4238,Z502,Z502⟩,⟨Z1323,(R (R Z5285 u39 39) u103 103),Z1323,Z1323⟩,⟨(R u109 Z2121 109),(R Z6008 u68 68),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u128 Z2884 128),Z7004,(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),Z4554,(R (R (R Z617 u68 68) u80 80) u108 108),(R (R (R Z617 u68 68) u80 80) u108 108)⟩,⟨(R u29 Z1468 29),Z5521,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2321 109),Z6240,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3179 u64 64),Z7652,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3619,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1020 84),Z5005,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5686 u39 39) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2556 113),Z6550,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3885,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1183,Z5186,Z1183,Z1183⟩,⟨Z1924,(R (R Z5818 u39 39) u103 103),Z1924,Z1924⟩,⟨Z2781,(R Z6825 u68 68),Z2781,Z2781⟩⟩,⟨⟨Z534,Z4355,Z534,Z534⟩,⟨Z1359,Z5309,Z1359,Z1359⟩,⟨(R Z2183 u108 108),Z6062,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z2970 u60 60),Z7132,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z722,(R (R Z4623 u39 39) u103 103),Z722,Z722⟩,⟨(R u93 Z1492 93),(R (R Z5543 u39 39) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2356 109),Z6360,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u128 (R u124 Z3295 124) 128),Z7725,(R u128 (R u124 Z3295 124) 128),(R u128 (R u124 Z3295 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3708,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1057 29),Z5041,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1760,(R (R Z5725 u39 39) u103 103),Z1760,Z1760⟩,⟨(R u113 Z2603 113),Z6610,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z4107,(R u16 (R u8 Z368 8) 16),(R u16 (R u8 Z368 8) 16)⟩,⟨Z1210,Z5230,Z1210,Z1210⟩,⟨Z1961,Z5849,Z1961,Z1961⟩,⟨Z2828,(R Z6853 u68 68),Z2828,Z2828⟩⟩,⟨⟨Z559,Z4434,Z559,Z559⟩,⟨Z1406,Z5459,Z1406,Z1406⟩,⟨(R Z2237 u108 108),Z6122,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3018,Z7335,Z3018,Z3018⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z4679,(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨(R u29 Z1509 29),Z5579,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2411 109),Z6408,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3325,Z7783,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3794,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1118,Z5104,Z1118,Z1118⟩,⟨Z1819,Z5749,Z1819,Z1819⟩,⟨(R (R Z2653 u20 20) u60 60),Z6683,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z469,Z4183,Z469,Z469⟩,⟨Z1254,Z5259,Z1254,Z1254⟩,⟨(R u8 Z2046 8),(R Z5968 u68 68),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2859,Z6892,Z2859,Z2859⟩⟩,⟨⟨(R u44 Z575 44),Z4494,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u84 Z1444 84),(R (R Z5483 u39 39) u103 103),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R (R u44 Z2266 44) u60 60),Z6185,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨(R u128 (R u124 Z3083 124) 128),Z7542,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨Z883,Z4920,Z883,Z883⟩,⟨(R u29 Z1556 29),Z5619,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2505 49),Z6456,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3575,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z960 u20 20),Z4969,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1628 u64 64),Z5662,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2528 49),Z6512,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3873,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1155,(R (R Z5165 u39 39) u103 103),Z1155,Z1155⟩,⟨Z1847,(R (R Z5792 u39 39) u103 103),Z1847,Z1847⟩,⟨Z2749,(R Z6770 u68 68),Z2749,Z2749⟩⟩,⟨⟨Z507,Z4251,Z507,Z507⟩,⟨Z1336,(R (R Z5290 u39 39) u103 103),Z1336,Z1336⟩,⟨(R u44 Z2150 44),(R Z6016 u68 68),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u49 Z2895 49),Z7029,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4573,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1473 29),Z5526,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2325 109),Z6252,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3183,Z7665,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3639,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1028 84),(R (R Z5013 u39 39) u103 103),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1733,Z5698,Z1733,Z1733⟩,⟨Z2575,Z6564,Z2575,Z2575⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z4063,(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1193,Z5213,Z1193,Z1193⟩,⟨Z1943,(R (R Z5823 u39 39) u103 103),Z1943,Z1943⟩,⟨Z2785,(R Z6835 u68 68),Z2785,Z2785⟩⟩,⟨⟨Z542,Z4370,Z542,Z542⟩,⟨Z1369,Z5427,Z1369,Z1369⟩,⟨(R Z2188 u108 108),Z6080,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z2983 124),Z7165,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z767,(R (R Z4631 u39 39) u103 103),Z767,Z767⟩,⟨(R u93 Z1496 93),Z5553,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2360 109),Z6368,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u128 Z3299 128),Z7737,(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3729,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1082 93),Z5058,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1765,(R (R Z5730 u39 39) u103 103),Z1765,Z1765⟩,⟨(R u113 Z2613 113),Z6620,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u8 Z372 8),Z4130,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u8 Z1217 8),Z5238,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z1967,Z5868,Z1967,Z1967⟩,⟨(R Z2836 u103 103),(R Z6859 u68 68),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z563,Z4450,Z563,Z563⟩,⟨Z1410,Z5464,Z1410,Z1410⟩,⟨Z2241,Z6130,Z2241,Z2241⟩,⟨(R u124 Z3028 124),Z7383,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),Z4702,(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨(R u93 Z1529 93),Z5593,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2424 109),Z6420,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3351,Z7804,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3816,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1134,Z5115,Z1134,Z1134⟩,⟨(R u44 Z1823 44),(R (R Z5763 u39 39) u103 103),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u124 Z2668 124),Z6704,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z478,Z4195,Z478,Z478⟩,⟨(R u93 Z1287 93),Z5264,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2067,(R Z5980 u68 68),Z2067,Z2067⟩,⟨Z2867,Z6897,Z2867,Z2867⟩⟩,⟨⟨Z579,Z4515,Z579,Z579⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5493,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u45 Z2299 45),Z6193,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u128 (R u124 Z3091 124) 128),Z7559,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨(R Z906 u20 20),Z4928,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1566 29),(R (R Z5625 u39 39) u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2510 113),Z6464,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3589,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z970 84),Z4980,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1653 u80 80),Z5675,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2532 49),Z6524,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z300,Z3877,Z300,Z300⟩,⟨Z1169,(R (R Z5170 u39 39) u103 103),Z1169,Z1169⟩,⟨(R (R Z1868 u68 68) u108 108),Z5798,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2764,(R Z6801 u68 68),Z2764,Z2764⟩⟩,⟨⟨Z511,Z4326,Z511,Z511⟩,⟨Z1347,Z5297,Z1347,Z1347⟩,⟨Z2161,(R Z6024 u68 68),Z2161,Z2161⟩,⟨(R u113 Z2933 113),Z7095,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u16 Z682 16),Z4582,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1484 93),Z5532,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2330 45),Z6274,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3229,Z7683,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3647,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1037 84),Z5022,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1737,Z5715,Z1737,Z1737⟩,⟨(R u49 Z2579 49),Z6580,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u8 Z360 8),Z4079,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1198,Z5218,Z1198,Z1198⟩,⟨Z1948,(R (R Z5828 u39 39) u103 103),Z1948,Z1948⟩,⟨Z2791,(R Z6843 u68 68),Z2791,Z2791⟩⟩,⟨⟨Z546,(R (R Z4392 u39 39) u103 103),Z546,Z546⟩,⟨Z1380,(R (R Z5435 u39 39) u103 103),Z1380,Z1380⟩,⟨(R u44 Z2199 44),Z6092,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u124 Z2987 124),Z7232,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4643 u39 39) u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1500,(R (R Z5561 u39 39) u103 103),Z1500,Z1500⟩,⟨(R u109 Z2365 109),Z6382,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u128 (R u124 Z3303 124) 128),Z7744,(R u128 (R u124 Z3303 124) 128),(R u128 (R u124 Z3303 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3739,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1095,Z5068,Z1095,Z1095⟩,⟨Z1800,Z5736,Z1800,Z1800⟩,⟨(R u113 Z2617 113),Z6660,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z429,(R (R Z4158 u39 39) u103 103),Z429,Z429⟩,⟨Z1231,Z5248,Z1231,Z1231⟩,⟨Z1973,Z5946,Z1973,Z1973⟩,⟨Z2840,(R Z6870 u68 68),Z2840,Z2840⟩⟩,⟨⟨Z567,Z4466,Z567,Z567⟩,⟨Z1416,Z5472,Z1416,Z1416⟩,⟨(R u44 Z2247 44),Z6138,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u124 Z3033 124),Z7501,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u16 Z796 16),Z4730,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1533 93),Z5601,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u128 Z2469 128),Z6436,(R u128 Z2469 128),(R u128 Z2469 128)⟩,⟨Z3359,Z7835,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3827,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1138,Z5131,Z1138,Z1138⟩,⟨(R u44 Z1827 44),Z5770,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u124 (R u84 Z2674 84) 124),(R Z6726 u68 68),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z491,Z4211,Z491,Z491⟩,⟨Z1304,Z5272,Z1304,Z1304⟩,⟨(R (R Z2079 u72 72) u103 103),(R Z5988 u68 68),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R u128 Z2875 128),Z6963,(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨(R u44 (R u16 Z583 16) 44),(R (R Z4522 u39 39) u103 103),(R u44 (R u16 Z583 16) 44),(R u44 (R u16 Z583 16) 44)⟩,⟨(R u124 Z1452 124),Z5499,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2313 109),Z6202,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3105,Z7618,Z3105,Z3105⟩⟩,⟨⟨(R u84 Z922 84),Z4933,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1580 93),(R (R Z5630 u39 39) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2514 113),Z6474,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3503⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27151 ok27151)
