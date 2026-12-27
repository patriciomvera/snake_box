import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s26460 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3318163) (lf 57349) (lf 57349)) (node (lf 8486322024707295297670) (lf 954868679756480528) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630343) (lf 1130533258372415502) (lf 1630343) (lf 1630343)) (node (lf 1908967) (lf 9002839851673342902292) (lf 1908967) (lf 1908967))) (node (node (lf 13356032135) (lf 810733699330375708) (lf 13356032135) (lf 13356032135)) (node (lf 8781505959783715651726) (lf 9297933719155262193694) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16309199059) (lf 882802294390292528) (lf 16309199059) (lf 16309199059)) (node (lf 9224480056519836713138) (lf 1044925280483409956) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161191059) (lf 918828892922937388) (lf 14161191059) (lf 14161191059)) (node (lf 93694038668630720082395158) (lf 9371729710346070769708) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1007709) (lf 1130533264412213352) (lf 1007709) (lf 1007709)) (lf 139104664527037)) (node (node (lf 10478020865789331144716) (lf 1008923970718318659) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8389107757) (lf 9371909876321398472788) (lf 8389107757) (lf 8389107757)) (node (lf 843877) (lf 7305649320498383061004) (lf 843877) (lf 843877)) (lf 3178789))) (node (node (node (lf 1204363) (lf 3195253) (lf 1204363) (lf 1204363)) (node (lf 90673421238059478307651620) (lf 6641539521041959993372) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 127556637982856) (lf 1044920335634071572) (lf 127556637982856) (lf 127556637982856)) (node (lf 130307900154029) (lf 8781388851895389683734) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 42334217805837) (lf 1144003926019784732) (lf 42334217805837) (lf 42334217805837)) (node (lf 105564995961004) (lf 7822338308443889827870) (lf 105564995961004) (lf 105564995961004)) (node (lf 134704738771141) (lf 1107982275759226928) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443416757) (lf 972874282441506864) (lf 16443416757) (lf 16443416757))) (node (node (lf 117110136348821) (lf 1144009973803499566) (lf 117110136348821) (lf 117110136348821)) (node (lf 7010591510958326464662) (lf 7527082325669036064814) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056403) (lf 7231754255613330292744) (lf 2056403) (lf 2056403)) (lf 8523849793)) (node (node (lf 10551960982613777399822) (lf 864776894657298448) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4228309023) (lf 891797947497889800) (lf 4228309023) (lf 4228309023)) (node (lf 1925283) (lf 972854491232206860) (lf 1925283) (lf 1925283)) (lf 3375413))) (node (node (node (lf 4630814725) (lf 3506559) (lf 4630814725) (lf 4630814725)) (node (lf 8707709976289488486564) (lf 7084333436405832597532) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344237589254090412032012) (lf 1130533258909286422) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 17114718439) (lf 8781695096670051434518) (lf 17114718439) (lf 17114718439))) (node (node (lf 25840603766799) (lf 1008893184392585246) (lf 25840603766799) (lf 25840603766799)) (node (lf 64325255864341) (lf 112161863598126) (lf 64325255864341) (lf 64325255864341)) (node (lf 103366625961301253300994070) (lf 1062957274601717828) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577781975) (lf 8707836088069808390212) (lf 16577781975) (lf 16577781975))) (node (node (lf 100615985488019) (lf 963870381587324982) (lf 100615985488019) (lf 100615985488019)) (node (lf 516157) (lf 7822284277342989189172) (lf 516157) (lf 516157)) (node (lf 15101305045) (lf 792708306576998408) (lf 15101305045) (lf 15101305045)) (lf 3482023)) (node (node (lf 123158188507292) (lf 12214255632) (lf 123158188507292) (lf 123158188507292)) (node (lf 11806208975238779568176) (lf 1130484879725854732) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15638241477) (lf 6789140487533087719438) (lf 15638241477) (lf 15638241477)) (lf 3227973))) (node (node (node (lf 4764803079) (lf 117653516083216) (lf 4764803079) (lf 4764803079)) (node (lf 97318524510375) (lf 7822338307344378200092) (lf 97318524510375) (lf 97318524510375)) (node (lf 14966907023) (lf 1130500274633703462) (lf 14966907023) (lf 14966907023)) (node (lf 7315726385) (lf 7231952429390097743908) (lf 7315726385) (lf 7315726385))) (node (node (lf 26939175854089) (lf 14362894422) (lf 26939175854089) (lf 26939175854089)) (node (lf 134702591025301) (lf 139650862661696) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798001593970114710) (lf 127553751547984) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 135256306680024)) (node (node (lf 5973155863) (lf 1144019866924638272) (lf 5973155863) (lf 5973155863)) (node (lf 2056383) (lf 7896125303430559924288) (lf 2056383) (lf 2056383)) (node (lf 8523603999) (lf 6493920523659648335884) (lf 8523603999) (lf 8523603999)) (lf 3277079)) (node (node (lf 99517413499013) (lf 810743593928343568) (lf 99517413499013) (lf 99517413499013)) (node (lf 1613893) (lf 1062934733606715404) (lf 1613893) (lf 1613893)) (node (lf 7449927719) (lf 6789077440436839301140) (lf 7449927719) (lf 7449927719)) (lf 3375445)))) (node (node (node (node (lf 90119) (lf 3473761) (lf 90119) (lf 90119)) (node (lf 11745468587) (lf 963882476215304208) (lf 11745468587) (lf 11745468587)) (node (lf 14564253893) (lf 1130485979774369812) (lf 14564253893) (lf 14564253893)) (node (lf 15906726091) (lf 1062930883168305172) (lf 15906726091) (lf 15906726091))) (node (node (lf 9195012228) (lf 864780749122306076) (lf 9195012228) (lf 9195012228)) (node (lf 26941189365777) (lf 7084360459103108497438) (lf 26941189365777) (lf 26941189365777)) (node (lf 1744981) (lf 96767425773616) (lf 1744981) (lf 1744981)) (node (lf 13724936101522781798452) (lf 1107975676206120996) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 7748434236364146507923) (lf 1008900885470511148) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407757334) (lf 9297969755648862617644) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 680011) (lf 1130537662458789992) (lf 680011) (lf 680011)) (lf 1139548160517701820)) (node (node (lf 85837127663780156267462668) (lf 1135030262339436640) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953559197) (lf 129752774959212) (lf 12953559197) (lf 12953559197)) (node (lf 843843) (lf 8781388846397831544844) (lf 843843) (lf 843843)) (lf 3326245))) (node (node (node (lf 1597587) (lf 3277175) (lf 1597587) (lf 1597587)) (node (lf 97318390292645) (lf 94568469331996) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679563) (lf 1071941933398343700) (lf 1679563) (lf 1679563)) (node (lf 139104127393965) (lf 8560081966206000955414) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 95118293049477) (lf 783715955963707422) (lf 95118293049477) (lf 95118293049477)) (node (lf 3691421747) (lf 9371900839435329765406) (lf 3691421747) (lf 3691421747)) (node (lf 9003002018649834406084) (lf 1044936279022436408) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9298262528114529304756) (lf 1098975073886928944) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 954862087049461892) (lf 963869282075697204) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9076653869361651826838) (lf 8264961095818015064110) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956932425629850) (lf 7969633025762309292040) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 1024097)) (node (node (lf 12819095695) (lf 1144000075715018768) (lf 12819095695) (lf 12819095695)) (node (lf 8523341855) (lf 972862740790706184) (lf 8523341855) (lf 8523341855)) (node (lf 1876069) (lf 9076861010750892507148) (lf 1876069) (lf 1876069)) (lf 3424567))) (node (node (node (lf 13221568645) (lf 1597456) (lf 13221568645) (lf 13221568645)) (node (lf 8707709976289488437388) (lf 7527082315773431414812) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 112713566560397) (lf 792723704772952100) (lf 112713566560397) (lf 112713566560397)) (node (lf 1144045712696983726) (lf 7231871364596804927524) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 9961448974183116652550) (lf 1144001175226966046) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 93091568025198314593337364) (lf 112162266251316) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122610110881991) (lf 1107993270875504708) (lf 122610110881991) (lf 122610110881991)) (node (lf 140204310323383) (lf 1044953867785797712) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 118209782210711) (lf 1144014371850010678) (lf 118209782210711) (lf 118209782210711)) (node (lf 516147) (lf 7822338320538517733428) (lf 516147) (lf 516147)) (node (lf 14832804045) (lf 8707691939896383438856) (lf 14832804045) (lf 14832804045)) (lf 3227913)) (node (node (lf 319523) (lf 14362001424) (lf 319523) (lf 319523)) (node (lf 12953559225) (lf 747682759690207244) (lf 12953559225) (lf 12953559225)) (node (lf 15906676901) (lf 7969732108252646506510) (lf 15906676901) (lf 15906676901)) (lf 3211591))) (node (node (node (lf 2617434119) (lf 138549404860432) (lf 2617434119) (lf 2617434119)) (node (lf 97318524477583) (lf 9298113862040845713436) (lf 97318524477583) (lf 97318524477583)) (node (lf 130855441318030) (lf 1130512369261789222) (lf 130855441318030) (lf 130855441318030)) (node (lf 860241) (lf 8560118002699601379364) (lf 860241) (lf 860241))) (node (node (lf 44531361882121) (lf 15033983072) (lf 44531361882121) (lf 44531361882121)) (node (lf 6936804533563976614036) (lf 138552156323916) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510288983) (lf 130852286480464) (lf 6510288983) (lf 6510288983)) (lf 135255501242552)) (node (node (lf 5973155849) (lf 963882476215304259) (lf 5973155849) (lf 5973155849)) (node (lf 1400987) (lf 9298113881832055013440) (lf 1400987) (lf 1400987)) (node (lf 15101321375) (lf 7969660049559096819724) (lf 15101321375) (lf 15101321375)) (lf 3375389)) (node (node (lf 1026915284114751620) (lf 1144009971319816208) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 11953940565910645915652) (lf 1098963530625744908) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040927463) (lf 6493992585651732906004) (lf 16040927463) (lf 16040927463)) (lf 3539285)))) (node (node (node (node (lf 1138821) (lf 3178857) (lf 1138821) (lf 1138821)) (node (lf 8633859947400709554314) (lf 963886874261880848) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14564253833) (lf 792718756500865044) (lf 14564253833) (lf 14564253833)) (node (lf 9224444023324234301610) (lf 6125057705276382412822) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624254603) (lf 954852741669879836) (lf 13624254603) (lf 13624254603)) (node (lf 3288719377) (lf 7527091324072197799966) (lf 3288719377) (lf 3288719377)) (node (lf 64327135043605) (lf 1044931880975925296) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662517) (lf 9076770951952484466724) (lf 16443662517) (lf 16443662517))) (node (node (lf 29139004465171) (lf 819750800632234030) (lf 29139004465171) (lf 29139004465171)) (node (lf 105015777091735) (lf 9371810775139363586092) (lf 105015777091735) (lf 105015777091735)) (node (lf 1810635) (lf 1099008061853302892) (lf 1810635) (lf 1810635)) (lf 115457101795695841518534718)) (node (node (lf 12684861581) (lf 1144037463741677664) (lf 12684861581) (lf 12684861581)) (node (lf 16980091061) (lf 1130484879457419272) (lf 16980091061) (lf 16980091061)) (node (lf 1925349) (lf 7969786150348663422988) (lf 1925349) (lf 1925349)) (lf 3309863))) (node (node (node (lf 1409359877) (lf 3187075) (lf 1409359877) (lf 1409359877)) (node (lf 103915728511141) (lf 138548935098396) (lf 103915728511141) (lf 103915728511141)) (node (lf 15772246155) (lf 738675561106538518) (lf 15772246155) (lf 15772246155)) (node (lf 1135037413930401964) (lf 7969822184643240591382) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 774704907278172292) (lf 819741998096760862) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12282388627) (lf 95669054717996) (lf 12282388627) (lf 12282388627)) (node (lf 9003002017000365523092) (lf 1071957876786708536) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13798732086116386390102) (lf 882806687403638840) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 5838659603) (lf 864791194952532022) (lf 5838659603) (lf 5838659603)) (node (lf 3825655861) (lf 7896161322331974303790) (lf 3825655861) (lf 3825655861)) (node (lf 8389402717) (lf 666607517010395144) (lf 8389402717) (lf 8389402717)) (lf 3162371)) (node (node (lf 8191210140077751713934) (lf 864777994168942608) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114341567) (lf 1130533257969762312) (lf 17114341567) (lf 17114341567)) (node (lf 7047258149) (lf 6789068429939049660430) (lf 7047258149) (lf 7047258149)) (lf 3473723))) (node (node (node (lf 11074183301) (lf 95668450738192) (lf 11074183301) (lf 11074183301)) (node (lf 61026184060943) (lf 7527091322972686172188) (lf 61026184060943) (lf 61026184060943)) (node (lf 1062970472097464516) (lf 1130512369127571492) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 909417) (lf 8560036937906308562980) (lf 909417) (lf 909417))) (node (node (lf 10671480971) (lf 12080930868) (lf 10671480971) (lf 10671480971)) (node (lf 134702591025331) (lf 112162400469046) (lf 134702591025331) (lf 134702591025331)) (node (lf 118211661586583) (lf 1130531063107223622) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577896633) (lf 1071984262045827152) (lf 16577896633) (lf 16577896633))) (node (node (lf 963870385950048390) (lf 954868679756505152) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564861) (lf 7527136373262611120182) (lf 1564861) (lf 1564861)) (node (lf 14832738461) (lf 1044909887320621064) (lf 14832738461) (lf 14832738461)) (lf 3244301)) (node (node (lf 1368227) (lf 783720896249823248) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 882790748511567884) (lf 565315) (lf 565315)) (node (lf 9003074085041038983332) (lf 9076536752677232869390) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3342663))) (node (node (node (lf 10134560903) (lf 734173611149213724) (lf 10134560903) (lf 10134560903)) (node (lf 96218744414351) (lf 112160789856286) (lf 96218744414351) (lf 96218744414351)) (node (lf 6510223437) (lf 1044926383417786406) (lf 6510223437) (lf 6510223437)) (node (lf 13577299093589848621104) (lf 8560172045895129923620) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 10035389090457605750796) (lf 17046986878) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 9002857884217955877012) (lf 138552693194836) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101272279) (lf 138005219033168) (lf 15101272279) (lf 15101272279)) (lf 2072827)) (node (node (lf 237595) (lf 1135019264605519939) (lf 237595) (lf 237595)) (node (lf 1548349) (lf 9298167925027583557696) (lf 1548349) (lf 1548349)) (node (lf 2089183) (lf 6789077436038792790028) (lf 2089183) (lf 2089183)) (lf 3490077)) (node (node (lf 10847144907794593103878) (lf 1135006070465789968) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8412670172895966150788) (lf 1130493675953225742) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577847527) (lf 738671708118220820) (lf 16577847527) (lf 16577847527)) (lf 3490135)))) (node (node (node (node (lf 1138823) (lf 3342697) (lf 1138823) (lf 1138823)) (node (lf 26941055082509) (lf 1008923970718318608) (lf 26941055082509) (lf 26941055082509)) (node (lf 15637979273) (lf 85222083919892) (lf 15637979273) (lf 15637979273)) (node (lf 8389500973) (lf 738672807629848598) (lf 8389500973) (lf 8389500973))) (node (node (lf 42333143932939) (lf 963877533110681628) (lf 42333143932939) (lf 42333143932939)) (node (lf 4362477585) (lf 7822284265248361283614) (lf 4362477585) (lf 4362477585)) (node (lf 102762974726246480931749908) (lf 1071953478740197424) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16980549845) (lf 9076861023945032040484) (lf 16980549845) (lf 16980549845))) (node (node (lf 5704687637) (lf 963865983540813870) (lf 5704687637) (lf 5704687637)) (node (lf 100617327796375) (lf 7896161321232462676012) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827019) (lf 1099009161364930670) (lf 1827019) (lf 1827019)) (lf 1148555359906676926)) (node (node (lf 1302559) (lf 10469212176) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 792718755695558664) (lf 1564735) (lf 1564735)) (node (lf 1990887) (lf 828739302619283468) (lf 1990887) (lf 1990887)) (lf 3457325))) (node (node (node (lf 2483134469) (lf 3506557) (lf 2483134469) (lf 2483134469)) (node (lf 130304007577741) (lf 7084324429206577840156) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535388872717) (lf 85222218137622) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523735087) (lf 1044917583902015510) (lf 8523735087) (lf 8523735087))) (node (node (lf 7527046286980775231620) (lf 954852741804097566) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 29140480991253) (lf 123156845821996) (lf 29140480991253) (lf 29140480991253)) (node (lf 48934106488855) (lf 138001863278660) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577880247) (lf 1071957873766563896) (lf 16577880247) (lf 16577880247))) (node (node (lf 30238650327059) (lf 918841538581725238) (lf 30238650327059) (lf 30238650327059)) (node (lf 12416639157) (lf 9371909855430677545006) (lf 12416639157) (lf 12416639157)) (node (lf 6241820701) (lf 6789077433839769534472) (lf 6241820701) (lf 6241820701)) (lf 3318163)) (node (node (lf 15101075613) (lf 1144001175226662928) (lf 15101075613) (lf 15101075613)) (node (lf 12819226783) (lf 1107970729612066824) (lf 12819226783) (lf 12819226783)) (node (lf 7852564517) (lf 6789077437138304417806) (lf 7852564517) (lf 7852564517)) (lf 3408193))) (node (node (node (lf 1105927) (lf 105557613084688) (lf 1105927) (lf 1105927)) (node (lf 91276186993368266130636814) (lf 7822284264148849655836) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8707854107422429315212) (lf 1044925283906158628) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 909361) (lf 792723699739787300) (lf 909361) (lf 909361))) (node (node (lf 783713206178758790) (lf 13691543628) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 103916265447589) (lf 112163071557696) (lf 103916265447589) (lf 103916265447589)) (node (lf 8191327264458147414166) (lf 1130534361642156102) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16443580633) (lf 9076861061328427384936) (lf 16443580633) (lf 16443580633))) (node (node (lf 3825393685) (lf 1135012670153392192) (lf 3825393685) (lf 3825393685)) (node (lf 2056381) (lf 8265105215404137693238) (lf 2056381) (lf 2056381)) (node (lf 8523620447) (lf 6051171644292049518604) (lf 8523620447) (lf 8523620447)) (lf 3375377)) (node (node (lf 29140078338053) (lf 954857684640038928) (lf 29140078338053) (lf 29140078338053)) (node (lf 1614019) (lf 137998105182220) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 1044913185855504398) (lf 7047274567) (lf 7047274567)) (lf 3539277))) (node (node (node (lf 11208351879) (lf 774708756574732316) (lf 11208351879) (lf 11208351879)) (node (lf 131403384938639) (lf 138549069316126) (lf 131403384938639) (lf 131403384938639)) (node (lf 1513262256791060496) (lf 1071947981182058534) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 16443662515) (lf 7969885242734605287460) (lf 16443662515) (lf 16443662515))) (node (node (lf 1543675923) (lf 878297596391964716) (lf 1543675923) (lf 1543675923)) (node (lf 31339772698647) (lf 139652339056726) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101272277) (lf 1130533263338471512) (lf 15101272277) (lf 15101272277)) (lf 2072701)) (node (node (lf 1302683) (lf 1008922871206674499) (lf 1302683) (lf 1302683)) (node (lf 4094074925) (lf 9371900864724097204300) (lf 4094074925) (lf 4094074925)) (node (lf 6510321753) (lf 6125057699778824273932) (lf 6510321753) (lf 6510321753)) (lf 3440927)) (node (node (lf 819750800901554310) (lf 954863182198259728) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12027736550504384708614) (lf 891797947900542990) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577781927) (lf 9002749779680795328532) (lf 16577781927) (lf 16577781927)) (lf 3359067))))) (node (node (node (node (node (lf 90117) (lf 3375457) (lf 90117) (lf 90117)) (node (lf 1400875) (lf 1135012667535654928) (lf 1400875) (lf 1400875)) (node (lf 15503909063) (lf 1071941932995690510) (lf 15503909063) (lf 15503909063)) (node (lf 1908965) (lf 882786896194338836) (lf 1908965) (lf 1908965))) (node (node (lf 1122313) (lf 819744752848519196) (lf 1122313) (lf 1122313)) (node (lf 8781505959233624260750) (lf 8264925058224903012382) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309215443) (lf 1130511270421233712) (lf 16309215443) (lf 16309215443)) (node (lf 2007157) (lf 1062939679261327396) (lf 2007157) (lf 2007157))) (node (node (lf 12013723795) (lf 918841537910636588) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855654) (lf 7527082324569524437036) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778323) (lf 1071984265065775208) (lf 778323) (lf 778323)) (lf 1139548161054703836)) (node (node (lf 10478164980977407000588) (lf 1135024762163740739) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8389107741) (lf 9372081013107238862932) (lf 8389107741) (lf 8389107741)) (node (lf 942181) (lf 738667310071709708) (lf 942181) (lf 942181)) (lf 3195173))) (node (node (node (lf 1335435) (lf 3309941) (lf 1335435) (lf 1335435)) (node (lf 90673421184014633310388236) (lf 6715326497336932417564) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1044953874094915720) (lf 1130531059751780372) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 139104127590605) (lf 6789194535126662774806) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 81000833945388945089052676) (lf 1144000075715338268) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12886352046) (lf 7896125284738862252062) (lf 12886352046) (lf 12886352046)) (node (lf 119311307415701) (lf 1130538758212337712) (lf 119311307415701) (lf 119311307415701)) (node (lf 139104664461525) (lf 1044931877553176624) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 810733704834072708) (lf 819754099167117364) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076653869361651925158) (lf 9297969756748374245422) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728667) (lf 630578719991365640) (lf 1728667) (lf 1728667)) (lf 1040481)) (node (node (lf 10671546511) (lf 918820090991050768) (lf 10671546511) (lf 10671546511)) (node (lf 8523341879) (lf 1130512367248523272) (lf 8523341879) (lf 8523341879)) (node (lf 1990851) (lf 1044912086343876620) (lf 1990851) (lf 1990851)) (lf 3391797))) (node (node (node (lf 9463472261) (lf 107212852920336) (lf 9463472261) (lf 9463472261)) (node (lf 8707655931444491223180) (lf 9297942725255005323292) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827939109294114947084) (lf 1071941933532561430) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140203773452463) (lf 9076861016248450646038) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 25840603750411) (lf 1134996726899245086) (lf 25840603750411) (lf 25840603750411)) (node (lf 64324987297813) (lf 123156980039726) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038939215151126) (lf 1130533261996294212) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577781943) (lf 9076861041537218084932) (lf 16577781943) (lf 16577781943))) (node (node (lf 118208171532435) (lf 1008906383028650038) (lf 118208171532435) (lf 118208171532435)) (node (lf 499763) (lf 7896071253637961613364) (lf 499763) (lf 499763)) (node (lf 15101305037) (lf 7969786148149640167432) (lf 15101305037) (lf 15101305037)) (lf 3514795)) (node (node (lf 15033958558) (lf 12885426192) (lf 15033958558) (lf 15033958558)) (node (lf 12953575609) (lf 698140415009931276) (lf 12953575609) (lf 12953575609)) (node (lf 15638241445) (lf 7231862345302922264590) (lf 15638241445) (lf 15638241445)) (lf 3293509))) (node (node (node (lf 1543626759) (lf 117660831105040) (lf 1543626759) (lf 1543626759)) (node (lf 97318524510351) (lf 7896125283639350624284) (lf 97318524510351) (lf 97318524510351)) (node (lf 16040648847) (lf 882796796832153638) (lf 16040648847) (lf 16040648847)) (node (lf 893009) (lf 7305739405685070168100) (lf 893009) (lf 893009))) (node (node (lf 44531361898505) (lf 15033172003) (lf 44531361898505) (lf 44531361898505)) (node (lf 103915996881045) (lf 116561923440716) (lf 103915996881045) (lf 103915996881045)) (node (lf 1777753) (lf 138004279394384) (lf 1777753) (lf 1777753)) (lf 135256306679992)) (node (node (lf 3825377289) (lf 954875282128011340) (lf 3825377289) (lf 3825377289)) (node (lf 1466539) (lf 9298077853035035983936) (lf 1466539) (lf 1466539)) (node (lf 15101321431) (lf 6789068428839538032652) (lf 15101321431) (lf 15101321431)) (lf 3408153)) (node (node (lf 125906229502117) (lf 864786790262095888) (lf 125906229502117) (lf 125906229502117)) (node (lf 11953940565911115702338) (lf 1130533258238197772) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7986798663) (lf 675621313334919188) (lf 7986798663) (lf 7986798663)) (lf 3391829)))) (node (node (node (node (lf 548871) (lf 3514795) (lf 548871) (lf 548871)) (node (lf 11611234443) (lf 1008918473160097808) (lf 11611234443) (lf 11611234443)) (node (lf 15637995717) (lf 738675560972320788) (lf 15637995717) (lf 15637995717)) (node (lf 15906726059) (lf 9002983966861419020308) (lf 15906726059) (lf 15906726059))) (node (node (lf 1138699) (lf 864776894858919964) (lf 1138699) (lf 1138699)) (node (lf 3288719405) (lf 7822230222052832739358) (lf 3288719405) (lf 3288719405)) (node (lf 64327403610181) (lf 138000521101360) (lf 64327403610181) (lf 64327403610181)) (node (lf 13724904574675183108148) (lf 8560262117887677497380) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1220629) (lf 1135001675037114412) (lf 1220629) (lf 1220629)) (node (lf 93696104730988573316399126) (lf 9371756731943835041836) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 104576584825608356753915930) (lf 1130538761970434152) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 9335178535360133824700)) (node (node (lf 10537312397) (lf 1135030259721961539) (lf 10537312397) (lf 10537312397)) (node (lf 16980123837) (lf 698134917183275016) (lf 16980123837) (lf 16980123837)) (node (lf 843811) (lf 9002749775282748817420) (lf 843811) (lf 843811)) (lf 3162407))) (node (node (node (lf 7158066364012550996100) (lf 3309943) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390292621) (lf 112160655638556) (lf 97318390292621) (lf 97318390292621)) (node (lf 15772262603) (lf 1130534358286712852) (lf 15772262603) (lf 15772262603)) (node (lf 1135037413930598604) (lf 8707655918795945803798) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 112710479093893) (lf 810737553727979550) (lf 112710479093893) (lf 112710479093893)) (node (lf 12282405043) (lf 8265105202209998159902) (lf 12282405043) (lf 12282405043)) (node (lf 8117540287063797563540) (lf 1130531062167699512) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2023543) (lf 8707908134668730171440) (lf 2023543) (lf 2023543))) (node (node (lf 7822230220957683957892) (lf 1008905283517022260) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076653868811560468630) (lf 9297978763947629002798) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810525) (lf 5534689829625983565832) (lf 1810525) (lf 1810525)) (lf 1024065)) (node (node (lf 14966579343) (lf 10603446288) (lf 14966579343) (lf 14966579343)) (node (lf 12953575607) (lf 1044920334828765192) (lf 12953575607) (lf 12953575607)) (node (lf 7315726437) (lf 5534689832924518449166) (lf 7315726437) (lf 7315726437)) (lf 3506487))) (node (node (node (lf 10000375941) (lf 94568939094032) (lf 10000375941) (lf 10000375941)) (node (lf 1433647) (lf 7896017197248293535772) (lf 1433647) (lf 1433647)) (node (lf 130306960629957) (lf 828752501791981604) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449976937) (lf 7305658340891777351716) (lf 7449976937) (lf 7449976937))) (node (node (lf 9961448981879765196810) (lf 11544059948) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 93091568025196665124454420) (lf 123157382692916) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804250415303) (lf 108862053679174) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204310192311) (lf 1062968266563715152) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 819742003734659206) (lf 1144014369366499382) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1007679) (lf 9298113875234985246772) (lf 1007679) (lf 1007679)) (node (lf 16980353237) (lf 882780299124572168) (lf 16980353237) (lf 16980353237)) (lf 3293449)) (node (node (lf 352291) (lf 15033171984) (lf 352291) (lf 352291)) (node (lf 12953559217) (lf 792718755963994124) (lf 12953559217) (lf 12953559217)) (node (lf 16443547845) (lf 8560027918612425900046) (lf 16443547845) (lf 16443547845)) (lf 3227975))) (node (node (node (lf 4764917767) (lf 138546787147792) (lf 4764917767) (lf 4764917767)) (node (lf 131403519221927) (lf 9371909845535072895004) (lf 131403519221927) (lf 131403519221927)) (node (lf 130856783528078) (lf 91269867634726) (lf 130856783528078) (lf 130856783528078)) (node (lf 860209) (lf 7305793448880598712356) (lf 860209) (lf 860209))) (node (node (lf 44533509398541) (lf 16912769148) (lf 44533509398541) (lf 44533509398541)) (node (lf 9002857885867424759972) (lf 139651667968076) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510288981) (lf 138004682096720) (lf 6510288981) (lf 6510288981)) (lf 134155989614776)) (node (node (lf 1261056277933637652) (lf 963882483530252364) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 2056363) (lf 9371900858127027437632) (lf 2056363) (lf 2056363)) (node (lf 1827031) (lf 8707529812508821061644) (lf 1827031) (lf 1827031)) (lf 3391773)) (node (node (lf 1026919682161262724) (lf 864790088797028368) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14295867589) (lf 1130537656284774412) (lf 14295867589) (lf 14295867589)) (node (lf 16577798375) (lf 6789140490831622602772) (lf 16577798375) (lf 16577798375)) (lf 3359063)))) (node (node (node (node (lf 1204357) (lf 3211625) (lf 1204357) (lf 1204357)) (node (lf 1417261) (lf 1008922871206674448) (lf 1417261) (lf 1417261)) (node (lf 15637995657) (lf 1130500273425743892) (lf 15637995657) (lf 15637995657)) (node (lf 1941613) (lf 6493992586751244533782) (lf 1941613) (lf 1941613))) (node (node (lf 11476787339) (lf 954848888547205148) (lf 11476787339) (lf 11476787339)) (node (lf 35737416605713) (lf 8264961087021922041886) (lf 35737416605713) (lf 35737416605713)) (node (lf 102762974726248130400632900) (lf 1130531061630828592) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104664576213) (lf 8707908128071660404772) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1946329093) (lf 864786790463569966) (lf 1946329093) (lf 1946329093)) (node (lf 101717107859607) (lf 7822338316140471222316) (lf 101717107859607) (lf 101717107859607)) (node (lf 2056413) (lf 1130537662727225452) (lf 2056413) (lf 2056413)) (lf 1148555360443678942)) (node (node (lf 14832345229) (lf 1144052854756982908) (lf 14832345229) (lf 14832345229)) (node (lf 12684992669) (lf 698140414741495816) (lf 12684992669) (lf 12684992669)) (node (lf 1876163) (lf 8560081960708442816524) (lf 1876163) (lf 1876163)) (lf 3326247))) (node (node (node (lf 2483101701) (lf 3219847) (lf 2483101701) (lf 2483101701)) (node (lf 97318390243469) (lf 139648446742556) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679437) (lf 747682760361295894) (lf 1679437) (lf 1679437)) (node (lf 9298226494919463764140) (lf 8707691947592964833302) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 918820095354028164) (lf 864777994370547742) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 16308953267) (lf 105564659515436) (lf 16308953267) (lf 16308953267)) (node (lf 9003002018649834291348) (lf 1130534360702631992) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 13798700558169410289718) (lf 8707746009480191049784) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 3691241495) (lf 864791188510081078) (lf 3691241495) (lf 3691241495)) (node (lf 4362543159) (lf 9298113871936450363438) (lf 4362543159) (lf 4362543159)) (node (lf 6510321693) (lf 7969660047360073564168) (lf 6510321693) (lf 6510321693)) (lf 3187075)) (node (node (lf 12953313437) (lf 918821190502694928) (lf 12953313437) (lf 12953313437)) (node (lf 12819292335) (lf 1071941932593037320) (lf 12819292335) (lf 12819292335)) (node (lf 7315693637) (lf 6051207674188580175886) (lf 7315693637) (lf 7315693637)) (lf 3506491))) (node (node (node (lf 13221666949) (lf 107214061027344) (lf 13221666949) (lf 13221666949)) (node (lf 25841409253391) (lf 7822239228152575868956) (lf 25841409253391) (lf 25841409253391)) (node (lf 990904631520952460) (lf 90170356006948) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7449944145) (lf 6789194542823244169252) (lf 7449944145) (lf 7449944145))) (node (node (lf 10671480967) (lf 12215148598) (lf 10671480967) (lf 10671480967)) (node (lf 99517816152213) (lf 123157516910646) (lf 99517816152213) (lf 99517816152213)) (node (lf 122609976533143) (lf 1062958374113345606) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577798361) (lf 1108015258624950352) (lf 16577798361) (lf 16577798361))) (node (node (lf 963870386419851398) (lf 963875884313002048) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1548467) (lf 7896071254737473241142) (lf 1548467) (lf 1548467)) (node (lf 16980353181) (lf 1062924286098538504) (lf 16980353181) (lf 16980353181)) (lf 3162383)) (node (node (lf 1400995) (lf 810742494416699408) (lf 1400995) (lf 1400995)) (node (lf 581699) (lf 891797947766325260) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 7969786151448175050766) (lf 1892455) (lf 1892455)) (lf 3391821))) (node (node (node (lf 11208302727) (lf 711654507528044572) (lf 11208302727) (lf 11208302727)) (node (lf 131403384971431) (lf 116558836432926) (lf 131403384971431) (lf 131403384971431)) (node (lf 53331750395921) (lf 1130531060959739942) (lf 53331750395921) (lf 53331750395921)) (node (lf 7986913395) (lf 8781532974780047196196) (lf 7986913395) (lf 7986913395))) (node (node (lf 10035389090457605750792) (lf 17046683715) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 9002857885867424645268) (lf 139652204838996) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101272279) (lf 1044953871208480856) (lf 15101272279) (lf 15101272279)) (lf 2089211)) (node (node (lf 253979) (lf 1144026466477916236) (lf 253979) (lf 253979)) (node (lf 4362575925) (lf 9371954901322555981888) (lf 4362575925) (lf 4362575925)) (node (lf 1826975) (lf 675616915288408076) (lf 1826975) (lf 1826975)) (lf 3522845)) (node (node (lf 10847144912192639614982) (lf 1144013269854748688) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1630279) (lf 747682759824424974) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 7969732111551181389844) (lf 16040911047) (lf 16040911047)) (lf 3539287)))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 1204359) (lf 1204359)) (node (lf 59926672416805) (lf 1144031961552699408) (lf 59926672416805) (lf 59926672416805)) (node (lf 15638143113) (lf 137998642053140) (lf 15638143113) (lf 15638143113)) (node (lf 7315497005) (lf 7969732112650693017622) (lf 7315497005) (lf 7315497005))) (node (node (lf 24740957921293) (lf 1008892084880957468) (lf 24740957921293) (lf 24740957921293)) (node (lf 106114751783085) (lf 7896071241543333707806) (lf 106114751783085) (lf 106114751783085)) (node (lf 119311307530389) (lf 1130534360165761072) (lf 119311307530389) (lf 119311307530389)) (node (lf 16980549813) (lf 972868784883367974) (lf 16980549813) (lf 16980549813))) (node (node (lf 46732801187861) (lf 1008901984982138926) (lf 46732801187861) (lf 46732801187861)) (node (lf 135801968418967) (lf 9371900847131911159852) (lf 135801968418967) (lf 135801968418967)) (node (lf 2056415) (lf 1130538762373087342) (lf 2056415) (lf 2056415)) (lf 9408965512754617893054)) (node (node (lf 10551816850382935736334) (lf 774704900767711248) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362592311) (lf 1130500272620437512) (lf 4362592311) (lf 4362592311)) (node (lf 1892515) (lf 7969822179145682452492) (lf 1892515) (lf 1892515)) (lf 3359023))) (node (node (node (lf 4630618117) (lf 3539325) (lf 4630618117) (lf 4630618117)) (node (lf 103915460010125) (lf 7527046286976412385308) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928820162573) (lf 137998776270870) (lf 59928820162573) (lf 59928820162573)) (node (lf 17114718443) (lf 1062931982679932950) (lf 17114718443) (lf 17114718443))) (node (node (lf 918828892453707908) (lf 954849988058832926) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 64324987412517) (lf 139649520484396) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426915254295) (lf 972885282054144068) (lf 65426915254295) (lf 65426915254295)) (node (lf 17114783975) (lf 8707908139066776682552) (lf 17114783975) (lf 17114783975))) (node (node (lf 47832446984211) (lf 954863187500105782) (lf 47832446984211) (lf 47832446984211)) (node (lf 12953526455) (lf 9371954891426951331886) (lf 12953526455) (lf 12953526455)) (node (lf 8389369933) (lf 675614716265152520) (lf 8389369933) (lf 8389369933)) (lf 3326211)) (node (node (lf 12886196380) (lf 11543085072) (lf 12886196380) (lf 12886196380)) (node (lf 17114325167) (lf 698136016963354636) (lf 17114325167) (lf 17114325167)) (node (lf 6778560549) (lf 7969669057857863204878) (lf 6778560549) (lf 6778560549)) (lf 3547567))) (node (node (node (lf 1006706695) (lf 112155286855696) (lf 1006706695) (lf 1006706695)) (node (lf 91277957943850287122169894) (lf 7896071240443822080028) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1062970472097415308) (lf 1062939682415673380) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7449747505) (lf 7969786163542802956324) (lf 7449747505) (lf 7449747505))) (node (node (lf 9346855575561) (lf 13691805772) (lf 9346855575561) (lf 9346855575561)) (node (lf 103916265447573) (lf 117660629778496) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798002144061571222) (lf 1107994370387132486) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16443580601) (lf 9076870070726705397868) (lf 16443580601) (lf 16443580601))) (node (node (lf 5972877333) (lf 1135012667535679552) (lf 5972877333) (lf 5972877333)) (node (lf 1564851) (lf 9371909859828724056118) (lf 1564851) (lf 1564851)) (node (lf 6510338079) (lf 5534689831825006821388) (lf 6510338079) (lf 6510338079)) (lf 3408145)) (node (node (lf 10773132750418740527108) (lf 1008900880973791248) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1630403) (lf 972862741059141644) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 9076861011850404134926) (lf 7047274535) (lf 7047274535)) (lf 3178833))) (node (node (node (lf 13355835527) (lf 878296495806578716) (lf 13355835527) (lf 13355835527)) (node (lf 131404458745999) (lf 139648580960286) (lf 131404458745999) (lf 131404458745999)) (node (lf 1728595) (lf 1130534359494672422) (lf 1728595) (lf 1728595)) (node (lf 16577880275) (lf 8560181053094384680996) (lf 16577880275) (lf 16577880275))) (node (node (lf 82814444134824463330082835) (lf 810742501865848876) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 65424767508519) (lf 138553498501216) (lf 65424767508519) (lf 65424767508519)) (node (lf 1777877) (lf 1071975468972752984) (lf 1777877) (lf 1777877)) (lf 8389566573)) (node (node (lf 1269907) (lf 1135023662652096579) (lf 1269907) (lf 1269907)) (node (lf 4094074909) (lf 9371909871923351961676) (lf 4094074909) (lf 4094074909)) (node (lf 6510288977) (lf 6493992581253686394892) (lf 6510288977) (lf 6510288977)) (lf 3473695)) (node (node (lf 1035927981531652258) (lf 1135007169977434128) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12027736550504384708614) (lf 85221681266702) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15503777959) (lf 9076536755975767752724) (lf 15503777959) (lf 15503777959)) (lf 3391835))))) (node (node (node (node (node (lf 286725) (lf 3408225) (lf 286725) (lf 286725)) (node (lf 3154485291) (lf 1144019866924613648) (lf 3154485291) (lf 3154485291)) (node (lf 15503909063) (lf 1130534357884059662) (lf 15503909063) (lf 15503909063)) (node (lf 1925227) (lf 972858889278717972) (lf 1925227) (lf 1925227))) (node (node (lf 1140924421) (lf 819740898585133084) (lf 1140924421) (lf 1140924421)) (node (lf 1450033) (lf 9297942726354516951070) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 891809493645049904) (lf 14430134419) (lf 14430134419)) (node (lf 68727329169461) (lf 1071946878650286116) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14161207443) (lf 954857689941966892) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 7822230229749414133804) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778315) (lf 1130534363923857512) (lf 778315) (lf 778315)) (lf 1139548161054703804)) (node (node (lf 10478164998020038606868) (lf 1144031961552699459) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953559221) (lf 9372081014206750490710) (lf 12953559221) (lf 12953559221)) (node (lf 827459) (lf 7969732107153134878732) (lf 827459) (lf 827459)) (lf 3227941))) (node (node (node (lf 1597579) (lf 3211639) (lf 1597579) (lf 1597579)) (node (lf 90673421238059478307651596) (lf 9297870667660967264284) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 127557845958792) (lf 1062934734143586324) (lf 127557845958792) (lf 127557845958792)) (node (lf 139104127590573) (lf 792716003158392854) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 81000834017446539126980612) (lf 10940039198) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12886352044) (lf 9298077834343338311710) (lf 12886352044) (lf 12886352044)) (node (lf 134704738771093) (lf 101165472284728) (lf 134704738771093) (lf 134704738771093)) (node (lf 139104664461493) (lf 1062946276331094064) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 954848892909928580) (lf 864790095440904244) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653869361651925142) (lf 9371756733043346669614) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056395) (lf 7969624018563054534664) (lf 2056395) (lf 2056395)) (lf 1040449)) (node (node (lf 12819095703) (lf 954848888546885648) (lf 12819095703) (lf 12819095703)) (node (lf 4228243487) (lf 85221278613512) (lf 4228243487) (lf 4228243487)) (node (lf 1990819) (lf 1062926485121794060) (lf 1990819) (lf 1990819)) (lf 3424565))) (node (node (node (lf 10000343173) (lf 86865915133968) (lf 10000343173) (lf 10000343173)) (node (lf 8707709976289488486540) (lf 9371729701549977747484) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827939107644646129676) (lf 1107970730551590934) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040911023) (lf 6494001601647080685604) (lf 16040911023) (lf 16040911023))) (node (node (lf 81604190059559036492267526) (lf 1134993975838007326) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 93089501971846011145191444) (lf 138550143057966) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 103367511405016791359471638) (lf 1071964473856475204) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16577650871) (lf 972886377069412422) (lf 16577650871) (lf 16577650871))) (node (node (lf 118209782145171) (lf 1135007172595253302) (lf 118209782145171) (lf 118209782145171)) (node (lf 499755) (lf 9298023803242437673012) (lf 499755) (lf 499755)) (node (lf 16980386013) (lf 8560081958509419560968) (lf 16980386013) (lf 16980386013)) (lf 3178761)) (node (node (lf 15033958556) (lf 13690830864) (lf 15033958556) (lf 15033958556)) (node (lf 12953575601) (lf 738675560435449868) (lf 12953575601) (lf 12953575601)) (node (lf 16443613413) (lf 7305649321597894688782) (lf 16443613413) (lf 16443613413)) (lf 3342661))) (node (node (node (lf 2617368583) (lf 123156241842192) (lf 2617368583) (lf 2617368583)) (node (lf 131403519221931) (lf 9298077833243826683932) (lf 131403519221931) (lf 131403519221931)) (node (lf 130856783528134) (lf 1130511269750145062) (lf 130856783528134) (lf 130856783528134)) (node (lf 892977) (lf 828752496758816804) (lf 892977) (lf 892977))) (node (node (lf 44533509398543) (lf 15033720928) (lf 44533509398543) (lf 44533509398543)) (node (lf 134702859460757) (lf 117661435084876) (lf 134702859460757) (lf 134702859460757)) (node (lf 53332287348821) (lf 129752774836304) (lf 53332287348821) (lf 53332287348821)) (lf 135256306548920)) (node (node (lf 5972860937) (lf 954875276826345539) (lf 5972860937) (lf 5972860937)) (node (lf 1466523) (lf 9371864829330008408128) (lf 1466523) (lf 1466523)) (node (lf 1843423) (lf 7231790286609372577804) (lf 1843423) (lf 1843423)) (lf 3424537)) (node (node (lf 810742502000967812) (lf 918829986595848208) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 11953868503918561476612) (lf 1071941932861472780) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7986798631) (lf 7969669061156398088212) (lf 7986798631) (lf 7986798631)) (lf 3424597)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162467) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15772000427) (lf 1135019264605519888) (lf 15772000427) (lf 15772000427)) (node (lf 13356277897) (lf 747682760227078164) (lf 13356277897) (lf 13356277897)) (node (lf 16040943819) (lf 8707908119275567382548) (lf 16040943819) (lf 16040943819))) (node (node (lf 1006739467) (lf 918820090991370268) (lf 1006739467) (lf 1006739467)) (node (lf 35737416622097) (lf 7896017198347805163550) (lf 35737416622097) (lf 35737416622097)) (node (lf 48933972254741) (lf 972874286937866288) (lf 48933972254741) (lf 48933972254741)) (node (lf 16980549875) (lf 8707836070477622345764) (lf 16980549875) (lf 16980549875))) (node (node (lf 1946329107) (lf 1144008874291871788) (lf 1946329107) (lf 1946329107)) (node (lf 101717107957927) (lf 7527136367765052981292) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827037) (lf 1071986464089030764) (lf 1827037) (lf 1827037)) (lf 2089087)) (node (node (lf 12684861589) (lf 1144037461594194016) (lf 12684861589) (lf 12684861589)) (node (lf 12685058221) (lf 698136016694919176) (lf 12685058221) (lf 12685058221)) (node (lf 106994141370981130044981282) (lf 9076536751577721241612) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211559))) (node (node (node (lf 1089541) (lf 3342711) (lf 1089541) (lf 1089541)) (node (lf 130304007577771) (lf 117658213859356) (lf 130304007577771) (lf 130304007577771)) (node (lf 1925323) (lf 1130537656821645332) (lf 1925323) (lf 1925323)) (node (lf 1135037413930598572) (lf 8781442895090918227990) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 112711552835717) (lf 810734798842003486) (lf 112711552835717) (lf 112711552835717)) (node (lf 12148170899) (lf 9371909846634584522782) (lf 12148170899) (lf 12148170899)) (node (lf 9003002018649834406036) (lf 1062950677531951160) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 69826975260759) (lf 8781695110963702595632) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 954862087519248516) (lf 1135006073083625524) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1515577) (lf 9371810776238875213870) (lf 1515577) (lf 1515577)) (node (lf 6510321749) (lf 6493920521460625080328) (lf 6510321749) (lf 6510321749)) (lf 8389402689)) (node (node (lf 14966841503) (lf 810734797835190288) (lf 14966841503) (lf 14966841503)) (node (lf 12953575599) (lf 1130531058946473992) (lf 12953575599) (lf 12953575599)) (node (lf 7852597349) (lf 6051198666989325418510) (lf 7852597349) (lf 7852597349)) (lf 3359035))) (node (node (node (lf 11074117765) (lf 94562496643088) (lf 11074117765) (lf 11074117765)) (node (lf 26941189316623) (lf 9297969746852769595420) (lf 26941189316623) (lf 26941189316623)) (node (lf 121509793800333) (lf 882795697320525860) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449976913) (lf 747687703466000420) (lf 7449976913) (lf 7449976913))) (node (node (lf 9961448981879765196806) (lf 11678277678) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 101716973740197) (lf 138550545711156) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441649815) (lf 138001997496390) (lf 119311441649815) (lf 119311441649815)) (node (lf 9372058511608756486326) (lf 1071975465952673872) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 963857191810515078) (lf 918839882200670272) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 417835) (lf 9371900851529957670964) (lf 417835) (lf 417835)) (node (lf 14832803997) (lf 8707745983091911983112) (lf 14832803997) (lf 14832803997)) (lf 3326217)) (node (node (lf 417827) (lf 16912449552) (lf 417827) (lf 417827)) (node (lf 12953526449) (lf 1130500272888872972) (lf 12953526449) (lf 12953526449)) (node (lf 16443547813) (lf 8781388847497343172622) (lf 16443547813) (lf 16443547813)) (lf 3260743))) (node (node (node (lf 4765048839) (lf 139648916504592) (lf 4765048839) (lf 4765048839)) (node (lf 131404458762415) (lf 9372080982320913285148) (lf 131404458762415) (lf 131404458762415)) (node (lf 130856783495310) (lf 137999850012710) (lf 130856783495310) (lf 130856783495310)) (node (lf 7047094321) (lf 882795692287361060) (lf 7047094321) (lf 7047094321))) (node (node (lf 44533509398537) (lf 16912449603) (lf 44533509398537) (lf 44533509398537)) (node (lf 9002857885867424759956) (lf 117661971955796) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1549291054346977364) (lf 138005084799056) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 1024123)) (node (node (lf 1261056277933621256) (lf 1008918473160097859) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 2056347) (lf 9298122889031309770816) (lf 2056347) (lf 2056347)) (node (lf 17114587351) (lf 6051207673089068548108) (lf 17114587351) (lf 17114587351)) (lf 3440925)) (node (node (lf 1368103) (lf 918833285130780688) (lf 1368103) (lf 1368103)) (node (lf 15369609413) (lf 698140415144149006) (lf 15369609413) (lf 15369609413)) (node (lf 15638257863) (lf 7231862348601457147924) (lf 15638257863) (lf 15638257863)) (lf 3408215)))) (node (node (node (node (lf 1335429) (lf 3260777) (lf 1335429) (lf 1335429)) (node (lf 26941055131685) (lf 1135023662652096528) (lf 26941055131685) (lf 26941055131685)) (node (lf 15638143173) (lf 882790749048438804) (lf 15638143173) (lf 15638143173)) (node (lf 8389501035) (lf 7231862349700968775702) (lf 8389501035) (lf 8389501035))) (node (node (lf 7453250302387237781643) (lf 954870333855924252) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4362477613) (lf 9297978755151535980574) (lf 4362477613) (lf 4362477613)) (node (lf 102762089264516544363790356) (lf 1062946279485440048) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104664576181) (lf 8781695104366632828964) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3557007381) (lf 918829992434565166) (lf 3557007381) (lf 3557007381)) (node (lf 135802102669479) (lf 9298077842039919706156) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810587) (lf 1108015261108060268) (lf 1810587) (lf 1810587)) (lf 1148555360443678910)) (node (node (lf 121506572181645) (lf 1144052852273938499) (lf 121506572181645) (lf 121506572181645)) (node (lf 16980091053) (lf 738675560167014408) (lf 16980091053) (lf 16980091053)) (node (lf 1876131) (lf 8707655913298387664908) (lf 1876131) (lf 1876131)) (lf 3375405))) (node (node (node (lf 4630585349) (lf 3391869) (lf 4630585349) (lf 4630585349)) (node (lf 130304007577765) (lf 6641602571436743295004) (lf 130304007577765) (lf 130304007577765)) (node (lf 42336231399437) (lf 792718756635082774) (lf 42336231399437) (lf 42336231399437)) (node (lf 1135037413527748780) (lf 8707745990788493377558) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 918828891447050372) (lf 918823944785068062) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8929043885775664726162) (lf 112161729380396) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1761367) (lf 891820488761327684) (lf 1761367) (lf 1761367)) (node (lf 17114783987) (lf 1044936275599687736) (lf 17114783987) (lf 17114783987))) (node (node (lf 5838725143) (lf 918834390481076278) (lf 5838725143) (lf 5838725143)) (node (lf 4362543157) (lf 9371900848231422787630) (lf 4362543157) (lf 4362543157)) (node (lf 6241820749) (lf 9002677715489687502856) (lf 6241820749) (lf 6241820749)) (lf 3195139)) (node (node (lf 15100797085) (lf 963857187447488528) (lf 15100797085) (lf 15100797085)) (node (lf 12819292319) (lf 1130534357481406472) (lf 12819292319) (lf 12819292319)) (node (lf 7315693605) (lf 6124994650483552600078) (lf 7315693605) (lf 7315693605)) (lf 3350935))) (node (node (node (lf 13221798021) (lf 100066497314832) (lf 13221798021) (lf 13221798021)) (node (lf 34637770711055) (lf 9297978754052024352796) (lf 34637770711055) (lf 34637770711055)) (node (lf 1062962225558880396) (lf 137999715794980) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7449944113) (lf 7231916400593078714404) (lf 7449944113) (lf 7449944113))) (node (node (lf 11745222791) (lf 12886237248) (lf 11745222791) (lf 11745222791)) (node (lf 134702322573477) (lf 138550679928886) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804116066455) (lf 1130533262130511942) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577798329) (lf 8707908156658962727000) (lf 16577798329) (lf 16577798329))) (node (node (lf 7896026205551422750854) (lf 963875879145463872) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1548459) (lf 9298023804341949300790) (lf 1548459) (lf 1548459)) (node (lf 1826911) (lf 1071931485487497224) (lf 1826911) (lf 1826911)) (lf 3211535)) (node (node (lf 1466531) (lf 864785690750451728) (lf 1466531) (lf 1466531)) (node (lf 614467) (lf 1130512367516958732) (lf 614467) (lf 614467)) (node (lf 7449944167) (lf 8560081961807954444302) (lf 7449944167) (lf 7449944167)) (lf 3440973))) (node (node (node (lf 13355786375) (lf 10940022812) (lf 13355786375) (lf 13355786375)) (node (lf 131403384971407) (lf 117658348077086) (lf 131403384971407) (lf 131403384971407)) (node (lf 5436448785) (lf 1062940781927301158) (lf 5436448785) (lf 5436448785)) (node (lf 16577896691) (lf 9076680879959936892964) (lf 16577896691) (lf 16577896691))) (node (node (lf 10035389090457605734408) (lf 17047249022) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1499191) (lf 123159664394326) (lf 1499191) (lf 1499191)) (node (lf 1777879) (lf 1130531064315183192) (lf 1777879) (lf 1777879)) (lf 2056435)) (node (node (lf 221203) (lf 963886874261880899) (lf 221203) (lf 221203)) (node (lf 4362575917) (lf 9372081002112122585152) (lf 4362575917) (lf 4362575917)) (node (lf 17114587295) (lf 7969669056758351577100) (lf 17114587295) (lf 17114587295)) (lf 3359007)) (node (node (lf 88859811120685952352403462) (lf 864791188308672528) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1468220762288046086) (lf 792718756098211854) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 16040911015) (lf 8560027921910960783380) (lf 16040911015) (lf 16040911015)) (lf 3178841)))) (node (node (node (node (lf 1335431) (lf 3457393) (lf 1335431) (lf 1335431)) (node (lf 59926672416781) (lf 1144052852273938448) (lf 59926672416781) (lf 59926672416781)) (node (lf 127557845958852) (lf 972862741596012564) (lf 127557845958852) (lf 127557845958852)) (node (lf 139104127639757) (lf 8560027923010472411158) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 42333143965709) (lf 1134996726765027356) (lf 42333143965709) (lf 42333143965709)) (node (lf 105564995961004) (lf 9298023791147809767454) (lf 105564995961004) (lf 105564995961004)) (node (lf 117112149942421) (lf 1098975076504469552) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443547861) (lf 9076861025044543668262) (lf 16443547861) (lf 16443547861))) (node (node (lf 99516339626131) (lf 1135002774548742190) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015642742935) (lf 9372080991117006307372) (lf 105015642742935) (lf 105015642742935)) (node (lf 1826971) (lf 5534653800828964536328) (lf 1826971) (lf 1826971)) (lf 1040509)) (node (node (lf 10551960965571011592206) (lf 810733698323546128) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362592287) (lf 828747552714588168) (lf 4362592287) (lf 4362592287)) (node (lf 1990891) (lf 8707691942095406694412) (lf 1990891) (lf 1990891)) (lf 3457327))) (node (node (node (lf 2483200005) (lf 3359103) (lf 2483200005) (lf 2483200005)) (node (lf 130303739076749) (lf 7822194192156302082076) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551661581) (lf 1044920335768289302) (lf 59928551661581) (lf 59928551661581)) (node (lf 140203773485231) (lf 8707836062781040951318) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1171471) (lf 963857187447791646) (lf 1171471) (lf 1171471)) (node (lf 31339638464533) (lf 100067235512366) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426780905495) (lf 1044942876092203076) (lf 65426780905495) (lf 65426780905495)) (node (lf 17114783959) (lf 9076861034940148318264) (lf 17114783959) (lf 17114783959))) (node (node (lf 47832447049751) (lf 954863182198366262) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953526453) (lf 9372080992216517935150) (lf 12953526453) (lf 12953526453)) (node (lf 6241755165) (lf 7969669054559328321544) (lf 6241755165) (lf 6241755165)) (lf 3350935)) (node (node (lf 15033680028) (lf 11677319184) (lf 15033680028) (lf 15033680028)) (node (lf 17114325151) (lf 698139315498287116) (lf 17114325151) (lf 17114325151)) (node (lf 15906709733) (lf 6125057700878335901710) (lf 15906709733) (lf 15906709733)) (lf 3178821))) (node (node (node (lf 1543577607) (lf 112163272884240) (lf 1543577607) (lf 1543577607)) (node (lf 91277957943850287122169870) (lf 9298023790048298139676) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13624729743) (lf 1071946881670430756) (lf 13624729743) (lf 13624729743)) (node (lf 893033) (lf 8560081973902582349860) (lf 893033) (lf 893033))) (node (node (lf 26939175854093) (lf 14228414548) (lf 26939175854093) (lf 26939175854093)) (node (lf 101716973625493) (lf 123158187999296) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076770979996205891734) (lf 118757658394704) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16443449529) (lf 9076897092324469669996) (lf 16443449529) (lf 16443449529))) (node (node (lf 3825393673) (lf 1135014321366990912) (lf 3825393673) (lf 3825393673)) (node (lf 1564843) (lf 9371954895824997842998) (lf 1564843) (lf 1564843)) (node (lf 8523604055) (lf 6051198665889813790732) (lf 8523604055) (lf 8523604055)) (lf 3457297)) (node (node (lf 10773348923200854310916) (lf 1135001672419213328) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1663171) (lf 1044920335097200652) (lf 1663171) (lf 1663171)) (node (lf 7986864231) (lf 6051207677487115059220) (lf 7986864231) (lf 7986864231)) (lf 3211601))) (node (node (node (lf 11208417415) (lf 783715955829489692) (lf 11208417415) (lf 11208417415)) (node (lf 7010555477762724118670) (lf 6641602572536254922782) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5839167571) (lf 828759098861748272) (lf 5839167571) (lf 5839167571)) (node (lf 16577880243) (lf 8781541981979301953572) (lf 16577880243) (lf 16577880243))) (node (node (lf 10134659219) (lf 819749701120606252) (lf 10134659219) (lf 10134659219)) (node (lf 65424767508503) (lf 139653010145376) (lf 65424767508503) (lf 65424767508503)) (node (lf 1843417) (lf 1130534362850115672) (lf 1843417) (lf 1843417)) (lf 114852565098911132447113276)) (node (node (lf 1269899) (lf 1144030864524427348) (lf 1269899) (lf 1269899)) (node (lf 8389107765) (lf 9372081008709192351820) (lf 8389107765) (lf 8389107765)) (node (lf 12986944728738600517712) (lf 6789140486433576091660) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3490079)) (node (node (lf 1035923583015338118) (lf 1144014369366392848) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1761479) (lf 1044920335231418382) (lf 1761479) (lf 1761479)) (node (lf 1908841) (lf 7969786154746709934100) (lf 1908841) (lf 1908841)) (lf 3440987))))) (node (node (node (node (node (lf 548869) (lf 3440993) (lf 548869) (lf 548869)) (node (lf 3020251147) (lf 954875276826345488) (lf 3020251147) (lf 3020251147)) (node (lf 14430036103) (lf 675621316220600340) (lf 14430036103) (lf 14430036103)) (node (lf 16040960235) (lf 1044916484390387732) (lf 16040960235) (lf 16040960235))) (node (node (lf 1188959098322862084) (lf 878301993364799516) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 35737416622125) (lf 6715425577628246376478) (lf 35737416622125) (lf 35737416622125)) (node (lf 8929188018558074372242) (lf 1130512369932877872) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13724936101522781798484) (lf 1098968476817162276) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14161436819) (lf 963864884029186092) (lf 14161436819) (lf 14161436819)) (node (lf 93696104703966975552176150) (lf 7896017206044386557996) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1007711) (lf 1099005862830047336) (lf 1007711) (lf 1007711)) (lf 1139548161054572732)) (node (node (lf 10478164998020038606860) (lf 1144031966183538774) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953559213) (lf 9372081019704308629600) (lf 12953559213) (lf 12953559213)) (node (lf 827427) (lf 8560027917512914272268) (lf 827427) (lf 827427)) (lf 3309861))) (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (node (lf 90673421238059478307602444) (lf 9371657643955939688476) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 127557845942408) (lf 1130533258775068692) (lf 127557845942408) (lf 127557845942408)) (node (lf 130307497500845) (lf 7969786155846221561878) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 95118293049483) (lf 774708756708950046) (lf 95118293049483) (lf 95118293049483)) (node (lf 1466419) (lf 9371864810638310735902) (lf 1466419) (lf 1466419)) (node (lf 134704470204565) (lf 138001057972280) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664330421) (lf 1071953475720052784) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 954862087519248530) (lf 918833290969448500) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 9076626847213796245654) (lf 7896026214343152943150) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1663131) (lf 8707493781512778776584) (lf 1663131) (lf 1663131)) (lf 8523620417)) (node (node (lf 14966579351) (lf 1134992876326060048) (lf 14966579351) (lf 14966579351)) (node (lf 8523341871) (lf 137997836746760) (lf 8523341871) (lf 8523341871)) (node (lf 8929278100447367282850) (lf 8707836057283482812428) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359031))) (node (node (node (lf 11074084997) (lf 1335312) (lf 11074084997) (lf 11074084997)) (node (lf 8707709974640019669132) (lf 7084360458003596869660) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886871749) (lf 747687708499165220) (lf 130305886871749) (lf 130305886871749)) (node (lf 17114718383) (lf 6789149506826970382372) (lf 17114718383) (lf 17114718383))) (node (node (lf 9961376916589078724614) (lf 1144003926154002462) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 93091568025198314593337380) (lf 139649654702126) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103367511432038939215052822) (lf 1130534361507938372) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140204310421687) (lf 9076861042636729712710) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 118208171532423) (lf 1135007169977540662) (lf 118208171532423) (lf 118208171532423)) (node (lf 1007677) (lf 9371810779537410097204) (lf 1007677) (lf 1007677)) (node (lf 15101304989) (lf 7969822176946659196936) (lf 15101304989) (lf 15101304989)) (lf 3211529)) (node (node (lf 303139) (lf 14227767312) (lf 303139) (lf 303139)) (node (lf 106115557171377) (lf 1130493675819008012) (lf 106115557171377) (lf 106115557171377)) (node (lf 15906676933) (lf 738668409583337486) (lf 15906676933) (lf 15906676933)) (lf 3162439))) (node (node (node (lf 4764852231) (lf 123151745310736) (lf 4764852231) (lf 4764852231)) (node (lf 105015240155303) (lf 9371864809538799108124) (lf 105015240155303) (lf 105015240155303)) (node (lf 122059348295822) (lf 891803996086911014) (lf 122059348295822) (lf 122059348295822)) (node (lf 7315529777) (lf 7969822192339821985828) (lf 7315529777) (lf 7315529777))) (node (node (lf 26939175837705) (lf 15033172035) (lf 26939175837705) (lf 26939175837705)) (node (lf 134702322458773) (lf 123158993305676) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973401685) (lf 138004547862608) (lf 5973401685) (lf 5973401685)) (lf 1108019664322756792)) (node (node (lf 5973155861) (lf 954875284275494988) (lf 5973155861) (lf 5973155861)) (node (lf 2056371) (lf 7896161332227578953792) (lf 2056371) (lf 2056371)) (node (lf 17114603743) (lf 666609716033650700) (lf 17114603743) (lf 17114603743)) (lf 3473689)) (node (node (lf 1026919682631049378) (lf 1135002771930857488) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 11953940561512599404548) (lf 1130534357749841932) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 6912794663) (lf 6125057704176870785044) (lf 6912794663) (lf 6912794663)) (lf 3473749)))) (node (node (node (node (lf 1106053) (lf 3195235) (lf 1106053) (lf 1106053)) (node (lf 15772016811) (lf 1144026463994478608) (lf 15772016811) (lf 15772016811)) (node (lf 15638143175) (lf 1130494775867523092) (lf 15638143175) (lf 15638143175)) (node (lf 16040943787) (lf 9076861015148939018260) (lf 16040943787) (lf 16040943787))) (node (node (lf 9597722763) (lf 918841536836894748) (lf 9597722763) (lf 9597722763)) (node (lf 4362477615) (lf 7084369466302363254814) (lf 4362477615) (lf 4362477615)) (node (lf 64327403610133) (lf 1130522265537675312) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443662549) (lf 8781623046772594769956) (lf 16443662549) (lf 16443662549))) (node (node (lf 5704425491) (lf 810743601377476654) (lf 5704425491) (lf 5704425491)) (node (lf 105015777091751) (lf 7896071249239915102252) (lf 105015777091751) (lf 105015777091751)) (node (lf 1810643) (lf 1130534364192292972) (lf 1810643) (lf 1810643)) (lf 8523800687)) (node (node (lf 14832345237) (lf 1144037459110920259) (lf 14832345237) (lf 14832345237)) (node (lf 12685058205) (lf 698139315229851656) (lf 12685058205) (lf 12685058205)) (node (lf 1892581) (lf 792710505600253964) (lf 1892581) (lf 1892581)) (lf 3227943))) (node (node (node (lf 872488965) (lf 3449251) (lf 872488965) (lf 872488965)) (node (lf 130303739125901) (lf 123155772080156) (lf 130303739125901) (lf 130303739125901)) (node (lf 1663115) (lf 1130538756333289492) (lf 1663115) (lf 1663115)) (node (lf 1067481769849749676) (lf 828744800177422358) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 112711552966797) (lf 819744752982736926) (lf 112711552966797) (lf 112711552966797)) (node (lf 16308936883) (lf 9372080983420424912926) (lf 16308936883) (lf 16308936883)) (node (lf 9002984002601856041108) (lf 1130533261190987832) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 69826975260727) (lf 9076861030542101807152) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1237015) (lf 1144013272338382900) (lf 1237015) (lf 1237015)) (node (lf 35737953558581) (lf 9298077843139431333934) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510321741) (lf 6789068426640514777096) (lf 6510321741) (lf 6510321741)) (lf 794689)) (node (node (lf 105014031999119) (lf 819741997224149008) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953575583) (lf 1062934733338279944) (lf 12953575583) (lf 12953575583)) (node (lf 7047258181) (lf 6493920524759159963662) (lf 7047258181) (lf 7047258181)) (lf 3391803))) (node (node (node (lf 13221601413) (lf 107213926793232) (lf 13221601413) (lf 13221601413)) (node (lf 61026184060967) (lf 9371756723147742019612) (lf 61026184060967) (lf 61026184060967)) (node (lf 130305886822541) (lf 891802896575283236) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449976881) (lf 7969741127546529169444) (lf 7449976881) (lf 7449976881))) (node (node (lf 9961448981879698046982) (lf 13087653934) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 101716973740181) (lf 139650057355316) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804250415255) (lf 1044943975603830854) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577896681) (lf 1062977062656868432) (lf 16577896681) (lf 16577896681))) (node (node (lf 963870386419851410) (lf 954868685058244672) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 94905178124558540946620442) (lf 9372080995515052818484) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16980353229) (lf 972852292208951304) (lf 16980353229) (lf 16980353229)) (lf 3195149)) (node (node (lf 1351843) (lf 17046683664) (lf 1351843) (lf 1351843)) (node (lf 869299194305118384) (lf 828747552983023628) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15369543845) (lf 9002749776382260445198) (lf 15369543845) (lf 15369543845)) (lf 3293511))) (node (node (node (lf 9597689991) (lf 139646432993296) (lf 9597689991) (lf 9597689991)) (node (lf 131403519221903) (lf 94568603549726) (lf 131403519221903) (lf 131403519221903)) (node (lf 1071978770662473870) (lf 972868789379727398) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 663601) (lf 7969876235535350530084) (lf 663601) (lf 663601))) (node (node (lf 10035244958226898321416) (lf 16913031292) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 9002839869819446395028) (lf 123159530176596) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14564384981) (lf 135250333057104) (lf 14564384981) (lf 14564384981)) (lf 1040507)) (node (node (lf 1269787) (lf 1008918479804039244) (lf 1269787) (lf 1269787)) (node (lf 9224227824150015983770) (lf 9371909865326282195008) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14967038111) (lf 6493929530858903093260) (lf 14967038111) (lf 14967038111)) (lf 3473693)) (node (node (lf 10846928735012479320070) (lf 954862082686615568) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15369674949) (lf 738675560569667598) (lf 15369674949) (lf 15369674949)) (node (lf 15638257831) (lf 7305649324896429572116) (lf 15638257831) (lf 15638257831)) (lf 3424599)))) (node (node (node (node (lf 1597573) (lf 3309929) (lf 1597573) (lf 1597573)) (node (lf 24741897609229) (lf 1144030862041055248) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564237449) (lf 1130512368053829652) (lf 14564237449) (lf 14564237449)) (node (lf 8389501005) (lf 7305649325995941199894) (lf 8389501005) (lf 8389501005))) (node (node (lf 1155085) (lf 963856087936163868) (lf 1155085) (lf 1155085)) (node (lf 3288702993) (lf 9371765731446508404766) (lf 3288702993) (lf 3288702993)) (node (lf 102762974726248130400632852) (lf 1130533260654116912) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16980549861) (lf 9003056033251550101540) (lf 16980549861) (lf 16980549861))) (node (node (lf 5704491029) (lf 954858789453594670) (lf 5704491029) (lf 5704491029)) (node (lf 135802102669463) (lf 9371864818334892130348) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827027) (lf 1130538762238869612) (lf 1827027) (lf 1827027)) (lf 1148555360443547838)) (node (node (lf 8117414155484147122316) (lf 711654505045000208) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 16980091037) (lf 747682759421771784) (lf 16980091037) (lf 16980091037)) (node (lf 1925351) (lf 7231952416195958210572) (lf 1925351) (lf 1925351)) (lf 3391789))) (node (node (node (lf 1409392645) (lf 3416479) (lf 1409392645) (lf 1409392645)) (node (lf 103915728511117) (lf 6715389547731715719196) (lf 103915728511117) (lf 103915728511117)) (node (lf 59928820162629) (lf 882790749182656534) (lf 59928820162629) (lf 59928820162629)) (node (lf 1957999) (lf 972859988790345750) (lf 1957999) (lf 1957999))) (node (node (lf 918828892453707914) (lf 918821190502998046) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1482805) (lf 116559775957036) (lf 1482805) (lf 1482805)) (node (lf 65426915254343) (lf 107762542051396) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577880279) (lf 1062950674377605176) (lf 16577880279) (lf 16577880279))) (node (node (lf 5838921751) (lf 918834384642531382) (lf 5838921751) (lf 5838921751)) (node (lf 106115288719541) (lf 9298122879135705120814) (lf 106115288719541) (lf 106115288719541)) (node (lf 8389369941) (lf 6493929528659879837704) (lf 8389369941) (lf 8389369941)) (lf 3219847)) (node (node (lf 15101075615) (lf 1134993975837704208) (lf 15101075615) (lf 15101075615)) (node (lf 17114325175) (lf 1098963530357309448) (lf 17114325175) (lf 17114325175)) (node (lf 7852564549) (lf 6493929531958414721038) (lf 7852564549) (lf 7852564549)) (lf 3375425))) (node (node (node (lf 7231862348606289805445) (lf 107214597963792) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 61026049777679) (lf 7527136358968959959068) (lf 61026049777679) (lf 61026049777679)) (node (lf 1062970472097464460) (lf 972867689868099620) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 909393) (lf 7305703376888051138596) (lf 909393) (lf 909393))) (node (node (lf 11745353871) (lf 13690830883) (lf 11745353871) (lf 11745353871)) (node (lf 134702322573461) (lf 139650191573046) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076798002144061571270) (lf 1071965573368102982) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577667257) (lf 9076861052532334362712) (lf 16577667257) (lf 16577667257))) (node (node (lf 1543675913) (lf 1008911876090257472) (lf 1543675913) (lf 1543675913)) (node (lf 1548443) (lf 7896125297933001785398) (lf 1548443) (lf 1548443)) (node (lf 6510338135) (lf 9076861008551869251592) (lf 6510338135) (lf 6510338135)) (lf 3244303)) (node (node (lf 1351717) (lf 918828887084204048) (lf 1351717) (lf 1351717)) (node (lf 680003) (lf 85221547048972) (lf 680003) (lf 680003)) (node (lf 7986815079) (lf 972855590743834638) (lf 7986815079) (lf 7986815079)) (lf 3457357))) (node (node (node (lf 10134610055) (lf 10469531676) (lf 10134610055) (lf 10134610055)) (node (lf 131404458746023) (lf 123155906297886) (lf 131404458746023) (lf 131404458746023)) (node (lf 6510223377) (lf 1130533259983028262) (lf 6510223377) (lf 6510223377)) (node (lf 16443662547) (lf 891802891542118436) (lf 16443662547) (lf 16443662547))) (node (node (lf 1204243) (lf 783720904101576748) (lf 1204243) (lf 1204243)) (node (lf 31339772796967) (lf 138552827412566) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101272277) (lf 1062968269717995608) (lf 15101272277) (lf 15101272277)) (lf 2056427)) (node (node (lf 1286299) (lf 963886881576763476) (lf 1286299) (lf 1286299)) (node (lf 4362575901) (lf 9298113888429124780108) (lf 4362575901) (lf 4362575901)) (node (lf 1843297) (lf 8707538819708075819020) (lf 1843297) (lf 1843297)) (lf 3408159)) (node (node (lf 127005875364007) (lf 918834384642424848) (lf 127005875364007) (lf 127005875364007)) (node (lf 1468229558381068294) (lf 882790748645785614) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 16577781959) (lf 8707601874500905631764) (lf 16577781959) (lf 16577781959)) (lf 3277145)))) (node (node (node (node (lf 1597575) (lf 3482023) (lf 1597575) (lf 1597575)) (node (lf 59926403915789) (lf 86871887822876) (lf 59926403915789) (lf 59926403915789)) (node (lf 118760544960648) (lf 1130522263658627092) (lf 118760544960648) (lf 118760544960648)) (node (lf 139104127639725) (lf 8707601875600417259542) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 42334217707533) (lf 1134992876326379548) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879694508) (lf 9371810767442782191646) (lf 11879694508) (lf 11879694508)) (node (lf 121510599237781) (lf 1130537658700693552) (lf 121510599237781) (lf 121510599237781)) (node (lf 16443547829) (lf 882802289357127728) (lf 16443547829) (lf 16443547829))) (node (node (lf 99516339626117) (lf 1135002771931029550) (lf 99516339626117) (lf 99516339626117)) (node (lf 135801968320663) (lf 7084360467899201519662) (lf 135801968320663) (lf 135801968320663)) (node (lf 1728715) (lf 6789032397843495747592) (lf 1728715) (lf 1728715)) (lf 8523849825)) (node (node (lf 10551960982613777399830) (lf 819740897712504848) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4228309039) (lf 882790748243132424) (lf 4228309039) (lf 4228309039)) (node (lf 1925315) (lf 7969876222341210996748) (lf 1925315) (lf 1925315)) (lf 3506479))) (node (node (node (lf 4630683653) (lf 3383707) (lf 4630683653) (lf 4630683653)) (node (lf 6936768500368374268044) (lf 9371720694350722990108) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827939109294114947140) (lf 1062934734277804054) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943791) (lf 8707908120375079010326) (lf 16040943791) (lf 16040943791))) (node (node (lf 25839664226315) (lf 1008895937332641822) (lf 25839664226315) (lf 25839664226315)) (node (lf 64325255864357) (lf 105564793733166) (lf 64325255864357) (lf 64325255864357)) (node (lf 103367511432038939215151174) (lf 1130531062973005892) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17114783927) (lf 972885277557784644) (lf 17114783927) (lf 17114783927))) (node (node (lf 84023517546408279781031942) (lf 954870335600754742) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105565532897460) (lf 7527136372163099492404) (lf 105565532897460) (lf 105565532897460)) (node (lf 8389369885) (lf 738665111048454152) (lf 8389369885) (lf 8389369885)) (lf 3449251)) (node (node (lf 123158188507292) (lf 12080021520) (lf 123158188507292) (lf 123158188507292)) (node (lf 1581121) (lf 666609718919331852) (lf 1581121) (lf 1581121)) (node (lf 16443580645) (lf 6493992582353198022670) (lf 16443580645) (lf 16443580645)) (lf 3195205))) (node (node (node (lf 2617319431) (lf 116561319460880) (lf 2617319431) (lf 2617319431)) (node (lf 91277957943850287122137102) (lf 9371810766343270563868) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16040681615) (lf 792724804284579878) (lf 16040681615) (lf 16040681615)) (node (lf 7315726417) (lf 9002803831672416895012) (lf 7315726417) (lf 7315726417))) (node (node (lf 44531361898509) (lf 14228676692) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702591025317) (lf 138551351017536) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002144061472918) (lf 138003205521488) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 15638143161)) (node (node (lf 5972877321) (lf 1144019869408149568) (lf 5972877321) (lf 5972877321)) (node (lf 1564827) (lf 7822338327135587500096) (lf 1564827) (lf 1564827)) (node (lf 6376054815) (lf 6124985642184786214924) (lf 6376054815) (lf 6376054815)) (lf 3358995)) (node (node (lf 10773348927598900822020) (lf 1144008871808172048) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1728707) (lf 1130531059214909452) (lf 1728707) (lf 1728707)) (node (lf 7449927751) (lf 6493929535256949604372) (lf 7449927751) (lf 7449927751)) (lf 3244369))) (node (node (node (lf 13355901063) (lf 810737553593761820) (lf 13355901063) (lf 13355901063)) (node (lf 8781505959783715651750) (lf 7527046288075924013086) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430150867) (lf 1130504673351368752) (lf 14430150867) (lf 14430150867)) (node (lf 16309182643) (lf 972867685371740196) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013707411) (lf 864785690951942188) (lf 12013707411) (lf 12013707411)) (node (lf 65424633159703) (lf 139654889193596) (lf 65424633159703) (lf 65424633159703)) (node (lf 761939) (lf 1062977065811017832) (lf 761939) (lf 761939)) (lf 139104664527069)) (node (node (lf 1286173) (lf 1144030862041055299) (lf 1286173) (lf 1286173)) (node (lf 4094009373) (lf 8265105231896812109908) (lf 4094009373) (lf 4094009373)) (node (lf 123709958095064) (lf 7231862344203410636812) (lf 123709958095064) (lf 123709958095064)) (lf 3522847)) (node (node (lf 1035927981061849222) (lf 918839882200645648) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1892551) (lf 1062934733740933134) (lf 1892551) (lf 1892551)) (node (lf 197919140266084) (lf 7969822183543728963604) (lf 197919140266084) (lf 197919140266084)) (lf 3539291))))))
set_option maxRecDepth 524288 in
private def p26460 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a1c2459030a067021c01a9031881639b2817c40f1cfe17b4815902da0023992815c40f205305a473f50278ed61dda809c20f06dd3e067c087bea0073a0473b900320263a02812c15d1c31408e0e485e703e540862f78f3ea02740448098e89203f178c7ca501d8912128c1f48e6ca027401472690131c32405c18a815d1cc9406e8088f94a03320dc402857ca02f17bc80ac1d103fd404e2f781d1063e07fa802c061202240140435011806a403e20a8e6ca01b068c6e3500b8bde4002804c24d03e1400e7fe90031c9a1b5424ece770bce072473f80611d123fdc3e787c7100220c43c8874503e6021c17a82ff02ca00b401a8fcd1c3237c4736818b01fa3c4c38c8151034e127426b50078f9e3fac0f850058e9a1ed43e88f8ea00739fc2f78ffd20033cfc7ffc15f1c313ff673f8ffb82d239927fcc18b00961c627fbc3d30bc612dc1fc4ff584d63cea7f9c6730d653fc60c5800f0036128c0924237846e08ac1b74fef817e00327f6cf070f913fae40087909fd33ea43de4fe784960a8a7f2c59d0c913f8611c8fe09fc73f1c2ff8e830b5e08e47368fe1889e02d27e3c5ab0bfd001e2ff8f8d1ee62042002c07d1c9a01fc73b85e700ee371c0018001000a001c1268fc703e206643c987b50fa20fe425a84b7029e0c5c7444fdf849e07c27eec3d10b6e122c1f44fdb8f6a3f663e88f8c9f63063431a43f587a60fd226fce5901c2371c7cf827904e23ec42278449048211941c385650381137626e851709bd3f5e24683e89fab062c7cf4fd385fe3efa7e8c4090bfe16bc7364fcf879a06ea7e6c033005e360a7e5c5e3097a0fe27e4c1a71f590ca6400874a864f0c9c1ad83289ecf071c7b34fbf83923efa7e3c1c9049a07c40628fc58f1e1d5e41387569f87004c007814a9f83003c0a64fbf8bb601a40f9476190361d82179c6bd0d7e053a177c2f306a60bba7dec56b07fa135a782c0811e0920962c686b1101e20cc4124f0b87763c2a5c3cb870e5a1c9c57f41538086022400c80b4829f054c00d814e9e7b1afc79e4fbb839e01340f24fb98852119a31ac0fd024518c631a85910c611e6640f87989f6f17642ff4fb58f8e3e3a7d9c6070c913ec604780b09f5f16940154fad81fa05327d5c58f0b2219227d4c8310f8e3e320eec1c70072087c0ee4fa7811e03627d2c08f016908062fc82009eab0eb47aa4fa387b215042a183f08f5320bc3d44fa1875a19227cfc08f01653e760be81770165120624086809f371f247ccc83310413e5e16781229ed73dac324420b83a6082c0154f9580c23df27c9c2fb03e53e4600e85a69f1f179c7c6c3d307ed3e2e1e9806d07f13e261ab8369047d3e1e0e885f50b4d3e1640687449f0717d403981fc8f07021c3c18f8190661d1a7bfc80d10213df61e983f71ef7021c3e388310e893de6104827c8fcb20bc3f24f7781b2119a33dc5a70dea19ec2944f7587a20f9a7b9c8310f8d3dc628a852708a53dbe0e381dc8cef1bd433b4f6d87a216bc1f34f6b84120dba7b4c22d06dd19de33b85289ecf0af42d8803d03bd3d962d785fe9ec7082404980d88d4f1a9c383471981fa049205dc575077a1c6205bc0b7002202ea7b0c47301e13d7e2a483eb08a51b2e379856d0d961c5a7aec173074204cc0cf4f5b87623d6637986b50e2d1a4e35186930b4d1c2637983b10ace1c5c2f8838b0a8a1c243038f489eaf159c7a94f5584120a6c1404f538de60ec438c4f518abe05cc09a819d1e9f130c5b9c73f0ef12dc65c38b730e3a2dc25c3c7250e562e1a7a6c54f0e113d2e21686f70ae218ec38c835d0c213d2637887070e1219d42e285a6824f049c009812c9e8f073c02385cd05be07aa39bc00d0e6e1cd27a2c6f30d6a1c5c28b86808ecb20bc3b24f4387763c927a0c5b103b93cfe0e8831303fd3cf61db87149e7707442f781fc9e731acc2c185fe9e57068c7958153029a0ecc1318103020a0dbc22e8461079614a478cc1c30a8e06ea005c00b00023c6279bc2b306dd3cd635086e69e670aac1914f2b83463cac06c4f3180a604a2797c0531e5b129c0944f2b80420532794c83110213c9e07e81509e4b1bcc38d4f2387b2073c02a802a8897171c22583f09e43152429448239e4217fa39cc739104530166028c030a513c8678d88129e3f20043e14f1d8346052c01080d89e3720cc3c1478981fe0dba39ec73d0f1102560be809484cf099c130836e9e3316bc2ff883907d13c3e40d87f68eeb3c3c3ba4f178de61c6278ac5f903fd3c463238f109e2703f40a54f11885211aa787c83f10053c362a484aa9e171bcc2b886470e311d4641387509e131bc43844f0790661efa782c5fb03fd3c0e40187eb907e1faa3f8c76b10091e5e41b87968fdf202c3f8473f8e7e1fba780c7f110161eaa77fc7c310021e1a77ec3871de93bee3d2882f0ed91c5637987149df317fc41cc7bf1066204a40ec20904fd1d0e3a188388e831d0440e4ef783a607541b74ef584120912779c7410eba03c23b5c8370ed51e8e41b87a29de30f741ef85289ddf11f42614eed85563bae104838d06dd3ba60b8853f03093b9e3c0880d90621e2a399c733101a16323cec81f0f391e6e41f879a9dcb11fc2564835906e20d2771c83f0ee91df6405877c907b20fc41e47438e861dc2770c1710136061c078876b106e1d6a76fc42d08c9) (q (ReplayFast.packedGroup 6 0x20b640c882d1e713ffe8308ffea0db3d942ff8e6d0b5a3a1c1708f2ea0c30744830506b8bfa1092834c5410afd419e25c83f8a0cb0bd417f87f51c993f7e0e48fdea0c7017c83181d11c99418e02f805d1c9a3864830c3131e09416e2ed9008812302442945059a04a34fa82ac66b0009406680c87e2a07f16b47db50178bf240fa3e1c0050bae102473683d1202e1f0c40088171fa1414641c8fb69e87191c7a1502b82ca37c2230c4610a5111b6214852888d311a428c846ca05306640a6500b819240164188752a007022c0644e81834605323d6c06d20551ac641f87ad069d163670c81ab9cca057469f40059d0206ac002807f00ea386469f858d0dbe400a2c6c0751a7e01fc8054005835601647408e77200a001403880731c3239342f386df0daa1b6c73f8e891d0e12e47fb867305fe1632002ce810356401473b8c5518a634fc8148e4d0bce1b7c36a86db1cfe3a247439049096e19cc3e7880110561acc35882f505fe1c3c70c8e85000a39640b28df1209f0f3419f82cf05b60a8c136826506dd40461c682f0800b01dc6e3805901c240243c588310e8a021c80880051cfd40260e49008a09b04dc1fc50439e32070c819c5650afd40a669f807d1c32400c36f90059cca40140388e19083640ca802ce651cee34fc8029028a01f04941f580b2a00b39941e980592022402c03e80771c9a371c36986d9200a3a2474380db0892360c82985b7201d40762de9040a02f128c80e48218b023e32259c2f9204506ae0d58d3f1d02104c25947f583a23c12343c6c5064d12ce0d58d3f1d0239dc25986df0daa1b6c73f8e891d0e178c25b8673202e38648108e4d00da3fdc3e487cf0f8e20cc4008831104220ac3fa86b1083239b42db848b0d0e1c7c27650178bc60f4c0358fcb0f9e200441586b305ea0bfc80b8e4c8967399420d90431cfd12be257850f0965410e0b3903b9be240e60228088a05b023481643e780da0f9a819c1611cfd40c636284dca05b3ff47fb502ba046112417a90551d1140067c68ffd81923e4e3ab87ca9ed3147c28c84d6958f1efc419806d20651276021808884e3179c0368f6883573a0424e81ab04e240ac73286db2071161e2c38581101f0be40f942718356160c2c08e7700c209c473286df0daa39fc744816502be3fdc25b8df11c321f3c07e880110561acc17a8f1302a215bc0d184670a3e135a138ce7702d209c473f471b889e0fc217ec5850b06160425e8fcb05fa16363e790430d6509c60d5815d02c638646f880fd09463fe46c180db20b6371c72681a304e205342678e888947128c252904d1cd90f9e7fb844d089106ae62a8c5303561c6c1f38e650dbe1b5436d8e7f1d123a1c339858d1cee05940af8df11c320f343c88d8301b6371c0d18f2b03863c64269857e8f23012c0c58719037607142a081a70afd16361e98ff7096e178c3e487cf10662004407879110561ac4386870f1d0a17a47fa8e4d039207c42c6824b0c0a192238dc05f00b640b472643e787ce413a224c1c91f250f9e8318e8907ce09c472643e7835601841e9905b1b063ff43e488330f7e02140b490511cfd09c602f82fb20c2408a0d5ce5901c2039c6e38d8320761b7c36a8e7f1d1209c473b84491c9a072402f85e50356092c0f8878d10661efc1f3903083573a2462a8fa7035606a4231871b1d0a1c3c1278ac688931b7c8008e7e84e340ec36a8e891cb203846e3806104e21124726503b9cca413c8328e891cca018413890591c9a40ec3e750659cca418e3699028a0c31e4c3da87d11fa9417e0c580b2a0bb0f34151505b81ce036c72c902d9b8e3fae1348f3a9fab01847c744df87a60bfc7e59023089b3fac3e744498392178c82c87cf10021e4481181f105ea0bfc1258f1d1c3109c60e8806107e631546298e5901c2039c6e38d83011e41643e488330f7e09c40168035006239b46f883d91faa062c015844d0892040429481ab09be3e9a138c5ef07a640b42f781d118aa314c8288e651e7e38640fe81ff02ae0ecc138830d1be20dbc025818b203a0b6c09650598bc63e3282bc56b0a5141562678150a0a71e3441987bf20a305740b18e191be203f4025818b203a04921f3c03507a2039c6c183e707d210cc2468fd51be1402e8128e649ffb3fd47428fdb8bbe3e327eac04b01c23f546e34fb38316012c059449d9d0212747d94f699fb61e4a24ec5870b023da47448ffd1c9a402c73286df0db6127481cce870b6e40c2805c05f05f607cc3c588310e8a40e40434ffda0163ff4732500ba016413e8158e76a09b16dc7434447888e14a2825c6b50b4d41260308ff6a08f19e41b750458b023e5280dc1631be2068c7d6500ba052160480d4ffd8dbe402c73f4f698da61b547fe47018c5618bc3808f68a087200441547398e721f0a816ce7f02d240b2819c7c91f1d40be0c58124a007057c73f4fb39d02315481790030bda103c73f902b1cca1b5474490011c9a072402f85e520661d2c400879103e607c40af816505ea092c70c8df11e2606940d381a30e2e371c12b8fb31d0940062f690009f2717947c950418c0e18ba81fc31503fd40f61e8803507d140ee17d88010f22408a81cd011205140de25a82f502a140d62f38f94a05f3a047419003081e39fc8178e4d00be40ac73290330e8e20cc41086d50db63a2474386730df6) (ReplayFast.packedGroup 6 0x724048882d00e20ff472c814d03e6068c0328dc69d071c64743818f021d128e2ed81c9094607ca72cc3fd05ea0244416867780e219da124c07303a209a40fe424384860d541244e198a2211aa416c0911cb239fc41680911cb239fc70c806b082239da72cc0911d0601cc72c8e189d0738647268e831cfe056c6f880690f5a02440228e8580ea0222741c09100d220b272cc15b2075360e04680c8889700fc2254d3f8316048c01080b0905b10443d647c38c0e18aa3d6c091000a17f43d687c31c3201c4415c0890092107240cc045101d0fe62ec83f91e523eda3e1c0051cee1eb473f87c302c21f1c26f8e650b5a3a243688e86902b0a8c77582a48f8f07242ec83d31f6e2044418878b0f8e41340f9480f80e20222405c3b31dd91eb600287ad1cee176400347718ee20d3c40587b283ff01cc0e88f830bea09cc13b81fe8fef01cc044473581fa1cd23f1c2b702511f0e72681d10122001433586511cb23a141358f828f5b024400285af082e39b23c9c07307d11d2e3da879287f307241e9878b0f8e07cc81b83f88e6b0c7c0a841ff83fe0c36186836e8e3710a422b467782a2163600980888b0717c430385a689a700fc7b288390895132e22484a39efe17fa24dc1d1063e3c5218ac1d1062a17e40fd444783a207fc0fe830d04cd04b616d818d02590fa60e89016878f201418bc8370fc5024669f85831c9a017c00285831c9a176c2c683db078e0c5c25a80911cfe415472c8d3f099637c42518e1909a21354269807f1d123ce417a8f1307d239b42238815102e206c40087f70e960f340d18dc71b063fe40c58489038a15dc27643e9800a0f442d780351eca204c40b883310021efc3a581a307d2371c244849a8b0716341e380911cfe3ffc69f444b87a216bc7eb444780a6001462a8c530bfe3f1c2d485ad1d063a1c25383f10896111a264c19903810c5e69f8005078e132418b8e890bae160c07e858d00fe41847938e4d05ea072402f81f30f261ed440c906c8b1b0014048906a8b0734fc048902b1cfd0c5e26483c720aa396469f8c5518a60c5c2658df101fa3c9c0a78019001e016403f8077034a39dc6e390731b06062c7cb82370161132e0488e7f02ca34fa264ce190947024473f815f1a7d127e1e99066878f024473f8ffb1a7d043e33b8529020a121a048d0551cb234fc0028c5518a6024408784b50992132c2668e891c3201740ae8e6520ca3ce472681d1010217ec78281fd061a0c3c134815704ce06c46f883c7031a06ea100c5d71059043e0488d3f0402418c100809120aa396469f800518aa314c2c18e1900fe127c2c68e890bae128c6f88031010e3cac6e386dd1d0e16b42ff881110621e2c08785fb0be6393474281c904ae07c2087c4a31be201fc79f8e4d039200142048fd11cda204c40883d10b5e20cc41887bf0e6a1e2c1f481f1021e3fba251c07f000a3c9c17a83131c9a072425181f2893f0244002874d093e1ed472688190bb63f42359c4910bab0f441f44583840200142c18e4d0bb616347448fd309471e4c3da8819094617fa2c6c6d70401160e69f82010122415472c8c5518a6074404085fb1e0a07f42048157062a0c341338e6d1be23a2401a818d0f860b6c093449f8122415472c800503a202042fd81fd04d6194474242019a7e3994100805900ba016c70c901b1b8d0806732858d012201fc1008e89093e34fc0b184091be239b47d6803503461f0c24d8dc68403415472c8d3f0b06017c02e805b1c9a38646e382690401160e048849f1a7e00140b1815d1be2386403f80fd1f5a10240a881a31cda0bd418f8dc707a216bc01a8e4d1b0607242ed905303e5127e04890551cb200143a687b51032416424f8e890bae3f4224fc0051fa217542ed8e85093e3932259c1c903e50bf60e485db101d024669f80051cee0f4c2ec806101220bf425a84b307f1128e2d684a285fb39dc69f806105fa38642c18e4d0d661eb469f8061029e20ac3e78801102e1c6c6c1900c90573f5469f471b800a40fc7db8e870b5e39b4250804f0e351eb600285d903570f4c17a81ab20451ace83a8e768b0739dc04882fd1c32415472c81d1062601f479f81f90bea09a423442fd85fa3a2473b80911a7e01841e980051f9612ce3e78801102e40fc251c6dd1d0d127e135820087ef07247ed8257200d0bf673b86d7012334fc03080051cca024472682fd1c320fdc26784b51d120bec79c43f79a7e01848398e650122393417e8e191a7e018400285d920aa39640b18df107ee006400780771b8e3ed46c18f291fc50fde07e8061000a1eb47d6879303461ed46e388191b063edc2518ff885fb34fc03080050bb20f4c25981ab8f261ed41fb40919cca34fc03080050bb20f4c82a8e5903a2024425a83f90f9e1f1c4008831102e20ac3a281ab1d1240fc7db8e870b0616bc17e86b31cda386417a84a100fa07e413481631b8e37c424dcff91b0506ae69f80911cca133c81240919cca34fc03090551cb2315462981ab1c3201f483887b50e9a058c6f880fd1f5a3f240a883b503460c646e38d83009608dc0c58ff90162127c24d80909b07360c7e6907781b6021a1fbc7d107ed080603e81d1063e080238dc3d9000a17647db8fc70b521c6c74150759a7e0184839c74d0f6a41c63e8800520df17647c64f398bb607240f987930f6a))) (q (ReplayFast.packedGroup 6 0x361c04680c7033205347d680f71bea00dc39d426d8092022400c801b00e20f340008fe701be3f8480b815b20361eb425c87cd1e1e13b4244865f1bee0494798817703160b3c5e38653054620541368d88a03736048078deea02f197c80b4fe18af600026fbcdf71fc235727f3c3cd00ca00047f387ad0f961f443ab874b0cbe0a8c12580c9019a07d40468133202f35b47f08e1e9fcf0f3427180011c2e15ec0ad8def1fce3604807c18b201d3f9e0468fe7201a28627f3c065026e04d406387570f1e3f9c0fa500d903e40ca803c58d09c610740248fff1cd202240388ffa9fff19a40004f4180ca20347b982fd0f5a385a2c6c001082201d4206858d1b7a3944727849d1af2037c2bd8e491af23bac7a0458d800216347f9c6691b953a560ad8d5c8897112c7f94e6785c212a23edc3d101be023421c8fff200d163620680750822000424e858d1d1639bc74a8d848b1b01d424e8065039216343ed8e671c3a361c046803b0872403481c8df4a01b0f4407c848d001a401e3de83e49ccf01d42ed8f6509a6204c7838e7f207235723edd0391e9a38522c6c075093a01940e4858d07a2399c6c380df011a00ec21c8fff0f7a1f6c1f284eb08f13ffe802800d018e03dc8144e678bb616bc7b284d30946204c17a8f071e4e3fca2c6c075093a1634733814c9ff7058470e4ff39cfe35727f7c1671b593fae78c857f03853f8e20b8e6a9fb73dcc3d64fd7886610dc05a8fd584723a327e9cd811af235fc3d685af1ee620447db4fb58332031a74ac5db18a9399e0a8819905ea39c47248d7f00ca176c25980df011a3a523c5c0c90f160f926f5cfb51bd6056c7334fd19c2e38546b68067011a10e4410c82101913d366f6815b1cdd39867348d7d1e9a39827e6ce5d1caa3d346bd4fcb8b5a17fa73fc03b1cfd3f2636a8dd105fe3fca7e3c5b70ba93f162bd8478889b12cc22683fa9f6b05640b08df29f63176c2f38e7a907f093441f4f9782c239e241bc067106e38427c1ce1100ca385c41bc8371c253dfe17c8e82821307442fa901500560ac40844f578b023dd27a6c03b1cfe17647f44f4380e620c27a0c03b1cfe11e43ef87c09e7f35b425c8d848b0b072417c82fd09461e342c287369e73171c38d4f2b8aea06c2794c5670afd31466278c510a513c760338eed1e0a126c2f781fd049603343aa87571e0e1f2c7c685810bc639d46c68f1588723dd2782c0671af23924775808d018e20863aa87571e0e1f2c4108f749df3039406f8d7a9b9b19b43298dbf10623732776c0670f5a1f2c3ab80c7019a02341268d7a9dd735e421c8e489dc3398421c8d7c9d2b1e3c3ab80c69d13176c0f84e878cda196c74a4e838f5a11343df4e7f88723db273bc6eb0cea1ba2736c037091a10e41f24e6580ce20da419c8330f59396601b87369c9b059c6fa4df182ce37a26e3c6d30db21a042d34d3f8a2e147c2334c55887200ec2d78ef91ed920fe0648fc503e120de3d685e7049a20ce3e8874b03e120c6135882f8bea07f240fc50d103d20a672b866d1cf5209e17a814e903f144423347018b8a1c02087cef1021d206e1bf8ee09003012c69f44cb8bb6132a1fbc5df07ed1ffe03b8f1c8ffb01bc04447fb80b6416a2c3c05f201101a6034858689bf01b426f47bb87a63f2a3dac1c71e811a9e37886a68e131c247ab418582e206120cdc173033506860b981a08dfb1bb437e41db838e076a0efc1c703bd061e0b88186831305c40c4418182e206020c1c17103050f8e1e883e287cb0f441f2419f82e6067a0cec173033907d60e481f483df07240f741f1839207c2388c6ef0e210fee1e983fa8eff1eec3bf47738f761dca39dc7b50e751d363da874c8f9f20043e747d7903e1f5a3aec81f0eb91e9641787a48f5f20dc3d74731906e1cc23e9c8370fa51ec641f87b081f720fc07d47a7907e1e9a3fcc81b10511f7e41387de8e9f20cc3a7400d90620032285c7ff0a151ece3fe850a8f631fe428547af8ff6142a1a7c7b3069d1d7e3d8834e8e631ebc1a740fb8ebe03ea006c73100191cee39d800c98a7019c7ed482d80e212723dfc06d2045120637a848083bb16d40ee47ad80da3e3a3a9c6f11e991c5e03e8f3e821305ec08446818dea1a02108c1d304211c4e37987128e0f1bcc38b41fd83a207f20fdc1d103f5065e0bb819683d7073c0f541e7839e079a0f4c1cf03d107e60e881f887e30f641f846118dee1842382c6f10e0d1c0e3788704890f1bc438142b583aa0ad21efc3df090d07960e781e4836305e40d8470b8de21c2a24dc07d09351cd62b88f428d9701f481042e580f23faa0f9c3b70d9502ee37980ba8117019c0368dbc800b0d8c1ae83228003022c0008091105a01c400285fd0112012427a841c8117000473b87ad00ce371c048882d00e2068c04480130299002e1728fb080030244416807107b607cc8308e65082239fc0b38df101fa0744022802b011600142068e6d0b5e17ec1fe87351f5a3a240cc81a30bae371c2ff881110621d4c00080cf049607f2000c005012220b40f990611cca104473f81671be201c41fe87351d12175c2068e6d0b5e3f241ed80fd03a20114015842f0bfe204c41987bf18a63154000800b1fba1224741478ba00a1ef20f9c0050122103473684111cfe39342ed882d09a63d946f8881101fa20c43c580050bb6) (q (ReplayFast.packedGroup 6 0x1fdc0228073093a1034418828500021f6c22587bd0f8240143a887df018e194c6c441f581160a140398001101e012420e85fb03fa35e40fa826c9af301cc4078013029a066412580cd0eaa3c1c0228049105a3566225858d9c9a39a2225c44b0b19286628e852708cd20fe25383f0906f17642d78006902b165c31547f980e620c424e8d888fb7022c20680011caa163603988310ca639ca1f1c573036109b61368e7b083639e2136c41108263a2a0fac073082204c672d88310ca63a3a045c1310002022c3378dbe8263022c00081f51c8a04c4727841b0b1904c6000808b03ea3914098806707e609b470884b907ea1f243e5874f0eae0f8c20c87db093a006c40f8d3f09c6056c6f380450316048c09286a109511f6e72480e51af23bac046803b014a0a2c06443e3800207d4045858d1c8909b60728071105a09b420c858c84db35e40338e491dd600ec78281991f5a379c24687db07ca162c7f441f58262019c00087ad0fa21d2c2f383e3049a07d407287cb0eae0334099813100ce00043d687d10e96179c1f1824d01ca1f2c3ab826d011620da1f1c83f0832106c09880010f5a1f24783808b0ff2396c72a8e13102a3be40ad8161008612746f48e530032006c0c5905f0246049421982e10912397c2db83e2902b04c404580010ff2384c41f841b1cb612e41f98814907f04c400087ad0fa21d2c3e587570bce019c1f9808b107e039412680cd03ea09b40998f82907f022c00086691cb91fe63d687c90392019c1e98071105a3be47768d7b033202347d6814d1bd203dc72c426d84da0332098c08b000204c47228e4b082616363368e5082630004045858d10521064735841b1cf2395c3fc8d81008620b424e8e170032006c098815b1bde062c82f8123024a15241708d3f09511fe612680e500ca1fe22c6c41300ea103424e858c904f176c41f458d9df21634336824d00ca39c46c387f9811a00ec21c80c90eaa3c1c7ba8581107d163672e8e551af6176c62a8e5c854b15dc0df426d8332209c0fa40c3886e3db205fc0bf08223f8a05fce79081a39ba045c001017e106c2098419018636f46e48dc51b86022c2f3826d1b6612e41fd87cd0ff205846e08fc90db6373a136c82d101e35640168045087236b42468ac707c9030e05f84190826106c00080c31c96393c724806704da384425c83f50f921f2c3a787570fbe031c6bc8043093a00640b0815b1c8e379c1e6818b038a06ec2c680b284db01c4416880f1af2004c01680df029a066478240c3817e106c000806501861eb43e487cb1e0e1d3c3ab87df143209b40638d850086127441680190036386c7eb82a503160494058848904720f8c2d98e8c854b37cc6f5803f079a3dd415285b31fa9031e06f80c684db000420d8a190f5a1f3478787cb0fbe1d5c3e4874f1e0e019420c8e611bda037c6ee80450112006400d826d1ada3cfc0b08d7d0af613b4244848b02520b846c54ddd800201943d687c91e0e1d3c3e587570fbe1f347878a19083610647308ded01be37dc6ee84b902b637ac2bd84ed09161b6c6fc4ded8002104c20d80c71bda011404480191c3e062c05984331f89387e0008f3f102937b620980011bee37b46eecddd007e12341f28433086e054c11c8e1e9bef3a546fb4e618f961f7c3ab87c90e9e3c1c032882d101e00b40228fdd1cc6037c7304e639fba031c730cd5d1b1612341f286db02ce3b826fbcd6d1cda37726fac48d07c9286600087ad0f9a3c3c3e5875700ca106420d8e6f1432037c6bf8043093a20b400d8e15097237d42768f4d091240ba6fac57b1cdd286620c841b1cde00042098a191c2a37b625c8814943301c4416880f1afe004c0468fb50299030e05f8413083639e40618043105a385c24e801900363e5c73183cd02b637bc0c58125016607140dd85490fbb15a42bf458d8ad20bf62a1857e84db062c0588125016608e42a4842908a104c670b81611cc5030e05f8413083239ac1e8841b1cf201940e480011b02037c046803b0872030c70b8001102a15ec23c87dd02621cda061c03b00ca0724038880f008a37bc24687da817f00047f9826d0b1a000417e841d1bda0f4c0338a1903923ec43d680c30f921f4406f8f070e9619a47388d87008620b424e8e1d0032006c6fb8e930472054c0588433031637d401f80f91eea1cdc2db80bf1d2e07d417c86dd1cd137de21b85b307c63dd4244803f205e37d250cc6691ca1030e6f680671f621eb43e487cb0fa21d3c3ab87df0e96030c3348e711c3a031c6c38a19178f033409981f49433092c5e386631d25031e046803b0872031c0518479033205fc167c5770379030e3d687d10e961f2c3ab87c91f62072403383d300e220b416780c3018e0334046824b1afe286482e8e609bdb19a473d42fd882e0bf25e3c239053d030e7838065039206640a6814f1f5a03dc17a81f501861cdc5e38d7f007e35725e3ce7f006e37b250cc5af0bfe204c4088f071e8239fc038849d1fa50bf63348e8a84db1634271841d009209b46de8dcb1b8a3ec4045880f1b6612e41fd87d10e960bf46e08bf117de056c6d683cd08d20a8c12581f505ea413a136c26d1ffe3942136c58d09c6107402480011f62401c1368e7b0112006400d80711c3a12e440a80df1b0e056c8078df4902b138c40f857b20662862167c071093a) (ReplayFast.packedGroup 6 0x3eec2c78591059a111c133801903f60844187836e8213055c707406385b2042201bc063006e106c76c4037806e3abc3368ed283ff10e40ff8ab48f9710cc7c68fed1ee91f067ed8e9c807300e410c8f6e8f7717340f547938a1a136a3c5c5c303d1161623f905689db01042dd849f057a13263e2873d03bd127e24685d485b70af475e40639dae00dc7578063005a0124023804500863b0c74c8e0f1b52123411dc2190991018e4078062821308ec0f2406380c63b1c03a82db093d018e27682db1b52010c76b83f309ba3b4c0318ed9006e19b475740639c8612e41f98ddb00c600dc7578ed301ca0fd43e587d108d21d5c3a585e90b0a3a7403983f308d207f481c824b0211161603180371d5e09342f38bc689db0b6c3c98da8899316ec7b78eff0ba90b6e04b82db09923b1c2068ec31da6134e0ff858c89933b5c72182db07e612e426e89c885b700dc75780eb1da509262f785c3202a07f40f5880b03d1019e2e781ea806f00dc74e82491e86019c234406b8b9e07a2033c0371d3a3d0c76d84131db2194c769403780d63b5c0338e0f006e3b6420c8ec3007e12342098ed31d8e1eb43e48f070baa0f942d485bb08723a646d48047007b08cc0f440378bb601ac76b82491bb601940338e0f007a3a6402382db1d7a134c76185cf03d208cc6d4808d006e203c72180f90b090b6e1248ddb00ce383c035803d1d3217f47a386e0807b176c032803d0b620b6c7b387b51d7a084c2ff8811101a07c4125829d879a0a7216dc5db104501ae0338e0f082e104420d8ec31d8e3b4c76c803f0f5a1f247838f1b1eda39fc2198da902a6084c11987b51d31019e0338ec700d6104476b406780d63b5c20b8ec308363b641248ddb00ce20da035c04500d6203c721406b808a1fdc74e806b1d8e01d4206841309923b62035c0450fee3a741248ddb00c604bc27183f30972179c26e878b01120f3400d806b0f9a1f44787874b09660bd4276833f0386071416d82dd07c6062c1ae83b9048e0a72276c577008a13b42448133024a062c0da8da9136a037c769478b82c23af23b0cac70ba909261248761082e3b0a3b0c2490ffa104420d8ec71db23b4c2ec876084933b5c3dd8e0f04923b641728e9d08323b0c01f848d0ffa011c74c85bb082617545638ec68493092476b87bb1c1e134c761806f0f151eee03790388493174c2ed82491d391e4e02187fc8ec3010c62a8da88b1b10e44e244c99da63b0c2d785db0bfe204c7838e7f093f12746d4445b808217540ef84890fc51156023808883ff1154288845a831b179c036824f106504fe01f8df481ef16bc8288e7e819709e441740bf89120adc093406b80d6127a045c68d0b4d002e05f808b0f8237140058db300d6032c6e484b90b1a1e4c6e887bb0f9a1d84787846917e22fbc03985f503fe405417a815b1b5a011416d83c9025a0634244812309da03dc2bb84c9027d163605f800b1b66032c6e481611b81032e05f841b1b960004065808a801702fc0458073000216346e4800b0d96370481c8fee801702fc04587c100021634039841d009211a46e4849b17e22fbc2fa81fd202a09dc139831906260dbc6e081670dce002c6d6458d883616323e0c0bf01160004209858d9b96032e0398dcc817f022c0398001017e106c2098419093a032c06f8ef9207202246c08d7f1b0a1fe46ae802d18a612343e48f0708ea0f92065c08b017e01cc24e85ef03fa092c20c8413083600044148067019616343e08d85011a10e401d88208f8301cc2f781fd049612742c680670f823cfc6b683f50f921f2c78387570192000c7ee8d8b02c21b6c6be47c180ce023401d80c91fa21d5c25c87cb07e9163603387c10b1a3e4c1fa40cb9052019c000808b017e01cc24e85ef03fa092c20c841b0d96126c3ed8ff501963614748808d0bc64002065c0671ab235e47d6819901963c743ab803b0f963fdc6c64d799af235f40b38d5c9af3019c046803b019209b43ab848d0f963fdc6fd4d5980ce35fc8168e749053022c05f841300e600042348ff50cde395a084c06707ea218c3e58d3f0eae400c08447db817e104c23447c19cde12e470a478b80920222136c08d08721e2a098c3ab079d02fe0008131011601cc05f826d082e1f043378e5c8f83019c336849d1f99112e0338c5304a23ff2136c0bf07e6107404580490fed04c605f83f3011601cc4188468818f17e40fe40bf8116000405f84e3082209b441480731062194c73e40bf8002031c045813100e6127477c8089009210742fd906103fa092c22580bf04da361470d808d1cfe018c80587bc889719bc77c844b1cb904c60638001026209b43368e5a8b1b38546bf80631b05112e72a8d7b1cfe10e43e087df1f8904c60458073018e40e4098858c83eb083c2d34131811601cc81c80010cda37c472940cd8a2e147c23540cb819a002406540c7811601cc06383cd0112012420e90610fea0c3c1f19042818f022c0398001018e037c098849d1b0904c600080c701be04c4045800101be01cc24e8d6d02c235f2098c08b000220b43fc86531b0d031e04580731062000409880c70012018c0fa8e1d0ca638820fac08b00e60004416880f00260124022814d083a06642fd81fd0496032c3aa8f071ab104c61428073026209b2063c1f5011601cc4188469018e3fec73440c78116)))) (q (q (ReplayFast.packedGroup 6 0x1a47b28ed880d300dc6ab8ddb00b603247618035025a021c03487471e0e02fa031c069006e355c6ed805b01923b0c01a812d010e1d1c78380631d3a176c76c80bf806e355c01a86df0db63b5c7ee8edc8147176c7b240699d7a01a401b8d571bb6016c0648ec3006a04b404387470e9e09cc0bf818b1b52023405184391da501a601b8d571bb6016c0648ec3006a04b404387471e363c1c139806900a23a642dd85d5017e077a034c0371aae376c02d80c91d8600d409680870e8e3c6c783827300d2057472180fd0e3209242448e990baa0b9c2db8edc80d300dc6ab8ddb00b603247618035025a021c3a2880d0e8e3c1c13980631d3a049c31a84891c8601a42ea4255879a3602096cddb006e360c6ab40db8b6200cc2ed805b0e8e1d1478d880d0f6a077c3fd8e8909660aa41bc825304aa1ac43ca82248193032476b84150259032601b8d571bb6360c06480db1b5209cc02980371aae376c02d808702be05a40198e431d7a35fc74c40c980c63a7401b8d571bb6016c3a28329101a205c22d8ed90bb60fd425980c905c63af222dc7451ee6018c74e87ad08163b1a1fac329102e018c74e82e18bb617fa06dc0631d3a00dc6ab80db1db2176c6ed8d8b0e8a203402d84b30652205c17182e11d790b8e0318e9d0bb609cc02982f91c8617fc07e85b10b5a3a6476e82e71e590b860318e9d006e355c6ed80db1db2176c6c58329102e03242ff40db9bb600dc6ab80db005e018c74e840b206a3b1a139c0371aae383c139880a857b00c424f41db857a076a139ce0f0fc604b66c68ed8819316a42d885ad1d323b7402a8d8880c700dc6ab812d1db2032475e86cb1c8604240968ed901923af436582771d32018c1398ec284ef014462a42739c8600dc6ab841507e9018e0968ed901923af46ac80371aae376c0318eaf01c2016c3c1812d1db2032475e86db1dba16e46ac80371aae376c0318eaf01c2016c01c81df1b520adc043818b0e8e049c78384890ba9032601b8d571b6600dc6ab80631d5e032474c8033025a3b646ed805b01c22fc43a38f1b0ff23b740b481631dae383c20a84a51d863fe42dd80391b5109262dd845a819300dc6ab812d1db2345c68a8273049201440644273806e36cc6ab423b8cf20ad20fec5710e0d07962d485cf0b9a1acc761412d806e355c00185f5025a383c0f287171015079601b8d57104204b601b8d5700c63abc6ed80e1000617d402d8d171a2a04b403e80fd03fa405413b827306260c641b78ebd03ca3a6401985b11b96021c3a38f071e36116c3fc81df1d863b7415b8f2e83cb014417181e5072618d2096c0371aae376c0318eaf01c2016c721812d04760b840168033006a3a640338ec285c300dc6ab8ddb00b6018c75780e11c8604b411d80870e8e3c6c1708e991b8a1ed46b68da885c300dc6ab8ddb00b6018c75780e1010e1d1c7838e43025a08ec76e85ad000617d402881e503d6173c76185d50912049c0948393003607f40c58ef484773b742d682b71b0a1d1c78d82e103be08ea170c03705c2355a6c2c0371aae021c170c03304771f6c74c412d9c8600dc6ab812d05c23612096cddb00c63abc6e48e991b9604b411d4dcb806e355c0258da91b8a1e1c1948d8a847700dc6ab80330252048c24484a703163b0c11d8da89b9301442e682e703d504b672180371aae000c2fa8d171a2a004c00d80ff03fa405413b8273064a0dbc09684a507e937162d880389b87173c02a83f09b8308644dd4dbd8c1e08421fac15f1dad018e0018ddb1b1a3b647fa808100fa390c03187451ee63b1c01b8d571bb6016c1fa84b91dae1b7c6c2c15d1d79018e01b8d5700b6362c6d480631d3200cc6c24063800609ac2fa80371aae345c68a804d03fa018c03e8ebd1b6705747214dad876e1c1a6c6c6691da5362e017805b20ed362616f81ea9b0f10cc7ba44c98096062c7fc863509120adc26485d49b0b021c6c1c0e31da520be01b8d5702ae20ba6c0c1691d7935fe0c580fd1afb0b7409140039da63b6c00186531db135ee2dd849e88c33ea43c0445d88ba11826bcc5e11fbd35b610988009ab300dc6ab802d006600c474c8e0f18ab170c629c2dd03d51fe615f87f88007000c75786591db52fc601b80871aad2f1e21989b58b763dd2405c1631d791fe62dc81de8f2316ec78a400380063b4a269c02f1f29000e3c88ec3006e355c0018da901d2134a3c8c0031b523b6c01b8d571da6102c763878f8bbe00bc0748f94885710ac308476185560c923abc5b709221d822c8cfdb0e89000e76980371aae164475e80031d3a0b946ed80e30ff200dc6ab82e51bb6016c76d84151d8600d404387451ee6314c40540c982c6383a001cedb006e355c02f85e10f22376c071825703e21e3c3ab80c9000620a23c8c0371aae3af404787911d8e103c3fc482f8346390a3c8cedb0bc200dc6ab805f1f1a3dfc3e88e430e96068c03b81f1049603622c8c3cd0b22138c01b8d5702ca383c0af87911c8520a62f0805f01c6095c411c0871f0a07c2410c1091c851f8e01b87e31aad202e76380371aae202c721815d02be164475e480b806e355c365840f1d7a1fe60b48ed68fef055c72146b38d663b72124c07d04911f8e0b285908fb700dc6ab815d02ae3af416e8e0e8f9b17ec0fe45918dbe3b5a223c5770389018e031823303d2) (q (ReplayFast.packedGroup 6 0x5a45ed464f84ae0d5c1b4824511f2193c6b685270a2a2f9443d8bb3009211644478cc490f721ec5f248f986ae0da4122852702f614540be8f2308b2193c6628be5087a087455a488f887a2ad243dc0e71375095e1ab8369048a36cc447835706d209140bd835f02fa095c6c08d6d120223e413f81d1005621ec6bf864f17c935fe0bb8d8490f735b40bb887b1b062f8247ccd6d11f2240c293817b0a3a05f412881d100560f6c2374d6d9ada35fc5f04d8184ae223c1ab8369048a149c0bd835f0a2a05f422c83d90056074413f890304a223e46b68ddb17c135b610c821d18b509466b68251049a31e26b6c5270a3a14542918bf3049e3012481c17d02f2036212bc88f06ae0da4122852702f60d7c28a817d02f232545e58c991892360410f845907b200ac0e8827f18be23e412b80d917e9223e1ab8369048a149c0bd851502fa35b464a8bcb111e312410f8d81120611626c0cc49043e05ec0be8901087a3204481c3d9119600aa447cbcb192a0d5c1b482450a4e05ec0bb851502fa073c791802b08b2320421e8903111e026c42e4d6d86ae0da41228db306be0d5c1b482451b02373c13e8d6d0a4e05ec28a817d1bb608746e888f900560f6422c8901087a3776631824d17ed376e5e48bbb178a093410d88f89ba335b410e835706d209144654db382f605f46d94dcf9ada0d5c1b482451b02149c28a845708c605ec0be8dcd043a24046c6843b1e4631ac66580010bce01b423081dc9b9b199c5eb4dcb9f0a021a6d9c1e9039e164c015490182f605f44808903005536366c6843b086e2f426c6cbd7087a32da6b6c35706d209140bd817d1ada00ac5f081cf18b608640bb88791b1a240404e884a9b1b149c28a84569adb0d5c1b4824517c2149c28a83d908b233046b68c5b0432240c21c8ce49b03149c0bd851502fa074401583d90b2611646c08be11b1a07a462d4da98bb23e526c6c177043236326c0c5150a4e0f6422c8d810a2a149c1ec84590436240c6d48bd1086e2f5a6d4c3d9087a10ec65b4d818b2605dc6c0821d1b1b240c6c2c87b1b0702744274d8183d22f1247cc17b02fa23e447b802a9aff086c5e24d6d8b2607a2353c54b07221a9a6acc121067d355e16f81e69a2f02840c3460d8dee18342944c558a660b2a5f8c143028e00aa34ac6950d4a169a113c533105d02ae05581968447089c1a28222905f0dfc04d81869043153434c880b872e1c12400c47d09ce125a38bc5530e2d1fde35e856d0e0d1fa635e87348fc7159c1dd8f168fb7151478441fb8bf207ea3e3c68505911f061c58f088f3f17240f447958b323f923b1c31300fa3c4a05fc67d017d1d7e34d82ea8e9f1d3c12e47578d7e1c1a3a7c77d0f3d0a2e102828b04491c5e1cb8f08858f0d3410a82c68d671a6c382460f8b8a4102252c6070b8a18aa22dc6c509b5113615582ec87f33c0418243f58f521de2188c5f503f50b9e03c828085c71dcc3f442db847e17240f542d988fe1362166c4050b4d0b2e08a8184853b1414221427b826e0c12139c217059509c615d86b083130de429a80a10236062212ac76b0ec50926106862a83cb027c060828903423d840d7c75d0ef506562dd803882ab012c0958177032a14a2096c5e703e1042601c80e70f05032e2c081f0817f03fc15a40378b6200cc3a387451e3620343da81df1d120de4102803680c700cc07387831b8900de2ed805f1d1202fc259400380c6000c2318036817f0aa41cf825d0f3a1d7a01bc0371aae02fc74c80330006018c7638109019604b43c08f6f03be084c15b8ed301d203b46d48eaf100209bc707829d05b504b60968ec68197032c76341098006018c01b8d57017e3a642dd85b11d863b6420a8ed31dae032c0768eaf04de095415140cb817e3a64001806300d23a742f380371aae00cc02f8f7c8193159c38340bf8006018c05f84631d8d02fe05f800300c601a474e80371aae345c68a80cb1db2170c0648e0f0062079412481091c8609c416682df05b23b7413981e902aa06ac76183d904160dbc0d783110295055601b8d570bce017c03187bd101a3dcc3df83fb05ea12d4417815484e700dc6ab803100aa1d5c761427183ca00dc6ab80c91c1e00c40658ed90b86000c03180691d3a07ac02a8ec30db61d5c76e4109806e355c06481088493079401b8d570192383c0658ed90b86000c2f48063017e073c68b8d15002607ac16682df05b21fdc0148021020a1a042d3860f06de09ec0d780d883cb00dc6ab80c91016383a0d5c4911f8d03260658ed9000602fc03180691d3a014462a80c901fa179c01b8d5700be018c0d18e811e2612d417a844c825b000c03180690f81032e001806300d23a742f380371aae017c06587db1c8604b43df81f105ea092c3ff412d8006018c03482711d39032e03180cb1c8604b4707882f1c86000c03180691d3a179c01b8d5700be07940f581ab1f85079601b8d5700622b1c0f2412d817e00dc6ab800300c601a474e805f00a203f40f585a907f1032e01b8d570006018c0348e9d00be055c7078051019502fe01b8d570006018c0348e9d00be003c03d80771d8e390c05f8ed90fb6032e0f585a90f8d0326001806300d23a747218f7f1d7902fe03180771c86003c2e187db03d501a603c80ca80c700dc6ab8ddb00b603247618035025a021c194881700c6) (ReplayFast.packedGroup 6 0x3c94504815f18892826504843917ca2f0c50dc4bb0e1e286a504ca090976196c621487b8a3a148c26d85270a2a114c5c58ba5173e2e4c6258ba9177210e425d8a08837f05dc0bc81be8b0f14740bc835702ee0d7c28a840f0afe0f3c0e0413f90f62f3a052c13f174a2e2c2c383db0a4e05ec28a852302fa2f440e78f230056114c5cf805108722e3c20780a517512f46004858717a2181c2de852706d20d5c28a823f0816079a5e8c13f172e161c02b836906be09fc5d9824f08162e945c585270a2a114c5cf843915812d362de83650a46181c2d386db0daa1a0209fc0571862161c2f680090b7a0f6c293836906ae145409f8bc900be2d342298d6d17a2021c3a387451e0e20346bc8be50c0e18bc315840f047e2f6c0e78fdd0b4e1a345f44d038cb632da09fc0571862161c2f680090b7a0f6c293836906ae14545a68453027e181c317862b047e073c2d38c6f8d1a1c1209fc02f07b605ec0be8d03039e00ac0288c6f00be021c3a387451e0e20346bc8ce9198a30a421c81ab027e346436c8cfa98df340c0be817b07b6073c0158051181b30340b2840f18dd340e0178d0318d6318c6238d85832a3bfc3c84d03805e017c04387470e8a3c6c4068d7918ba06546624b4d8816161e4cd805706d205ec1ab817d17ba2eac6708c7101ce161c65e8f23047e370462c45879b0a340c02f80e7005e10e404387470e8a3c1c4068f750b02161c5a64d8580be039c0178dcb1af1274610c89d09b03058c6544d7f82ca33ca480c9011879112e5e48c7918ce112c5f94d6d805e00d45e84d578bbe3e52688cee703e12f16019802f17892d362318bfc962701847bd9048933719ac02b44cd82ae133461b496f8a4e1474232444b811a0374225488f80a618d2426c17b02ee014409247858cda2e923b1c6071f0d1d460bd81770a2a148c0928e67024513360bd8179099a0532327c5af0b62320402a8c488baf175c2ff43e581d23222178c17b02fa168c7d7405780ae32443348c8880af2f2c004852702f614540be805705e200ac1ec8c811912114c21c864f191a167c2de83570a2a0f94315464f89c6322428e85150afe15ec4b74459991a0f6c64283d91902147428a85230db61b5464e84a91942135c24584b712ed0f9636c870486271a6438242f19796073c1ab8369047e05dc46588750136211a0ffc5bd06ca148c32b8c990c0e371a052c4ab091a2b8a02bc057191a02946408bcb03fe2e6464482c101d200b40bc805118921e443e2874d010e05a40af805f18fa30d43b18c5e8583059460841ff814a320402b8c8d008a304424685230a2a12ac5e58c891ee210e45714057814a00245e5836906ae015c0228051173208fc0ff8c9904af103c642878f191107fe2de85270a2a181c0f3c4530c5d015e0528c81005a00242de8bcb02ee30440f38607081e106c6428c891ee22e6402b806101d210e4317808703c21d1c5648a2b1e0e046c1f241e7814a32646088c8106ae14741af851506ca148c36c86d30dbe32742588f17194231f417684910e1e0b045a640a58092014c5cc8c1103fe1b7c161403982f605e40a6400984ae00e464a8bcb03ce320402a8c49043e01245cc802d03ba1e143c387510652322421d80e9014a002404341ff80a6304402482f11731079e01c8bcb192a095c1ab8369048a149c28a83e1087a11640ff821f1892011c0288b991822079c178c1651919079e0288c1107c205dc28a852305e2079c2e68c9d096212445a4811514c10bc60288c11008e2e640bd817702f2055c0b18c3518fa3f0c0a6833709e206fa161c16318f907fe28a852707c2116401c8bcb192a0d5c1b48245111d076e075843913ad030e28e8466807300e412b81db175e011c1ab8369048a030c6608be11ada07fc67241db80720d5c1b4824504ae030c6608be1005a039c0ed8c5b00a20b0c67f82f11b52334c23186551a190bc601c835706d2091412b80c3198200b45f081db18b601441618cff17fe362c3a38f071cfe3392161ccc103b6316c2e18c2505861d1c78381ab1a22355c0b18cac8587039c0b2808719ee01842078cd283b706543c38f1f0f223392061cbe1005a015402480531ada316c5d78c2501ce030c0b28cf702ae30fc0ed8cff0f6a1e04406817b02f2058c7e1814d195a0bd4266831319a61efc63a41db805a103c6698061010d030e5f087471e363dbc6e281db0b7233fc65686db1a2100e61ab8369048a095c01c80c3043a149c28a82f108ae2e9421d82c285e3030c293851500921164024821d1afd0b0e07589d6818700b4293851517160124023804508b22f446b68bc501862f741618d8d0db22ef45e885150a462f6c255848d16250b0e5de8bc517a20d5c28a83650a462fa417884b10585030e3da87871e3e030c5eb4039807237322dac463084100e63278257005a36042da803900c2042201cc5270a2a115c2da80390f0a1d443c081c701ce0874016835706d209146c2802d02ee275c4cd884d0876363404c8053001a043460c4d858012016c052843b17f6118c6654d839f02021a6c0c21d06ae0da412285270a2a360422b800108762ad26c0c21d06ae0da4122852702f614540be8f2308b235fe6c68ab4858712441618b0498972e2c0758ba4986303b40738bd692030c4c7e148f982f605e40b18157189630c4189814a90f7))) (q (q (ReplayFast.packedGroup 6 0x57c67b40c58a4e14740628079096503160048be102fa013428a852702f6018e791803788a23e72004c097018a2ffc01b800918e900de01b82dd175e03a40628bff0a4e145404b845702f605f40318f230b1a3302031c02f00be021c3a28f73101a1d1c0e485270a2a025c22b817702f201ec03b8cd3187e0f4c2f387bf07f604f409d8a71143e026439b403785ba2ebc01780e9018a2e240b78c5b05ca33fc17f8c7500be194c0438063006d0bfe0628bff012e00260be817900f2002413480d885cb03145ff809705fe31d4172807900ad0bfe62d82ff19820b745d7805f005e03a404387451ee6102c3d68cd285ff0b745d7802f01d203145ff8d850f2232543e282e50e9a31d402f808685bb03145ff8527012e14740378785001209bc68684650ca6104c67f40c58a4e03145d7851d017a119c20982dc818b02f429380970a3a031417f80570967020423342ff818a02f4293851d08d602f4293851d04d6164c23340c59b163e1402d8c75018a30fc2938515012e115c1af83651b161d147b987ad19a60bfc2598fbf0bca33fc00186d50642102c568843919810bfe17c82ff195a000c36a82dd8cd233fa09ccd8903d60b7425640c598ea00bc02d8d8b0e8e1d147838f730f5a334c09c880d09660bd406241398b02176c67f840b1e2a3302062c7451ee605ec0bc87ad19a601fc0a5400d8392401440681f103de03142c4813900191e362b081a08f0b05f40bc806f01b11e062bd89ca8b3f32246748d7918d5164e04087cc87cb13f42bf421d80ea119a0eec33d079d037602b800f173203745c68079032a0d5c1b483e5048a2ebc5c5821d00f62e845cb8077172605e4537878b172a07743c0880d02661efa1f2cb9907ca19645d943e5832a015c06e8b8d07ca01dc5c98079172e01ec5d08f7f17390f9600e801f0bd22d320cacb990f0a2eaa06ecb8b1732029402b8059011a06545d08081172e03744138baa81bb2e6402b81951742020403f835f017a0da413e8b97049a167c5c98b8b001e0d5c1f280dd1562164c11f459f97262e5c1af8365173a0c8417c8abc8b271b7c13b8ba902b62e3a1f2cb9900ae06545d08081172e09341af80bd06d209f45c58357048a2ebc10e8ab0843310d43d840dd842603720f3c17702f206f20cac3f3017a286206ec2190f3e2e52052c0dd014a06546188b8a83b705ec0bb8031178a35f45de419581ba029407580e717490376052805700de03745dd80eb17f5037606e80e517ad029602b8bcb014a2fd406f8c88814b01bc1f28b9880af00240ca80571772266c67080690a4e1474504846680af167c02b80a519d2195467040a5814a06540e8852702f614740be81db008e1e320edc057014a06542cf81e70a4e14540e88bc908a60da41ab823f0b26076c6818cc48f1b00ac1ed846483cf084c3c681e70b260864743459f8a4e029428e841308c9079e5eb8219000106561b4835f02fa05e42cf819504fe03620cac59f03ce065402b884f17b619b4667459f86ae0da44e8823f032a029402b80090b3e27141288bd117a608645f48dc50f0e3c7c4258e7f1bb9212e075884b17912fa65fe824d18e12f4e623824d17dd2f46293851d203a3dc42068466938b015c2cf835f06d209f40f3835713a208fc0528177138a23dc43e82190142313c48a840d1ee1271605289c5179305ec0be83d9009200aa4e2c19500ae167c075836906ae274411f852702ee145422989c48b3f0da40f3835713a208fc0ca80a500ae0024293817b0a3a14540be8bd307b611ac5e4802b0092114c2cf4bc9832a0d7c1b4827d00ae2f245dd80e5049a21420f3c1e707e60d5c1b489d1047e065405280570012149c28a8bd112de2f6c5f4845301d605dc4e2c999138a02844dd4be981d605ec0be804900562fa410c884a97d319b462c4bdb80120d5c1b489d1047e029480e84191ee12f465e48bd11ee219b420c8bdc97a306345f2859fa03a164e3368bdc83cf167c1ab836913a208fc00485930a4e14541ec81e68187149c1f980c293a311540524195832a332c5eb8057109e2fec06e89d0909f0da41af817d02f20364231827e832b31ac5eb805702fa05e403685e7032a03745fd80d9049620ca3c6c0471b65065663580a502fa05e44e880d9049611542f3806d17ae029402b836902f60d5c0be823f00020864425884f03e200ac3c680491e36065465b49d198d62f5c052805706d205ec1ab835f02fa09f45fd824d10a621440158047047e27440004bc387e625ba052cbb9174a02946658bc300ae30c4293851d08ca119c81a806918d52f3e81a8c62978705ec0be8bc51e4635b25dcc66f00ad286e04387471e0e41147ba458798ba32c413b8c28814b266c05285871756286c0be817b07b607440158053184210246bf4a1b80ae266c2c38ce117562f740be817b07b602940e8802b005a32f46c28c5900a2308450d81571879286e0be817b07b60744015802d17ba33846c28c5900a230848308d808b0f02940048587141316f41ed86071f0e149c28a83650a461fd420586b908a61a04346862a90f707445a64587814a015c293851d06be1454291840b08a6161c83086df07d23c9426d887b186228246748cdd1872286c6774a098a3a148c26d835f1e4a28246628cbb1992286c61b4a098a3a148c26d8a090cb633ea504c35f0a3a) (ReplayFast.packedGroup 6 0xd7c28a8523081e12ac24f80ed196e306466e8461091a21ec1348f1719d233bc3878af2893f017420784cd093d138608c8117133913362918515001e015c027804b095605dc4e381171331127e02e800f00ae012c207851d0a2a306460e857f0f01118665b8c19000232942768cdc85f304540c041df80ba003c02b804b1819076e60a8165099a32ea02ec4611922017463881df199e076c2f085e705f1076e230805d18e2017c0ed8c910012181416e8c5883bf118402e8c7100be076c6488591197a00d4004817702fa077c007807b0bc218145fe808718b21d1c3a2823d1e0e203405c900908663d5a0efc3db08c2076c0bd817d03be31640e7804d0055077e0ed805d08c231c4648805f0b2232f401a85e1010e1d1c78d8f070b7618142ea81df00960464610405d88c2076c6488179093e0f6c0f7804b184217840b184e11952017448044e188c2076c6488591197a127c1ed81ef009a31642dd804b1842020401a80870e8e3c1c78d84e10ba9127e2c88cbd006a00240bb817d199e018424f8c59047a013405c85e10866286a24fc0610b2232f4302804b184217842dd8061006a021c0b1874719523c1c0d5849f1a0e1b7467946058b2232f42dd803502ee05f42f0808702761d1c1098f071b0e02e22f0c0ed19c11646004858d809e12ee2278f9c88c3076c041800902ee05f425d8461005a00d401984b3017208f40484461897611840ed858d0b2217841ed81ef009e32da2c6c58d097611842c885e198d6017c644846317f603846e587fa8b2312ec2c8458d897611842c6859108c632242c9c0e117f516360ed846107b607bc02584bb183211840ed85af097616343a38f071e36175404083db03de01342d784e08b1b021c2c684630b2333a432a8c888b1b016c5fd44bb8cda12ea270c59111f112ee0ed8461097613840278593009a012c6248c810c9e30442c68bf500b6021c3a38f071e3616442ea459381da038c5fa858d88c6194c64c4589909e2fd2270c1db097613842c4846107b617842c94589801205dc0be80ed0162162477f858c8b27164c04345e180121d1c783866d0b19164e0bd817d00b2211c01544e19f3a076a25dc1db001219b4225446183b625bc23084e1005a00d433684bb00111386041800902ee05f42c9866d016602c42f08213047a1f1427080908bc310cc7b684b28bbb01642ee45938012003c3028593086617847838f6d0cda12ca302c04d001e020c293851d0a2a148c10985e11e361ed46288da901da02422f0c5dd0e8e1f2404380ed20de332a2eec17d02f2018402f805b18ce2fe413c80d88b2705dc05b45918232077a230c46119091636219844f1eda32022c4c009042608f43da8c48889705dc0be844a88c30184004817702fa112c004817702fa118405980b10866113c109823d19023db462487c509c31cf43da44618bb205dc0268c4908c2013c640864f0bb21f2a230c0b7042611843da44bd842602e225dcf9d0967113c65b444b805a00d40198c811892113c11e80b885f300b47ca41db80ae076c03c82f9014a112c6678bdd18e2116601790348897029422585d91f2a00bc5e5866d17ad112e17c8c850cda332a18ac3570a2a0bfe7a4851d06be1c1a0edc2f9143100365fd8c3917ae31ac0ed802f011a093400641db810e362c0ed42f98802015a173c44b18bd0b7602682dc84d30da41af831505ce0fa20e3c35f0a3a0bfc78b8c990d9630d40e385ef03a216f41b28523194209a436d85dd0e1e32142708c9d0d020f4c25e86730b720be217fc5ef03a22d3436f845885f320944c386050b4d09a628e86db19421b2c61a85150a460f6c04086df03de015c64684db009e012c6448269097615ec2bf84a916fd0b9602a81c885bb172411e81e884d330442468c80843b149c28e805700de08720e4c2350f3d0036006874480130024672416f8082036e4da87c50e7a3dba062c36906ae05dc0be80b3016e01341204063936a10cc05b4037958e26d2004c5270a3a03142338063081a018c1ec800917c2013c0e481ef18ea2ebc0628bff00b6038c01b8c5b00662e240b7808701b6102c67f41ef82f605f40e88081005507260628a1880c714542938451198203145ff803718b600245f080631f3a084c0218baf01c6016c09dc5bb00821e0c7b740c5806e316c0048be10a4e14540be8179018a32540318213039201ec09d80d919821144125826f04d201042dd8f9d1a1a31d402185e1175e017c6888f6e8393031464a81c900f231d466980c5192a072403b8c3f02ee05e47bf8fcf19590726293851d02fa05e406c826f08c904ee0628c9502fa05e403d80d904de3434205865319fd031601b800917c20da41ab82850482018e29381770a2a05f405b80b1009e114201bc00917c2149c0bd851502fa0134031800917c201340bb817d006e30fc0e480c4806f04ec293851d08ce00245f0804d02ee05f401b80c5992a08cc058403780de2ebc01b80c518ea04ec669800917c203b42c88059010e00c40af8c251fe233da0e4c13b19a6031463a80771cca2ffa01bc00917c2013428a8527006d04ee02c80c518ea00245f0804d0a4e05dc28a817d00ea01ec03f8baf17fe30fc071813b1982114401a80b904663254126866d010e33fc3a2880d03e207bc2f282f91a2a1b54656413b80fe30fc03a8baf0812)) (q (ReplayFast.packedGroup 6 0x104c06d8cbc805f00dc02e802e8017042401c80090a3a148c03a807300de01c426c812d014a3e74048844f011a002a096c35f06d209f40bc89bd1356272409a8c35186609345f6408d82fa05dc05882131f3a10cc004809100c604b402ec5bb02dd00e602e8411007101760068039081e065201cc0390a4e147402e8417021202346488ccf027e31c423381558a4e14740e38464827f04fc0be817900da39945fe81db01b104fe039806f18e239945fe4109801e010c02b408d821200240bb817d011a0872084c21d0212018a09dc06f08cd04b665a8c631cca2fda084c17702fa02cc21980b10426036c2d7816f0cda000206dc66d196d035665a80ad18c5032e293851d0a2a148c6288c47015b01b415e406398923204020806280bb00e4006800901ba163421040398dbe0024006841b082a2e7c06e817702fa1b6401c823d009a02c201ccb9d172a01042dd836d0a4e05ec1ab851d06ca148c1758bb70ff21e1c78f85d5035612240aa8b8e806f32dc0728bf6805f00040728bee805b05ec0be88cd119e00aa006c5270a3a00dc2328037005e002402e800d01960b7462785ef03a200e401685bd0c0e02b465a83d9089e169c06a862a815b332c07685dd0159032e006800905ba00dc0178c6700be00e466580ed001a00b40048c4f015a12ec65a40ad8066021c3a38f0702ee05f409d80ad136900de01683db03de036c42783db005a07bc01b805f00b62fca01bc3db005a00e4096817d02f6036c015800d00ba102c01b866f196d00de0e7805d08160f6c01681ef007200d404387470e8a3c1c4068037021210cc4da8f7517a6032a084c02d07b607bc0e7835f06d209f401c817702fa02e4109813b17a6233201bc17702fa311c01b80ad0275036e006805d0012102c1ed802d03de00e41b4835f00b201ec13e80db05ba042206dc01d0bda0f6c2de80da821304b4084865b196e167c01a8dca821305dc0be8c5d198a00cc09d808704261d1c05c8f07178d00de6238c630066360c4da400d805a00e40178057014a00dc02c801f199607bc03f807b187200340ae8ca481b7181c32480db0b4d00de3378038805f017401b802f006204246b68bc5177a105413b813e821300240168037006600d408484bb18990426004802d012305dc0be808d847a02c201bcbc3011a0fcc01c800900ba16f428e8607021218ac3168433089e084c11e80911f72071c0ff80ed18d600dc25941ff80c204ec5e741c782fa05e413c807901b104b60768592812301840418091189a03b450d4109805a0234004817702fa02cc31480b081f3007c7c840d58bd2181c2d185a505e203543038314811b002402e802d07e6023402b801d0b7a17a400f86070b4e0d9429180f90d021a4434681eb1f1218b207cc01d0b7a17a400f86070b4e1ad406a408d80c202940438745101a1d1c02b83d300720174293851d0a2a148c0e3812d00fa3e542c0858b0bbe2f946028c430212023439b80f902ba161a096c3f305ce094409641c7814a015c03c90351f2a177c63c40db8a3a0d7c7ac40d58a4e147406a864880c700240bb817d016602c42198213047a31242dd80da807301740e386d300c6149c28e846500c6321403081c71912017420a8c81006a095c01c8ca10bc607fc7ca817901c62fd413c8fa6807332842f1817b02f2317c26f8c35007212d41fd814b0fa20bd43a587be84af328412b80e317ea01e403b8c5f09be30d212bd01f194107fe02e81c71912002402b8bcb003e007412b8c990bd207fa0e3cc890012018c642806100ba16f404183570a2a323420f83d9038e015c0528bcb003a00bc3c78087162632643a48ca10c0e17a43ef8f490af618ac219847881ab035423341c7801200b425d406380ba018c2078c8c80c7018c03f81c680c70f6c016805d001205ec0be80570056112c205840f191a018c0e3c15f186902b621984bc80c7323464081cf189216ec02b806318fa13b42648c1080c732343a882c0805b003c02b804b00c630440268c4900ba002401680ad058500b603181c7190a003c016805d0012317c64481f1193220a42c441f18bda003c02b836906be09a40efc46304f9071e00780570096018c608804d1892002402e806102c631f40568c5f038e17a413481db84960af20e3cc5f1932077c1fb8bf4815b0fa40e3406383b625bc02e80630bde076c00780570012149c28e826904f2119a031c0ad03b6003c02b804d009e00b40bb8c63188e319c0308c6b01da021c09d874704263c1c03140ad80be076c0078057005a002402e81f10bd209a412580ad057a336c66585e501da208a15ec5e7106502b600481db00ba07c42f480150b7a005c303800f00ae02b41ab85151e9107c60f6802d001e077c0f88bf9031a300a0f8c05f01c2021c3a2880d1ee635e43d68cd683bf0da41af827f1205076e007805700ba077c207805f0bda0134025804f005a003c00481db03e2302c60c80ed010e04ec3a3874504263c1c40689b51af210cc80e8c2883e3017c026802d00120bfc3a387451e0e20346bc846101da07c415e8f7518ae33ec219813b042640720f8c04d001216042dd81f118ba092c1344461800235ec66e42ff810e05940768cdc84d3005400b85bd06ae1454303864905fe02b631580ad0c59077e0ef805d0bda003c02b804d0096013c00b80090a3a) (ReplayFast.packedGroup 6 0x18a63a88afa862b11f40d7406980d23c2c18a8b708b171b1c53b4315867a01a414d83148b130aac19040698e7a2b7419e80688a3b11d422144cd9dc61b1a034c73d00d22b721f4c0d107c501a60348315871a0f3a188c50d05f71444237425f87fa09662b58464831f15ac26640f98a9a0c52034c0690e7a0f3456e406995f61d3407c8069031d07ee3ae876683c30ba4350812480d30aac0f68285071a2b0c03485d714ee0e9438e8afd0de607cc1f4877b0f3a097c12c8637040614747a940698e3a2bf40aa80bb093601a4039418f81f22bec18881fb0e2a1d4207ccafb03c2063c155832306421d1c35c86c50d860aac2cf838d037a05dc2d180f9029a162c01482f085ef01bc044801101b1063e0f08afb11d223942eb8ad314ee1d4409987f7029e2bd40de818f1b6a36e417d82f702422bbc273858885ef152447288e905ed063e0bb87f70a921bcc2b880c31e2e163422f811d0242063c2f0c3df0a510bde2c680c38ae204240618f1683c32bec0bc81e105560c8c1c685a30e8e167c2c582f705e1162e38e898c85ef1c744c841e19586078456942d385a60dba0f0c74d03c20bdc57d43ed8f4e1da217bc1b3050a0bdc0d3871d15fa055405d86bd0b1603f40a8800f024a1a8447288e90c7613ec1f6458b8e3a2bf42a488e511d21634126858b02a90bde5178383073e1c7457e8155017601cc31b80bd05ee042c77487690f361784101825c8bc31c7457e80730de623944748179071a0dbc15682d701760554231863b01a20fb402986d308410bde38e8afd11ca23a42c685e083c31d3457d88e911ca07843a7875083c32394474862900e2203c0d3882d055e40e40f082f70b1a09343a8c71d15f91d3e2a4857500e601bc044849d207207842c6824d05ed18a61c6807101120784314411f871a078408f82e88e9b1cf456e474785561d1a3a4c6ab0e211d1e35f83228b23030425986390b221dea28ec51d06dd1d1600c80b28e7b1cac57d471b8d7e0552387c7fd03611b2e7e1880e8607139c777405d86060d3412c825b017a1c3c02e81b086070c04181812f0e1e06c405e825e8d9304cc18244018a9a1002363c5611eb9193e05785510e3518b669f84d88bcb042c2f24629808a0ba2308c0170249181631c874e8bcb025c0c042f7871a0bdc17445e38d3609422f0c63b00f5133626684d881b711d429a80da8bbf0ff420f43e987d22b0a2eecef11e91175e56180c114ed17561fe84688ba310f475845bb86b60ba22d1c6f7041a0dba2cfc38d03c61a7c17544b38ac212ca2c9c6bf03f916463ce825e89db02bc276458d83c61a7c17740d39de61dea068c0d301a1162e7a5807a87d329dc1f48af483430e940d0458988fa3d42055c11f01550fa606083a507d1161e3cc876e80bb04bc02e40d181a200aa165c4f5059516161b1835505d5160e5ac81351525160615786808af70bac176805103d1152615786911e89149e21686108a471a7c37144ed8aa2065a1fbc6c907ed137e1498ab8899b147c23244bb84fe12ec14041f59dee07d41b744c9809a1e2a25ec137098512ee03c9014896703040d0449f95ce02345174479809e0fc2230c02102a1112e3958adc881f15c4389440b81260842200c121032d0fee32185a687ef1b1c2d343ed8dd61b94301807a87d3157c0d0403d809a00f21a4c13d0abe067a18ac38d024202bc0cb430789f60484183430987da1742183c3eb095d0bfe2d382f103ee0c8a17bc363048d0bc635c86c30b4d0b9e2b5846a85970ff426e41e5874a07920edc56503b50b1e1bc82c683df10a40f7416f8aae05ba161c5ad0bad0b061bd82ca82eb01dc74040fb82ea03ea15ec37f047909a62b282fc827f0e4409f412d870604b2084c571021106ae01f81aa83e315cc0f8403985ae00e201bc5cb006d01ae02a806a84af0e2c3ed42518aa6202a126c3b11ea6160c383423d8a7a345a10ec537022e0e0c0c241ff8ace36b2046c53d011907c61dc80d7036107be79c8452835f3d3c0cf40f3834206bc07941db88d614442bf41c78abe04d40cf4195852e206a0b7c4e51ddd05562ba83bd0e0d04fe34d8702825b14fc0c341098c821aec38940dd88ea03c206dc0f10eb21d6c77187d3053a068206ac6bd0e25032e3148752818718ec2d340918aee070a046c09d030d01ee35d904a80e70ef4795406385ee096202ec30906920c1a01cc0ff047500de029883e805f15242148584801b01c4793400b801a002c02e8ba1006e0024017803917322e345cb824d00c610041af836904fa00b2031c5270a3a07c42354039807200340058ba501ba01745d083db173200bc5c680e503de012c2668b8e80bb00bc0614037801a002c0ca402f801a002c017807b174200e45d48077172612e428e852309b214545d2857f0af62bd2017c00d001603740bc8fa7049600bc5cb884f015a2e82017c1c7001600345d98b990cb62e92005c109001205ec0bb817d0016015c7ce80b1012210cc227821300c600dc0e8802b07b605540178848806f04240be81770016015c058821300123e742278433012205e401b8fa7109e092c065805d01a900de0058057021200240488f9d089e018c0be81770162084c219836902f60d7c13e802f006e2f4c4288853005500de00481090016015c0488f9d0866113c0be81770162084c031808d00ba))))) (q (q (q (ReplayFast.packedGroup 6 0x28bc1bd8171075e016c1c380cb15ce127c08a8331013a1da43b7876d0d621d743d282c90d061c14286826508ea017412980f0832b0ebc02d8387032a081e19d83ce832b2b0c57e875115f6016c31c82850de21bbc1d38069159628bc1bd8171075e0e1c0bc833b01962b9c24f81150a7a027423a87690ede1db441e879b0eba1f9407880bd0fbe2bd41f1855d0e221aac0ca86b10406094c1b7831903b22bbc09388010ece357a0ecc54b062506561a682a704b5010e02180b28223163c324405b80b62ae2087c07b01f7153c243405b80b60712067c6c30115016e51781bd130e01a4565827b0516043c0cc809b06fe092c47388e315ce127c29e861b08ea1da43b781950eba1e643eb8a1b04460894221805b03b20d341038509019e07c43aa812f0e6e044407d410f930e01a4565809b06fe0be41c5854f0e0a1d4c311861d0c260eb437881791dee026c1bf80690ede1e64112820306de19e40bc86f10ae607c406b810f1de2040c349863f047607dc141461187161c12243c6230d2e121a045c54f0ea61c1430e8623011518161d286048bdb17b42d345878d32121a145c611038908f61458587047918463088ab88ee30aa43b8823c8c2328bc13d838b00d20dfc04d8acb15861844102811503021dbc3cc82250c26186c3a98ae687471f6c59483a31675164e1db859288d720b43b642758cfa11aa049c2750125085610a86b084b70c8c0f6825a890313ec375427b837a09ec50f8afa84c31a3c240400584c200123c0c11b0f8d1a5634e86ea8c8b0dec29c811b0309112e08382b486930e841a4427b95f6274457d844b15a62b0c1cf8afb145e14fc0348acb055219140de83af05821da43d3871d15fa05543fb86ab04f62bd2322c0690c532b2c1988ad28af70ee44cc406780aa019a1fac13d0abe0c141fa819e88d7004c15a43fb8026006c04442fb8d3a169a133c245048201343dd426585222b0a131c63d07f5043e06b85731de218fc087862f0c1211aa034ca090bc601a20f4c60908dd01a60e2833d00d1069e6a086691a8901a63148f0b00d10506007812480d319141558a0900d218a40a085530d360e442bd870a82830eb40f383910de20aac1b7899b1dee06f43c0826704ca098c353858906461f7c0d3814103d21a542cc858f0bee0f7c17d86f10f8214a4214862e83d31c640f4478187221e0234ac391002e1a543dac2ed00a20baa322c629075a28241c88069157a0d8c1578aab0e0a0944381850d0a22153c0de80d70f6a181c80e8645104e18ba55eca09072201a4555857b0e052aae34d8a08821f07c42b9842908de14a4268810e950715841d4819e8f1b0ea43c64a6f8ee61fca3dac7b50505287e38d8750943711d404f80f494330e6c1e04a0995f618a44e8cf0b0ea1271e6a486cb1c6518b62b5862c938b04dc0998aaa87d70fac78648278a46209c37541e985d2233c0f449b58ac203ca4cdc6f7202518fe31f86450b4d266606b81f112de01f413e4991870a1e024c3c297157125be140827d0bea4052481c3910d65024e0498dbc91f33bdc2a981770e2e177430380ba8c5318a42f188f89203153c3a9861d0bb902ae2a8838f015518a657d862911f206cc22546298c520cf40e148f98c520cf40e240db8c36036a43dc779105b1d940b540db813e036a166c46b08d210b416648298d42153441647fb95062cec3638b288c531fec1c7817710f61bcc31485530e2e20a41de80bb1dee181c2ee462995f61cac3144757876e1d5a467c2e90b9a0bb243dc7fb0bc62bf4314872115f518a63148adc90a701fc0a8434f869e12ca414c1c30c5318a42f187fa862b157c27383148c5301a43fd838f105218a2302c0c10c0920b6090882c90a314ec30b86fc8c0b1814259434f8efa0d3a2bdc2eb0b9215ea427c3cf075e06f2425c587044901761d3879b0f4e017241fc3bf038920ce03b814a905b13bc772482987621fe2413c6cd099e15bc0d848258a12130a3fdc7fb0389202e04e8d668f9711ec3e547fb837a0ebc03483850ff30a7c1e747df8ade05240d847db873e0e9c5ae40638eee1dec398879d00c51f460b887708957148428984aa8f931dbc3cc82228c232b0c1448ab880d301a430887c904a11f362ba8ef08f970c5c24b47c98d3601a2308c611038906be2af81ae8f1714e43c547c59f4e003c7cf4745893a010c3a247b58fea11ba3cfc69b04a207121bbc53906ee1e2e08b818485ab0d8c16a82408bbb1bc40aa80bb0aea17c42ee4781875a0f3a12ac53902da09540c14611867a18423a4c3f11b86013c11f4611871a1844352c3ad05360f3a308c0690e920e341d883cf0f3e1bc41c683b102f23bdc0d985750d4a1a9c1e7869b027e1e042a48235055a093430882ee8e932bf45618069071a032c57387b50f1611d431c82850d4e2bbc29a83a7036628bc04e811703061da43b7883d0fae1d0434d813f0c2619c422185fd0a0a1d2437147b5871a0f3c1d787848f5b40e4022801b02491e7e03486f1071a032c1e281bd02ee154c12887170c3e08e438082d7032d1e462fa86488f1701a43c2c5e303791e0e2b88f170e0e18ec1fb46a5871a1a9431287028f030e3434d813f046a0baa3b3c68304721c0a3a7c09d03051d1e1c1808c80d301a431483b1077a070a39ec3831dd11b4e24186b70d221602293c5270b4d) (q (ReplayFast.packedGroup 6 0x132a480c64b02d2102467c40ad8dee1bcc324824b015923e621e8f7491cf057462048e398da01b4666487b8dee1bd40e783d90b9e169a420c6611f96344a3ecc7d90ee60af241ec61b0c322832419c5af1f6d032e1ce837305520f0406587b6905b045c235878a8d670e442a286b2904f0ec4383481b82663d74198887a8f9310a4790406b846601aa264c23309911e862f38f8a8f2f3c2c15141418a2e15fa00dc01b02811e063918afe8efb060c3f8857c897b11f42be88030fd612f23aac38b0e051d3e29685572032200239ec73d204e067a3a5c2c1204e071a087c31b02aa1874087474987761c52351c601083910ae30e842a8c47188c351870a8e830dec0c243698a7a1d3a183c6a1060d08961ca822486af0dec62a426d86d2002c3098357048900ce019800081bf037c136418786fe061a388c5590ab6155c55647018b960fc2364c5590ab626e2347c39d038d18e603e8fac834303040d045fb8ad61362293c5fb0b4d0abe0ea82ae88bf18e4750444f889e117a157c363055e149a33ec49b09ad19c6297852d15c50396072863901da34a231cc0e51bad18a601080130169183e08081248b3b073c2ce46058aa61c2a2f0c4fb0849175e28d852508c910061c784008ba314cc40d459d83a609022c8c5c90c65162e309800a8b1314bc2968a068b0f16fc2e182ea8b0714c42968b6889db14cc297852d14c10b561c682d4897f348c6a9843d1a9511262868448855b0ab41b382af0bc112ce29885330a5e299224fc5310a5e283223cc011001e0362230c5d11d6d117e2e3847888bb1dd40cf43f580ee01e42c44293813a28e2143c2870525039607080e51a9d0a4e55f83f515650a1e14982868893144423243f58512270a108c59d04210e9e7138d4302ae37f2143c28713790a4e149828d15610e8e2ab84be868b00642304287850e26ea193c50f0d01032e1d2817301950bee34782fa84030ef4100431b8a96161a180c0a10c361f2415e42cd821215c4166861d1e950b36045810f06a21c1a11ec0a10c3608f2132c2510c1e1c5a129c5c50c5d080e02d89ca820f3b8c7ae40cb9dc61e9c358819b04a60c0202dc2cd038601a406583b100b60e241668f0b0ae209943838203020e0f3c3fb86d505e60c6c116ce290cd23892083c3cd0406032c02d862907120ec4785829f0ae21c1c7a982cd0de61fdc179831b020e175c6dc410782ee0a0c08381751c5e35c41b7866301d208b44e3431b938a160a17fc3a10d9107f61d881fc85e30a0c41942cd8196016c15881b30e990ac61de81770de60e5c47c4237877a1c6c3fb8150820f117c0bb8193046e14a4083817483db0c6c0f6428b8d0a046c69a42758b4609d40f542838042006c06c427388c61072112c6250d2e1c0a101c593019508060bc86f31dee24020f6c10302eb19f415a40ff8552036e1d083f4819f0e4c27640cb95fa01a4565872515ba016c0bb80cf070e01a406d8207093e1bc4065855304a2076434b80ff04120eb43a483cf06de1b7436d80390476065c00d810712de127422e842281ff033c1c3820703660a2c13282510d0607645698ac314ee0e8c3028777068a1e8c3c08aee81b7033c14d828500b605dc1c3871d00d2127c37880cb0aa6094438b81d90d061a5c309861f047206cc1e683c50e02065c3aa82a701fe042c0948039002e003c17a82f101b62b0c53b8639074e158425985910c0a1ddc3bd877d03da017c1a287a30e82210419382c90e223eb422484b515ce1d2c23a82010ce103ce06080f281b72b0c5738a770bae11d41d389b4819f1c940348acb00b62b740678ab90712127c12881d90d060de45698aef05520cc408c82c90f423b8c0d9858a819f2ae438e882706f20e2419d81b3075a05dc37788e911ca2bec53b82510e2e07640b983a90ac21a0c34b868d15de046406d809f15ce033c30e812f05fe067c15387770e621e8c13940db83b22bbc30983a90de2239447483ad130e18fc16687770f2e0c5c112820306de05d4573862f0a6a036c3048801017a0b9c57a41758562089410188e511d20eb4067842906320a0c12f8174859b23a4472863f07521e340e380bd15ea15ac1664827930e06cc55c8ac314ee081430240cf87160cec067808b03ee0c9a3fdc38b040f0eac10347df871607623edc0bd05cd1f1e0a481f08b7316e47b747bb8d6e120c26b467b8bee19ea3d2c11910011b263bc87a90d911e6e10283790e611b2615483310d911e661be86fc87470e8c25987fa8f0304641a6c33105910aee008802102510a2e1a682a915260a2c59442218f2e1cc415d82208ecf0e5463747559dee0e544c44737872a0dba2eec23f0c0e09ee2e4862a80bb0ef437981791dee1774784405b838a017478581bd04f6017402d80690e6e152c5778a2f15962b0c32287690f4e1c6c569839f0552055435583b10fee2bd409b875186620c1239bc38707621bcc0bc8ef70f82177630f85dc8d871dac16046999df60b02349c04b024519fe1bd86451df61e0233cc67f090a0ad202ecafd00ba127c0de81c500b60a6c1dc83950412081c4cc449f8e3a2bea243c50d1c310c4e010801301650be601080b281bb0a4406e428b8522181202ec05d0379096e1fe842484470e54065405d80ba07120cac6c50dd101760ca8ad315fa1d4457d806915960aa43778ac3074e) (ReplayFast.packedGroup 6 0x3db4783881303d616bc00182e118ed000e01e8059039e133c2e68d130586000c36b831f11ce32ba01ec03d015a0f943318cd480b300f4032852700b2321c05684510cce07ac66a405980ca00f429380ad08a21bdc292851b0de600fc66a864d00b23362032c03d00ca2e8c06fc0470112149428d813a80cb114411a826f00ca07ac5d8406580ea0f94351827704f610441f28cf9039e1bd437b83db1a1e17cc2d385cd1a26122c03a80ad0de600ec3368649192e118c1258831180231dc03280de87cb11440f5427b87b61bdc37a81cf1986331c2e485f30b4d09de32980ac84df08d41ed80ad08a21bdc1b586f506c2073c6808cbf05ba172401f8bdf099e169c649843918e617cc682827f04d7093c5604235815a06ac0e4c65f175906ae0238e8481ef039c02f8822815b1bdc378845101ee00f4666852719c606ac01e8ccd0a4e338c0568cb90b5e1bdc37985f30cc21924645823304d62f64636867b109106ae3258cea815b32e422886f1015a2f640d58ce7087a2ba430c8ab483571bdc3788590815b00f4666852719c60b7432e8ce680b317a4324826f08cd00fe37b86f10b9208d4319403d807a114437b86f1007e09ec661403f807a00fc65f865f197101462f485d6807f00f465c864d0cce331c64185e90f2202b4632403d88a21bdc37a81cf00b200f42e1803f086e114a01fc03d0b8601640288451039e00fc36c86db19be059c653403f82161bdc37a85130de214842588ced0922114c30b8af0807b0164028810b08a2144c3788521007a1734258803f0cbe33b424888ce807f338c684843709222b8a01ec0590b66014401f845107a61bdc37a86f10de6073c01e8ce3086e2ba446d88d715d63dd430a85a70f7a19342e9880d1a0a1ccc7c385f118e6342c35787be807b016432f80590b6606ac01e8bd910923c1c4098832835701643308c8a82a70f3c4c4405988a21bdc378805901ef09ec673405980a2042c22883f30dee1bd40e78059095603dc2e68153091a237c24d41538dee1bc43158cf881ef01440858059095611441f981ab083e10740f5883680b3014422884fb039203dc0d581530b6e12440f58d01106e01620f5c6f70de209ea0d5c10b06b2144c04b8439032e2b8c08b8a2a81ef014422881c901ee20cc0d5815283930d641b086f10de6173436e86d903d603dc0e48be3007a12e20e4c6f706b20d8437886f3039107ae37b835906c21bc43798d01039318cc11a84b881473e1c2eb405181463724290851300a213ec25441539a260b745f540598b861b3416e803d1762325c0308035207a03b46c14051814611441f9805902a607ac5ec842100a21bdc37a81cf0b8609dc0e48ce7087a114a0e4c1c907c9114e46d845283d7372467686f706d61bd41b086f1039e0b7467381eb19161f3c2e186fb11de169c2f785e918da09fc675824f15891f3e1f9842083d70fcc01e85c30841054e02c80a308a2210464581eb17b208cc0a941eb80b2028c3e78ce71b9233b42db843d10923c1c0f58813083620cc671484188a21f3c6738dc919da1bc44208cdf0916233e578861715c521063e78dc900a2210420d8ce29083339c67685b70bb221044098f0710922f6404480191f65212601d88f88f9f01442e481c910720f9225cc3cf09fa26221f2c3590a360d8428986f10de60f3c1f2898880b3028c6e484510dee1bc425c8437087201642e187cf0c5620de2e186f70dea073c6898be3007a325c41b85a70bde17a463b818d1a1d20de46f841b091633e23e7c5c30dee1bd40e786cd05ba00f45d88c97006a03b46ab8d0f0bd221242d346cd8b861bdc378862b17c5016602883f3084201641fd812480b310e4028808900b2062c41b8bde8d4712745f144b983d611443798aeb0de22ba427e871f15cd07ae22888db07e61bdc37a81cf083a170c22940a388a20fcc60d84b903d6028c57186a3183e107c2458f4718591a8e3788ae90de61b746168685159213f419e898883d7306c22885130a4212c425585cd0db207ac61144b9886e10e461382dd178107ae37b86f10cbe18ac61340a388a2306c25c80a3183e07ac36c8669184507ae60d83f30dee1bd41ac8367039e0bb40f58017008e01342d38b9108422f043c785e9185512e61ac85130de20d9c29085c90b9a233c6138c2d096210dc5718ae90d0a2b22051c3f3039e138c05185c30839028e27183f30dee1bd428d85210146135c61784b711c2126e35185a68147028c25c86cd1812179c24d8c0e8147138c25583f30dee1bd428d85211336136424d8c0f136a1e8461187cf102e028a4dac6f70dea17ac2d388df0d9e122c616499b91c2169c2f5841c8d9b1bd437984b50972302424d8c0f00da3e3474187cf05ea205c36680a30bd6308a4c4cb8713112666781857c93132b8456e871f15bd1e4637b86f304d61e4241cc05118a517b67a386e888a718042d344518a4a144c22982dd08a116ae29385ec88af149428982e500d6115a293c1cf0b8616aa0d5c8390355133e37b86f507b6149a18fc4cf063d261e336865319350c7e37a86f30bf20c7c36649018cda2e9a33dc83905c117b643d85f31a0a324c32d8ce28b571bdc37a83db0bd9132e02682331f490db643d85cf07b21bdc292836d0a36144c0e7867b0be6132c68d864b0005132e43d85f31202343c63d85ab00be))) (q (q (ReplayFast.packedGroup 6 0x20720c6c115031908f61bf878a83930cdc3b041318752071a088c1730dde0ea41a7408789fa021a076c129032d03ae1c28130815b13ac05640df8266017e06082891b6d01662ad857c80531c8c47a402586fe08f200fc29b00bd005e014801f01be15d41de81c90a56044438d88270fee08dc35581b304de1f7c2a78025002e02cc014812501d622644438059112a155c27484bc81d703b4075897710c625ac08b880a81d7155c274857d10061fac0758137127e215c49c809d015903ae6f18d7302de03ac04e885e84df1ca4477424f82c63792076c47101d9044606f85750aee0714088824e843714cc10d424f8e52093a135c38503b9093e397895c839305e40e4424b877a1fda11ac1191035086e2be87f106ad07ae3ba857c839b04dc416416b822a05aa079c3a501e5072e2dd83ce83931bcc3e641ab8c8a0b8c24b418d9ac635846ae82bf04361bf20a9c3b10fed04ee1cb819682630cdc09841398a9e240a088c6f102ee154c77840f785560cdc1d5832081db11dc42e40eb822e259a06fc3db003e0f7401285711e163dda056c1170ef9028e2a29032810f0f6c1ec841f003e005c044406b8a8a3ca2033c29b1df9019635486ea80c3158c26c405f875a3de202cc477108501560e581cd0e6101463eb843e807f1db43f28494807b0c3c18640318b1e165c317400d8c0e044431540078a8a1842001c6f50dee000c1ec85cf10f600c40038cdf007e329c00684891b86115c645803d19c601547c3805080ab01542068169174d01566368ccd07ce195467885f119d50036018803f194e001c66f800310f6146c1b083670a42015467185270bd617bc26b832302c2059c61d8169183600345d34055806200fc653800719be01546e4816718350156018800310f6174c6768fcb0062000c43d8067056e001c66f8ced0b5a0d6401f836705da17f4653881310223e647b9868b0ce633c42fb85f9199a31b4471816109461e8461d82f5096a0034212403f800e00c466f800300ce0adc43d85cf0a26148416f883919da12b460d8dc3091e115c645803d19c616b401f80518caa33aa01fc5f30bea17c466688e300a233c201ac6c109ad001e01a8031000e338a01ac4150005001e018803519da16b40034035806a000c1ac83610de21bcc2508dc309fa115c0a940078062000c43d85d30812333420b8ba700c2001a01ac031000600d401f86f707b21bd42e78f870ca233aa01ac00310f600fc2f78034807f00c401f86df19c500fe018800300ce0b7c6768c6d0b5a0b8440884091fb6333201acce30063000c0188417000621ec01a85f70be2175a01ac03f00aa00d42fe80031e6a019a01fc0550062000c2e785130a423d1c01f40558062000c2e783d90dee1bd420680a3000600c420685d70006370c22b8031082e00d402a866d191d015600185cf0062105c43d85f11b86115c01a85fd00aa016402f8dc910721b9a02ac0030062103443d85f11b86115c01a8067056e01547a3866d00c901660018031082e370c22b80350bfa123c2f6805880cb321c63f8c6107ce328a02fc66d1825015602a80598cda327a02ac5ad0cda321c6308ca300da01463398ff71f361a2a01ac031006a000c43d85cf0a36144c29081ab0832105c6808cd119ea0b741728bdf192603ac0288f47107234242568c23091e01542f88d0b09ae12dc50840559926196c68240518062000c20c80351a020b94649841719ea06ac668887b0b9e0f6437b86f5195601440518c7280a30f9c0c68d0b0be23412018c0350006173c02880591072021c02a80310a4e16ac1728d008063000c43d85d319aa334460b82dd05ca17a42f7803117aa321c66c806518d101560018051006a015466a82e500d5015602c800300be115c20480551b85021e0018051006a21ec5d88ba305ca149c2f989871759016602c8051000621ec04385ab19a2321c2f4865b19b1021e02c805100be01ae3368c8680bf000c43d85f3130d016602880350006173c0e782e519aa2ec46578527099e0db46804051806a000c43d83f300a201ac22b82e51b862ec45f180590f1e343a02cc5e90bc101461f986f700060f6437a85cf0146000c43d80511736240432d8bad0bd22ed2028c03500b2017c336865b010e343c63d82dd08b20142043c00310f617a46808c7305ba11645ef405f80b200d4001887b0ba6325c16e84d31799016601a80ed01d2325c16e8bcc80a32f340c68be6806b00d401e81c90356037a01ec00300be21ea01ac0350106000c43d8059007a16ac0288424807b00d4041800310f6115c6e180550c9a021c21285f30079021e2f48cfd02d232ca02fc52700a1016601a8083000621ec2fe83ff0849015600185cf00aa144c2908138807f20e425640358106000c20a8409006a115c2f08dc2806b197c0018415006900f632f864d1a0900d63338c928007000c33180ac800700f429383db00b202b422886f70dea073c00183e51986340401a843917c600fc68785f30b4e173468980f718ee176c02f866d192e132c60080e3010e0ca440b8fca81ef0f9401e803f1a1e149c68080ad010220c43368c96807f0f9401e852704ee3402001c03d08a20dac1b081cf0006330c13d85c9007e18dc2678c8304fe09ac6324003807a149c228800303d63402032c24f01ed000e02c8035010600f4293842708a2) (ReplayFast.packedGroup 6 0x5dc0c981910de216842cd805f035a06a432480cd0a51062609582b9058e016c10a805f03110b1e09581c3057304ac06f8111078a09c625181bc842b0e5c0e241e5825623920eec55b03c90636472818991aa1c9c478418787fa0f3a09dcd8f0cc63652095c6b3037504460e981cf071608fc01340df82f21bc419540d988ba030406940b988fa06aa031c6bd082d017e0bc86f3077a3bda02bc5530275009e0138057075a232c4668289108d009e02b83af0756009c1a881d5039e0cf417582e901721a6c02f83ad07620e6446588a511e22334475820502e61584377838102663d744238e230182018a05cc01d1e25017e02b802707560ec44a482b706a20cf425489450e3e250c0dc81e0804f04ac02b83af114a02e402b83b1075a24341d58949075e0074013814b0266248400e802301b2017c43640b98172015c1d68187004e015c1d5801d075e052c1d6802301b2044446580df108d044602b83ad003a008c1d780d90756005401381cf11fa25144918855040a0a243ef8379018204446df8129057236ba0c3c8f707560eb4488890f0dde05cc1d7801d004e052c09981870eee2a0a0c3c3ab075a244419882a906f20e643d18731058e0f0c71140b980ae0eb41d583b1075e0e6405c812b1216264c49688c3128a0d6448e412b8256015c1d683ab07620e64376818702e6156c0c4892f121a2524490837d040a0aa439887771eb9062638f812a830f04ac02b83b1075e1c7c463412b8376015c1d683ab07620ebc1cc8909131a22fc4a1891b06b224aa05cc68304a20054011805706a21c142a780b90a56009c3ef812b075a0eac1d883af073207740c3892f1292231c4908973114225f41bc82a902e608140c480a102361da45df86b0830f009c00a812b042a22ac491892710fe02840c68186842b1bbc1bc8215116a22e445788a910e2062415482050fa108561bc86ef02e6085444889171276258c1028770842b05cc1bc86ef039e08544888935110608140c480a102361da41388d5c842b05cc1bc86ef039e0aa41ac887d122a191408d80a10ed2357410a8d6086b30aa40b986ef0f361ddc36341dd80ae0eac1d883af121a23ec45388fd120a21e4322818d899a1da202bc057031a06ec37886f311d623c438f88e4831b015c1ac81dc80af00540e9801d03aa008c0c6838b09460dbc00580570c261d4c05c418d89120f244658389070a0dc400a802310ea23ac29f80b1108e20bc2488773107621d429f88d1002a009c0e78123031912260e981d506de005400e802302ee02c402b43f783a607541c3859d0b160dba195c3af07163bda145c9590e3a257a0ddc8d106ee06ec0dc84b705160cb419d887511d6237419588d2851716542d284b70d52009c00a812310ea23ac46e8115002a00740448685051613f470081691c150dde27c85412065074627c854107ed06ee0dd854703a20ddc4a784f920650dde25b828d8e5623aa0ddc4b711d60744395894f09f215043ee81ba83a312dc265828d037607441bb871b0941073627381cc86ef12dc265828d0376074439584b709960a340dd81d1125a126c44e8869128a0dec1bb839b0ed61ee414c83c083a31224492888912b212b429c86850eda1f94400895303a224c4255832b855219fa0e8c1d103aa0ed40a486c506550a362658015004e122409484b7036a12f446a801d004e0cd439588c310d21c944c981ff029625140998c07051a3c2c48e428d851a032a265c119097b249425b872b125912e62a084f90afd128625088ea896f13f405144b1825e2a0a256c8890c8a253a255c331066624920f0c015004e07540e781e105d512a60ea81cf0ebe248a251c1770de20e5c77b44a18e4223c224dc92d066a2562248c8cb013621d2247c2a90ea10c7e04f809d147d0a0641e89d70c2e277213ec281063e09f2246c96f0917006400780b288cf15ac1fe8fb888571bb429b87ae841f083c21542f585ea1c1a22ec55b0341116604d884b044d0fa640083e9038d115e27a845387fa17ea20ac6bd0d1a0f9c20a44518ace209a20cc4ad111e12a220bc47f1f7910562b6871284a7154c38b825106ae094a204c54507ef158c2bf43f38ace151438382f51e2d06ae29c811b03550c5609a831487d31f943bc43e78c8218ec17243e587ca1c743928ade87cb2bfc3958ae087bb016c43243db8ae23d6a1ecc7050a1a14543838ef700f50f3e69f8fbc86db1d341b3c72f06c31ca456f4357872a1d9c1128f090c3e0b9217ac5f11e12181c17a41ff8d7e07fa1aac6070be60b921a7c55b08ba15f2087c04f089e0fc42e5870a802f005c08742af802e0aba166c01705990bee00b82fa8117005c0454329802e18fa131c01704c5030e00b80c2864b005c1f44323802e1e0a068c01701a107d600b81f48643005c1fb407b802e01ea18fc0170ec5093600b824c861f005c5f8420b802e082a186c0170e110bd600b8f4885cb005c2d3402b802e00aa0e5c385039503562b680d483f30ce479940c7818e0c940fc42e18dee1bc42de862a8307045c0c142df86c60d5417442dd85ba2bbc2748aec85bb13ac2738af48587004c7e042bf857e0b0c6d084371b3d0b0e21d843d1d7d0afe7658da708723b02043c4eb163500a63f287d4802f021c4748017005109ee2ba8f5283930eac0e44277866e3cca137c3ad0536)) (q (ReplayFast.packedGroup 6 0x21cc1e883d707a6055435583a30fda1cfc18b8807092a15f408c888106aa227c1c8820108e222321aac0270e52226a0c4c18911da0d54013872911810d5639480270e5606cc4ab418986aa0624464872f036625820c4c52d0aae0f441eb83d304a21c5c15886830b8a124c3f087eb098204dc0c488b086ab009c4c782b111810cae01383d707aa05cc2af813506561fcc39f877f033e0d2c3d9852d0647016c433402987a20f5c1ea8028838f0cac3f9877f038e0e947858912805314d4220802909290b8e12588b284e30f5c1e982e28147157c1958b730d1d009e013827109fa0c8c05188c5036a227a191c4fd04e2009c19180a311890c8e27e82710ad20c8c13e886a864715a427e827d0ad213f4138857f0a8615044b8838112f509f62a2857e84e31cac13e81b704e10b8e19187ed098109c61388027108909f642c8271804e09c42b3827d11660ef4171888b09fa01ac4ad835520d225421aac35509ce1fdc4aa43558a7e0f441eb8117007e0872171c271004e09f40da88b284fb009c1aa8567004e0f441ea827d0a7e06dc171857f0a8622dc04e87470ede1f5c30b844485c7009c1c184e309ee22ec1ab82e30f150d5e29f83d107ae0d5a13ec1d3004e0d62138c027096e09c413e8359836e231213ec365036e009c4648359117613dc2a0857f070614fc0b886ed07ae0f542aa87b10ed209f43a388b686b3009c29f81710dda0f441eb83d5043a045c3b4876d0f621f942aa855d0932125445e86830d0a138c1fe88ad0f760cf481986e50dd6143c40f84490d8a180c26c82e505e109c64b084b704e2256a194c4fd04d109c601388b306f225542ae832904e214dc01388b30ad21bb41eb83d502e21ec43b484fd05fa0d621bcc027116613c41fe85690afe143c40f81a309b10d960138355836e06e44394271836a222a0cdc3970619009e25b8271004e13f41aa837706ca0de44c28975112e08743b48ee31e1624640ff83a5128204cc0cd80c110c10de6376817307ae0f542af813506f225fc449853f0f620e243b483a103fe0eca1bcc55f02e60f5c1ea84e708560de21b2c6ed0a8e06e42bf85550ace25fc4c289610a6e04d41ce8388804f09c427e83550dda05cc1eb83d50ac20d9409a837712ea14dc3d88769043a009c44b43658ac20ea427e83550dda0d941c4427189fa0d5437685630afe143c29583fd0bf604bc13883a90ac20e22138c4fd04e2158c2bf83fd103e02f428785fb025e3ef42a381d106aa25fc451821d0d8a1da44a58ee30742066a138c56304e10ece442821d12790e260b983d707aa142c3bf819e86ab13f41aa89830ac615fc0e885430a8e25ec4b8889f10d60e0608b852b07a20f5404e83690ede1f5c23a844086ab13f4819855f0a5615044bd84e706560d543f6437d9506067c1ce896086f31fb419543718d7a3ef2138c3fd20663c2c0f9850f04e10d96295903286b31d1c4a6413d87ae0f4c09e84c10fe61dfc1a44357822e12521aac55f06561fcc3bf817306460d2c0e3432b87ae0f4c09a84c086530ddc4a8432585820fb4247432387aa0f5c3d742f994ba1c7452f404b80960be409240df87620e2c2a780de83d3181c0f442ad8b8a18240e74015802a0ab206fc01501bd04ae00a812a81b3005406c4321802a0d5218ec01507cd0c6600a835684a70054129430f802a1052186c01507e5005e00a8016859b005416642fb802a0bea045c01501150b9600a832884c7005413140c3802a030a146c0150649062600a818881a30054068407b802a01ea126c0150499088600a830e83a7005418641cf802a0b92015c0150055017e8238704804f151c819401d82b6059469b4015802a007414688d4803b00740e981cf004e0e1c12086130016017c18e41e189fa08820ddc4fd2065007600e80150376078200ec01d03773c2c18c401d87ba00540dd801c863b23ac38e88f086330a8c18c81bb879a0f2c0dd4319802a0f7439488ea83c31ca43918992837706e40f081ba802b005442342f5877200b2174c47f09de15ac2028034858f15340e042b98e4e2872159c7f50cf90ab61c5808a85170c7418c836e84fb146428b8f5f0bca0faa13bc6030d2909c640f87ff09b1088678c903282a30e5c302400f8026003c0a842158e3a28c2107c3fd206107966ff81571a8d07561d98363056609f20c1c539030506fe1c386a4835b0eac13b41998a9e188a0c8c379044106361b282ac80bb0e5402e4189876e0c8a088c72315e5033608880cd0332024400a852d0e461f7c1668af282570e2c1d880de82230334297853314560e5c0ec867081bf0bd47a940d98e6a191c1078320819b15dc1b685790a6214cc51884ff0f0203340d98a78819b0ec43fb8af7026a03342c98ad4819b0ec43fb8af7074206bc058c6ab03f9017e0e981d50de60ec41b7402d8de21cda011c3b11f410076250828a802b04ac3788015003a008c1ca805f09463bdc0bc81bf07ee0a140f2829b044600b423b88d9114a21d404e80d880bf017c09580b101be0f14088805b08ee025c06687230522036446340cd875a1c8c49040b1831a017e011839500be04ac05883b1038502c6011839500be04ac1384023802a008c0c480b1094603341e28026819b005401181890162128c06683bb031b04ac0c640cd8256070c00a8023031202d421480b10946) (ReplayFast.packedGroup 6 0x30a1abc0c3139206e402d829d04b201440614163876204f207ac16301e9022e2a9808a84c71c8c5c040c3818612dc12c4021872e0764010407b844a01ea045c35907760e5c0bb86f10bc6022c12887170d1a1a5c018826303ea3cf401c82b50c52015a045c39704a203ec045868d06ad0d6611283190ece0d5e13186bb0e910d562a9805c86971ad4131432b8c4a187c0e740c39392016c06182018e5e0802061c1c3038a0ac412c40598ae2030c30186270d3e0162193c037084d08c63918a6a845308a4118836e86371ca402d429d8e462be212cc25915ed09c637a8f36802f005c39d42598e560a7456d819f06520964516831b04e23c2c193427193923c2c3a3876f0fae1da4771809d0a7e185c23a871d06962ab42828f5d16b60cec0df8631016e369212cc9c9145a067c18d832b064e0274138871d04b10cae57289c90e8e1dbc3eb87691dc6027429f85670eae272453a832b0a0a0d2e30b851c865706847ae8b26864f1c745bd43238a6e1a143cc431b836e067a187c3a102660c2608b873c85ff150c171c4fd1e510a760cf81b915b509665bd847516722dec148853b0c2e0962069c0d30f1909c638e8aac84b3030407887590eb63b8c3e9829d034108063918b6e81630a6c05841c7853e09aa0d6c7291709067e0cf805b1391067e3948af6833b04cc1a74189839218e40d64173872a0c320a8c225027b15c4061411b85fe3d72061c7070d6a030a058c33d13210176084831880b3078c184402988c601ca013c5c10639005e00b805911e5005e0b98323004e1ca400b84b502a61fdc06a86bd033e0d6c1dd891302120b344a6802511fe089418c830f064e0c7200bc3230e5205cc013805d0762005c0cf87df12ea02c408d8903027e0cf434d85490a1a153c12685c912d208941778471120e042c0508028816305cc191872900ba005c058819e802f05cc191872909d2005a058c7df0339028e1d883db04ee030a00bc01704020c8c05184710162231409e8593128d02c62c982cd116e04f449b40a380ba0804058825880bb005c10089551166071c1388954802f080401383230a660f441ea81550d56028c4aa895b031209640a8854b0636005c02e8613129a23fc3ec843e83130c8c23882cd1299028e0aa86ab04020c8c051818904e2096423b886a84e313a41914259804e0c8c29983d707a626641d141898e1a009c191853307ae0f4c06c87df03120e8c39f88070afa11dc238885a81471c3401383230a66067c06c87df031225a44ba8471022e15f41e380a284030c8c01385570ab6067c10088bd12aa0ef406c83db1e16030c4b48919044a0094483420182a60b8a0b9c72f0645046e4ba89290646009c322811b0eda1f9405141018d821adc0e740b5872a0762031c3fd08520962013c32300c6009c27184eb09d2224c44b847f016a0dc445140b580c6009c27588930e4e1c7c0b9888a80c7009c03180b50af213ac0ce85590dde138c3938101036622ec1d48389025e04cc107893c833b13ac2748974820313ac4a840b580c6009c05a84eb12fd02d6013872900c60674010c5710aa61bc40bb82cd04a21c5c08483190d1a1a5c156830f0a520f7c0108013020202d402b419d932a25ec272872f033d018e3948027033a20844ca84e309d2018c4c1419d8e52009c410819d118a06cc100419d833a13a44c1419d8752156437784e30af20e240978133041e251a0c4c4eb09d225fc0a9897482a32554272895081470f441eb852d0929009e01380598e460c8a028c55302a1009e0ce80a3004e014402c8189033e1ca44c0815312ad067e4c1815312b50626013872b0e5e262a02cc0a3033a01444ca80270e52263a028c397004e0f441eb825103b21a0c028898f12fe14b42498317100a06244b0886f08ee06cc02c88c88313009c397898e80a3009c028819f0e5e2602028c39703b20144013835504e214b40c489810696255a138c2510e2e171418782510d060f5c1e8839703b20d542498317100a0ac40138981065609c20cfc251033e1c5a1aac96512ea25441a5c56d01bd0cae12887170b8a11dc187886084e3016445e4051872e009c1e883d707aa10cc38b825103b2184c341818904e2067c4c0805112e909c62198189004e0f441eb83d5131e25fc028c49308e201443f3419f8b8a0c3a0cec19f033a222a0cfc0270e5e226a0cec0271136028c44b81530e46228a0c4c027031225e429a896c831314b429789648147062419180a3026a04dc0ce889310e622140cf888b0fbe227c38d871f1145067e0ce8027107d06760c483230146067409b819f0e5e24cc138895b0e3e1c6c4b04271904225420cfc1890646028c0ce80270385067609a819e81470c8c0c480a310ee06740cfc1b311761f7c39488c4833b062419188770e5e2544410872912b506662a5812a82e71f7c44f40d98aea037a051c3d307ae155c26087f30efe05cc051819f06922a0c1a582710a5614bc29880d91146222c4468199113d036654180d912a225fc4b2897b033315c406f40d9833e0e94541819d01b20df43ef899481b302f406c8151123e25c42b88f1082a315c409540d992b624cc489894d072e066406c410f872e154c087805700a600dc1f885c702a106260c48323804e0c8a0c4c72303110806393895a83130cac0c488a3004e226c29685570656)))) (q (q (ReplayFast.packedGroup 6 0x32a0cbc4e90e9d061e1bf8458829314cc2be40ed88e603b2013c56b07fa13d43dd86bd05963da40c3825f004e01dc31d83811055029608a873c812b024404a824b03f602940a48196812b111c38b82510b8a0e5c2a980950de215bc0bc862f120610b4303860b05ce14a40d181a9058e065e36282ca831f02844ea418b8e462d1a0bdc117168105d6297875b0eba1f4c40484430a0a15f2052c72f0aee0e4c0bd818b0e461bc400682a1014a15ac5968b11004a077452f8a9f0e2e09441cb855300621a6c3468253055a182c30382e702ea14a20c5c72316c905ee2bb8393016905d60d482c6828f185c58e41458da61a7c0e740c59f560c82005c00b018a09b2024c04907e104a639189ce820316243ef849e806b0ff42b585d5006a34fc0ba40ed88e2283a075cdd301c6350a026c29b04120e1c02640a580160294062c613018902b629980ac81c314bc0668a70814f3a8c6a880e11bb100d61fe881e801b02541c38577001a00d4104829b040e15ec0de404d80ce0134120403589ea02540768387025200342bb81bd01d602541c3810101da081c19e8153075e05e401a8319014e068c16941018d6e0402053c56b0362121c0a180a6806b15ac1888405034634fc01a41298aee0034427411f823e1baa080c6c10da2040208fc41d084a043e024870081db03b400682ce81db02541c381790ade0ebc1a680ed01d50406195870281db0ff43dd80ed0c020c64195850f0e061b3c7de40ed844a1ba437586c50d82040434d85a3051607b422940eb812a02fe0a980a8815f0a6c104838705b6019a040c58f102901e60bd8788801b025400687df044609442a9810f0e2e0e2434683190c3e13d41c0840308460df426e40658ab607ac22e401f9cee0192006c01f001a025419e86d309ea07ba006c01f012a02c40a983870ad6020413580eb06ba13d41fe80790316091405f800d0ffe063a03cc09502a6007c0588829067a06cc04080eb04d60d741fe84f506b6047c2cf83f1070e0bb405780791f4e0f6c03782b8815f0ff42b58197017e143c3ff84528103025400f833d03661b4c058817702a60e1c1e2808109ea02bc0c583d105ae1b043758381041a10b40a380ed04bd02be27a8479105205dc2c683f1015e01dc3ff8fa70d8a05140cb40af8b1a13d40bb82cb08a60c44080850f0b46065c119823905de0abc3678272810302540a9801f036602c403cc17707fa13d42b58080803f025400f80af019e01e41c3823e80f302541c38177003e02bc03c80cf036604a40d24079805e0ba403c41a588ce007a054c7290f0101e637a836b00060694123401f812a0e1c03c8207036605dc27a83fd003e08241d681bf058e3ef422986d51f86203c212401f8ad613d41fe801f012a01e40d98387040e1ffc23c845305b202a47d3806f0745055e7028d4f02ae38da05fc351048a07a4315401f89ea025403c81b30ad605dc0a9801f07fa02060c383d708d234fc3608174803f0e1c103856b04120eb400f82c712de0acc040862c80f302fc1158095053605dc1c381b3078a0f341058fa7080e01e403b8687058e0a72105c4f5017e064c04a83c504560a6c2b5817702a60e1c0c386c50d820b1c2ea81758c1a192205fc275012a0a6c1c381b3078a0f3427a817702ea11fc2a68fbd032e1b1405f827707a505d623c828302ee04a405481970a263ef4362817505e20dbc2fd8407041509d627a8095078a0a6c0bb8153070e061c36286c104ea17521eec72314f50f6e7d38077080e13721ebc50f07fa114c7de881f0d8a0bc20a2c51305a6051417843d582021ba20f7c551015e193c0f7862102020e0437441459e660fd40a242d78d3e0b5c1e9c5a302010f462b586d30dca1ba434f82d71f7a168c28f81cf080a17a4232423f84120a6c0df823f06a220e2094c28308f204a21a8c2450b9208fa13ac0ed1f5609d4324434d879a0252163c5210cf20dba151c72915090a2e24186790b46073a0a2c14504160a2a130c2a9022a0d320cec4eb033903563978729140502d639783d0812b1cbc04a847f0aee13bc05a83d10ada092c3f486bd0fee035426b835b06a20d741af85f304c20a8c0e782c70c190a8e34e86e10b7a170c1518240812b0254397857707a61e7c1e843d38aee0e4a1e8c7230e522dd204ac0910e5e111c39184f504961ca45ba85530632025418843cf883a012421243cb9f861c620c7c3fd031d0f1e08b8b7885eb082417a404d809a3e7a1dbc723142d0ece27089a5022a27ba1d1c425083e17041f8439d841a0912013c3fd04be177c01384248727092c0e143898aa61b0418c437d86fa203a1bcc4eb142d0b4e2878792834b189c31081ce828f000c16940ed8c9200341bc40a98a1e121407640a78f2a051c32440958346025405481a5028605242b7839302ee0ff43dd82b50b460e041c48197014e143c28980351ed50e26798804508450e063008603039d0c4620286c109b9088624184da828f0ad42d14095828e050c1058094814f15bc1c9846f062210bc0cb80a9044102560a18393044204a405381970a2202521bec0a9008a015a1bcc20d048d0dc6296852f15410d9639183598e522aba15cc6cf0845092639187291439090e11f82430b7a092214ec4f50bf507ee0fd872d057107ee502871f140505b60fd816c82c70a7412c822502c6) (q (ReplayFast.packedGroup 6 0xb441728143056a004c18980ae810f13c42ef404585aa099a01ac0d703a900c60568057000a00c403c80870b26023401a83bd02aa1aac397853309d22d4409b8045167e1a9c0f88b5f161a05bc537823c811b1cbc3948b62810f1cbc52b40798e5e2d82022c2c10eda1d94070808716a100d61528031815a015c00280ed059e15d40aa812b03321aac295803114c6268c2ab84e90e3611dc4cc8096806303b405682cf0aea04ac29581550d56066413d838b07621bcc02b80050e3600d40468f5b00621a6c09f833d049a171c2de85c90b0a0bbc03c8125001e01142da8072806313a42ab80310ed21dac3f588050afa3c2c06980f1026e0e7c192816f169103c623b89f681db015c07640e186620382076c72915d1038612282c0812f294404b8a6081bb04dc09a8a9081a711dc4f240ad8e46015c575403580ae00145724031806a00c202bc72f00ad025e09b8302810f0cd40b54057800a00e402b8087012e0ac42a9839704a2080448181d90d0611c43918230812f015c1b34087888e015e01c81b3000a00e402b808702aa1aac2ba81990a5e0234238871b015a034c2ab84e90afa200c40288090fd61dac3e9875d01ba025c0b7812f026e01cc51b80e1017a0a5c078409794a6025c51e40dd83f608d44cf40d3800a015c04380390aea066411940ad88e2066429780ad0aae13a42be8803100a1dac18b82bd03da2ada056c52f1392034c58c80251e1602b2046c3af02a1021e0028057048214bc04687df08e21c8c06e85570afa021c402876b057a28ca06ec2410a5e0372046c00500ae090429781630aae11c4391857d100620143b583170fbe02340f78a32811b26a40f68a1680af00e40d98039000a023402b4097813e04dc30d8218811b1ca423881550d5614bc2bb819f0aae13a42be8803100a20243d387eb0ed61f4c3ae871b139a2b5409b84c3146214240468369013a110c1a083430cca03d418240578a5e00140d6855709d208fc2be88050ed61c8c11d81ef049100e607682cf04c201441288683072e14bc0028039153611c42ab84e90afa178c0ec88051512092c54c403981da0b3c13080510e2e09442e28613072e05dc379852f000a156c131862f0c16181c238826d09d204d42be834f100620141cc87eb0fa61c541b786ab09861424221809700ae3cf401c426d872e178c0ec8f3d16862d9c04a8b5284c703b4167835504c303b416782610e5229e2130c52f000a11c4394835709d204d41a783a50742164c7858b2a84bf1ca454e42538e522db2076c00501520b3c2a9839704a21a0c1ab872301da07644818471046103b6076800501520d5c128868304821c44297857d100a0c5c2f187df0a5e2bcc3d28ace84970c5c3d2423196d6065c5a340dd84c608c406e89c8848b0454235424189d213ac10087df04c508fe239824884771ca453641ad8e4606b211cc137026a2a3a11ac13702dd08ce4e4852f0aee28b457682dd01b908664128442841b1a84240420b87c20afa0fdc9a5057a27620fbc137026a26ba0f8c38d0de61a6c09f82250c3e0f620f6c17108fa1e2c0c1811703d907be1b48747022e2bfc3ef8af283db12541a38218832f04640cb4175886a12520a1cf5504de01340fb832a815b1f7c59840058e5e02b40028ad8815b1c8c0a9800515d500d6160823d169100c60fd8a3a800b11c401a8005077205e42bb80ad001a02fc37881f10f8e07140a182510e2e0e5c34b869b0d1a00c411d81f4817f092c4c440ad800a00d40068f0b036602fc3ef8723036202b4519852f15e6034e27580dc815b14bc4d48a1706f202b2043c52f0e4606c451f8b1b010e02b2002c0350fd20f7401a8f0b0aee070c2bb80a90fbe00143c28723159e2bcc04a8ad6800b00d4054838b0fbe0eb40948473001a15dc362833b0ff6001414281e7037a09c438b82510c2600c412982ad0c0e06a404f80d315e613ac0ba87db01e1034e04f84730fb6034a0d4c723157504062bb8723047d03864cf809f146d02562ad823280cb04cc1d080a4806b02540a980651582019404a852f01c21f7c3918b3508e213ac00689e91602037404f861b052e29140ba80f102ee1c5c05e80310069038603280cd8e461ca459e406580ca025407081ef0fbe06cc1b880cd020103860328095096606cc070849e80cb02540a9806481bb11cc04e80ad822e02b40c185050a061dbc3b687d70fca110c105849680cb0034391809503da03745078b1708ee01943ef820c80cb08141448065154e06cc533882f030e1db43b586130fca20143e087550afa152c341850316f20f1c24b40dd8352025439181ed001a03b411a809f03ba1f7c11c81b30e2e094430d8aa900621a342758253055a05d430387db01b908e63918235004a28ca0d4c72301da07b4378800d012a06a40bb855303661c5c12887df0bc61b2401886830d1a0edc1bc89f30ad615f41568119100a1f2c2944235801a2aea0f6c723046a003439180950aee092411c8359047e009418d81ec847f0c6c58e423983ba1ca458e420b8c26082a11ac72916f908ce27582348457024c76f840a83df07bc259420d89d62de2105c6830ea907ee1608b0283df1f7c27641ed836629b20f5c6170c362a020f4c68d039d06c618f89a90142277a0d4c9a9004a277a062c795018906961bd826082c700340b140cb865e) (ReplayFast.packedGroup 6 0x28a076cd6b1b3a059c6d3402f81da00bc0b481671a5503b669c8e3102ca3782067c1b10136299a049c0930c36033a075ca3b0c322992068c1eb14fe186455240c98502095c068861b0191036614880f281ab157c09a8308800b001410140d1800a282a064c00513b5031e00289ca80c71aac03140098c62002205ac71b07c9010e0478042815b08242ee8ef4815316f43e140958dea1bdc0e7406989fa40cc301813d07620ef478c405b80b6018e1dd80c880b70d2c3f140579dc612c2028c00509bd00e60028adc806300140344021800a016a00ac0051426280450a81d3142d00163978015000a02d43978f0b0062001400a8057004100c61b08005800a00c40548223015a031c018c0391e16054c05487df012a00c400a8057151629f4546847700c601445104031815200c411180ad0062031e02e80a8806300540688f0b006200e600a80d0806302a40288095002a00e422e87770ed600c400a80f1044e1c8c5854031812a005401c845d0eee1dac05487df02a600c45838227149500c623b803908ba3b8c401855b018e0b3401840c7946a2c142728148812b02a400a872313e6035404a80150e4627cc063805d13a5035600a80a90e4601444f940c7802a1c8c4f9899d004a0b344f640a9802a03aa04acf0b007100c614480c103ba1744524401580620054397872315c1005606c803103660f7439180d508ee02a401880ad01b2094434180c7012a065c00a8ad6818f02a43ef80c6802b0cec00a835681b302a401880d9015a088c0d440d981520e2c01880ad0a9e1c1434187df01aa03d4063822709d61dac0d588050a0611dc0a440d5806204a2054c0310151031e018811081570a4c5864091865e03da031c55700c500c604880310aee0494010c57700420702048c57706da00c6785810101b200c2031c4e500c500c608081550d561c6c2ba81b302f2054c1df86f30aee09642ab80d508ee0c6c01884e901f2295406382a9073e04dc198848f01da1eac04887ef0155035639489a701aa27ea080c2cf00a2164c08085770636054c16783570aae15c441386ab14f2046c56a4101859e1ca402889cc81f701c40a640d981b2042207cc4e90aae086a07bc373143103d63918a32816b02d405640ed87f205ba075c7291599035629984e901a903960bd80e1822a046452c40d5826e0382068c723159d02d605a818a808b0d8c0224003800608a205fc17905e900561c5801501f61d4c30e8601017d033e30c8b7c819b06c450740c7948603645204093828e2c5a048c72914d1001607a82b7000a3c2c054406381a20522006c0e501d6117a002c09100ae001407a800d015100be1278d3c801b0ec413580f501da15dc0f381bd001a03e414f400d8aa20ec42a484b5001a0ec40e3400d819e04741ef86f30ae211b2002c00501ea0962002c093005e00e40a9800d000a0e942ad80c70492068406081010ef60814144879d04ba18dc03140c782720012049c02f00ae001409c815306c901e619c8194805f00e402b872f005e080412985e30272296c03c802500ba2c3a017c005016a04e439787f706be1bcc01785830e522da41cc81f316aa097c0ce847701a900e604980390e522c8a01cc03901261c8c1668b248073031c1df809300ae00e459040c781261cbc58f40938122015c39480f5054603340a98577166e13a409a81bd02a62cdc1d8826b067a279c23b80930742031a049c34f09fe024c0d786a10802048435586e309920bba06fc16702c21cf2063c5931655024602b8090812714c42968b3280b3031c07b40578126016406f80571641037e049805901be1c8c59240df812601644f0812b0aee15d406f831b164501660498059015a04e40664059825606cc0188059025502ae261847b0f91016602c80aa81a31fc41134093812626fc08380930e5e03440828031044615dc18d8acc820f03442ba80930e5e041408389eb0062037c39489f0820f024c39780d1020a0ef43fb85750aee00c4148812b01be067c09f810706362c22083c53309d2155c08382270ed62014331857c827f1ca4526412b81261cbc0688447020b15dc0d982b113d60c6c5a240d1812615dc0688105044602b2068c72f0126062c1d7817901a21bc41c580ad002a153c2cc857308520ffc2948fb904560a7c1b787fb08950416124872306362d3a078c723149d03460498acf0e3e2b3205fc4f507a9024e04981b3017e04fc0188059877a016205fc13f012602ae1c283bd067a1fe2049c13f0aee07142ba83bd0aee0ac405f80f1012602ac0764093856203b41838092815702ac067811d01a20a344298fb8812715d421481790de61544294838f077a06341b7810500e6024c05d4105820a0d1410883de816b02d42a7812a827f02b409c80a88257240c05a412585620712084c031056202b2083c205030d03d634d890304a2153c01840f18e36262200ec3a7003a377c0af8d2c81af17c40e740d3801e18d2057c47f0831025e1cd837507821ee40b8811505521e8c3b5818503020b141648501043e085c0c8408d8f6e141c083407b87061a14322874310a1017611283950212054402e835b00f63d2c0f4870280f7143c30f832b0dfe01ec340405f87220c32016c6b905561a442c0844d0f6a183a009c00704ae17141c585450de20eb414d8209037e002c016805f0372))) (q (q (ReplayFast.packedGroup 6 0x27ca015ca7301e226b200cc0c70062000c19d817f076606dc0798009818e07fc29e80510056015400489c90e3a158c27986c513e21b9437487410b7e1aa43b48057003100ae50b871d1429002602a871d0075000e063817f00620e140db833d01a6018c0ff8207005a00244e480510006285401d8a1c8013031c1c282ab0756034c19e84f30d8a011403c802b039217bc03e8f3b0162033c02f800880070eac1c2871d0c2e0e0c14282ab0a7a285c10e877310761bf4341844d05d6075c42680030602277a031c0d3018e06dc00a89f913f626bc10e87690e3a1fac4fe8451004e1aac4e481f70abe0c0a00ac015002f0ddc063401582d6005c00a80310a7a29cc50b871d142a1b1c06987770d8627ba00bc0c7036e005a02ac9f300f6287200bc015002e034c4e7871d139901464dc871d136d005e06384b7002a0144018853d002e0422028c9ad13e2054c4f940178d0a273200ac015018e06dc4d54015804e27241d08015006214f43a589be802b009c4e480c708a21aac0e9870d077e00c40db80a3002e00544db83a10629005e063833d036e0e1401389c908a21aac4d583830dda04dc0b883a10abe0d2439e87770ef2042c089810d0ed620d402a87a90e7e04b442880990d060bb415380db0616037c09f806d0bce005c7ec4031818e00c44d9806313fe05b44d18051141e159c0e98a0d03fe009c4fb89c90742035425c8a0680a301444f680d30e3a2832031c05113da034c088405180a2283403187df140e031c0e98a0f006226cc0dc89a3007604aa031c9ff012e00c44d989ff00a228340a080c703fe009c4fb89c9011a03fc03189e480a300c44d980c700a2283c0ff802713ee27242af80651346051c0dc89fe80a300c44d983a90ac21c844ff805102a22722028c03113661c844ff85610752031c2b184f3037215fc4d18065014a01444fb4151818e04d405281b9134505064ff8335028100c606381b713fe00c404bc725141d00c606383bd0062275c0b9811080630ef404b89ed006204420a3c0c71346051c0da89b2828f268c08880c703360eec4f2808d851e02340a0c0d313d904463958a0c812f05ec4d18295018e025c0ff89f6814328344d380a113b900ee2738539022e11f42ae8171075204c43a5831507d21ddc356876b062e060c24a81110b6e00ec7ba87390d1104ce0da8004825f122c189814c822b35dc6d381611b39010654d813316a500ce00080330082352a07bc0f702a20502075ca290c3603aa07eca69022a02fe5a58117149902d60a38a2880a304bc286850f09e6116a022c6c503f100e61c38206806b00e407e8051050a0a640be8035016a2b7a01ac545017e0e5401a80450e1500d601a80be816b1be405a40358c4a00d201cc29900710406034810080a30a1407e8051050a03f40be82090af60782028c051041215ec0e14181816e082424640fd853203f20bec29705322aca0bdc1b5018d0186092806082f338e43318e3e82ef2a5c38e8a9482eb10e421e8d5282df10dc690416d8372031a0b5c1b7018d0226044842682a7158418740ef82da03ba0a5c4f107fa40320a2c2f708d210440ed412389fa0bf2090cec9084a19ac7508f431d363b140368ec90bb2048c00085b1024220442ff4123879e10742e78153000904867b98f8e81af19d406b40fd93860a4455f40cd8c62024c0648d94805b0ce401640c98362033202cc33700b1017e30980c8808b0d4c022403180be00c2069c6b30061025e1998096815f38240908d66812b030c0e9825880a7059c15f402b8b0e148a00cc6b70441004640c80fd09fa040403f842700a600ac00887190576151c0da8fad015e158c04a86e680232064080807f01fa13f421380530056083425386e70022006431a81b5015f03f40a586c51f59025634f817d080613440a28095086214a2043c087103213f40578269064d02be375833b067a02ba043c0870372034c3628123036e0b0a091c3770e31034e0dc81b7029e07441e5408789fa021c19d833d0db602be0dc812701a615040574087836e0ca409184fd0dca00dc40c808682470b0c07e814f03720624091415f8ac613cc17e83fd0376207c287816b08a63ef43628fc3074500be017815e82a73e8c81940e39baa35140718ea2805f054c017416b9f7a114c36281a30d9505960c980b6819b033458b41639b62056c6dc415f805e07940ad815f1a5d055e0ab816302b6059469d41639c0a378c0af8d3082a705640b0815d1a65054621d846081eb054433580f482a338b43288e288293020425d4147822a045c58241438cee1c3a0a0c0f71b2e10dc6cc413f898e140c26240a3867a028a09cc3130d2504ae07989c8825313e425741258a1e0502090c43d0876380a08ec6691d55022604480750839016615583ab00b1046e32287430645044629e83170ed61e2c08b84e708fa0d1c0ba87ae80a3014401c41098d32069207ac6591c81037607a80dd16ad033e04a81f4819b084c06780cc820f366c6b8815f1a3d0416082872b0e4a2872072cd911ac2056c6b740ab813e02ac04d8a5681c303940708a46820b280c38e8a04813f027404f8a28820313f421240f98e4a29b207bceb31d6e10e46ce40f581ba04cc55140f389e61022078c4e70171032e785828681230ea43a5408d8266024404680ca806300c406340a389f2) (ReplayFast.packedGroup 6 0xe032800300ae033c06d400d80a603da001c04500f2000c02b800d008a005c05b848b037e016424e8139005d000e0328057001a164c0228017000606fc015803b005e0bdc0638013808a00bc041801704b200040118033026a157c04e80210026030438e812c8027004c6dd403b802e00e40008035006500860108a44806b027410a80a080470004057809d004604aa015c045007600f40158035020e05840ae8d24807b056c0ac8d9a807701146ba8d7102d2059c68e802b006b025c3d6400380ae00342c98045002e00d4085803904b218c406481150006024c07580d102621ddc3b58369000100e600b87df01a500d60328057001a164c0228017018e0052015cd631ab605846b4401584b218c406480ed01a204d46ba8d5b02ce35c2006c065008a01e404b8035018e023400a802b0f86003201ac065008a01e403b814d050606fc04b80c70c620054006c065018e011400b812f058600ac1f88001057e03dc0b4800c8057011430186eb0b96109a011c71d144900561fd80fa801b12fc0898d2702ea3532002c015000a0cf41e68045002e007404b8126800b003400a80df008a109c1f0805f0266031c02a80cf000a00a408280090a56000408b83690eda1f94011825b018500360228015084a00ac0068063008a3faa015c0b900a2018c0678045067a0f34093801d803a19bc0ab4015808a00ac03180b1017201ac0138593019e00040288259006a0cf402b8015026a04dc5398a23150e01ec54a40358056009c02280630b263fac03983bd0176118c1e7814280570114015820f00560ce419d8083065a030c01c805f02660ed406380cf000a00a405f83e3020a0024000809d017a00d427380ee807300ac19d80de805700ac016c049005900ae022803904b200ac00a8079012e000408280450012139c23a8e36802b0f3400a4039808a0354229402b81060cb412c802b00be015c09980cf000a0414014800900020274273811704a900a601482f8801304a4392800880531cac07c402388fa139c24a4019887610e471a401382c6059c0b08daa8023181c06b400b84720102003c08f002e038402180b3009e00a4070801700ae1f1405b829b00ae005c03280b709161f141c3800b00263d8c02681bf0b7a0b84054862b04de3b7c01e87f4800300640008007008a015c1e686eb0046004431884a50b8a0a6c032808d00aa11e40364011808a00e43318ed51d76059c0b080111c1900e60228eb51d92059c0b08e07002300440bc4023800e000402283cd0cba19a40118eb71d96059c0b08e09002203f2011c6690ca201140038001079a1bac02b8631094a0a6c75c8ecd02d2023417b8d54800300c400080070072106c209801700d2008c3a2803b08aa01bc06c4039800e021401c80570102026406d408180ae04fc0404085800e005c02b802303fa164c01382f30103037400a4023816e18c40118297019a04ec38e809a80770e1c1214023962e1c7458a40018062000400cc06901fe2ba2000c007012a021400c81410002198c33480e91d56038c04b8d9308c60492000c1411d4619747528631094a1f0c1098ea90b52171c2e480011d3e1e1c78f8f748033025400c866f0cca196433580e71d9e3b440538da3010218c43e1860700ae08bc2e380230f8a108413c803a812b069c337866b1aa100a60228426801b00a405d4007808a001c2c98027014a01a400684271e3202ec139867700e50056116866f0cd638e2006c00700c6033c0a28069008a02940138031012a3c6427380bb0f2e005408084630019005620680150242198c08641098212026a07fc71d15d5016e2c9805b0c8618f417d827707de356407f414596be1cac5bb40c981361c7406440d78b8a035a0a0c1410cae19a475641419d461944753407f80fe1092069c0d3024d04fe02b814e825b2cbc04e8a42814328cc575809d139d026e050812d013e026c532412d8142027c58a412b954e0274513412997061cac5b54125889e1082044cd65086e35aa036c06d0111048e0288090823b27d44d08a0314020e0c0e64119831e2682089c43b02dd031e02280c681c3011403c40bf817e1cac070403f88fa045c0c18539007d0446007814f02661c6207ec1790cba38ea001c0030062185c4d340bf817e0adc08c80fc805704d4015410d8cde0472057c003132d00ce001801713521c744d34001806616e4000405380a602ba003c0070e561c745b2410981921c84055400582460012030c06100090406080800481ff04a400240f3828a0012078c14b0009037e0f08004810f021c00240db82be0012008c011000903668068004812b025400240d5824a0012067c4b9000901a60348004818f09f4002405b80b60012009c013000902e6171800481630bfc00240a59e520012051c7e3000902660e88004812f0ddc0024091a0660012035c06b000902360ed800480fb0bf4002407984d20012036cfa3000901962b2800480c7159c002405f8ad2001202bc1b7000901562bf800480a3151c00240498a8a0012022c4fd000900ee0ef827e805b06ec002402b826e05da010c47501b100660dc8020802f06e400240158b8e0122004c71d16d1001e5b1872516f9000e00b80151382000c0bf83b30676031c0ff80310a7a06dc00486f9000e1a0c00c89c9005600b450b809113dd00b6273803b0172)) (q (ReplayFast.packedGroup 5 0x240614007800e011403c80031e160064150802d000201e4318809100a2059400e813a800f011403c8003001a030c048802d00a205943188001000e002478582a1050e04ea004c045005a000c004802909ce082c00a400d8036011406a8016800b011400d813300f2025c01680d50002005c01080bb077a164c0aa86b500d20c74002801f0222003c1a282370166040c00880130da2172c252800c80231a7c0f19010800b025c022807907c600142318010802f005c0784021800600b41f2401b808a000c821401380060ef409e86030b260cfc009400d8036003200fc07100fd002e084800a803b027c005401b88ea002a00cc29900170194001800b0e1a031c082400b803201140018a050016048c00d400b80ba002a00dc0030032268407080311406185c04b8a010036046c4f5401b8006006404b8a011342280c01389c90b2627d400d89b10abe0c3a00dc0970032000c2c9802713920ef409e86030d3e004c196811c8017000c00c89d50016268400c80e10062009478589e28017009c2c9800300320384099800b029e006c318808b04ca0944150840f0d9e03d200dc593004e0384099814f0032000c005801b0062275430d89c9008a38ac71e82a109ce028c02d8a008037000c0654019805a1cac4e640178346115a00ac4e7007d004e02286ea8023011408f4007815604640184003808a000c19e833b002e025c0118057079a049c003801105ee0072008c0650026001c00183c9008a0f34063833b012e008c03e833d002e023406c801100d20012008c5f3018a00441ce864880270194022801700060cf404b8127079a0cec011807d0e8a0072003c06500060f0c02283cd00fa0cec00b8013000e0602009c0651e16000c1e183c9008a0f34063833b012e008c03e833d002e004410480ad0292019a008c12701920394010866f1acd000e03280cf00ca011400986eb00fa005c001801b006e40e4213400380ca011400986e900fa000c0178003002a019402280130dd600442e2807d002e1d14087802d00020afc07b800d0056058400c401180ca00d4022807d002e1d14019802d00261ba4375801f070a015c0e582df053e091c00880f2806b011402384550ffa01d406c403380ca011400986e900fa000c019802f805e015c09f8fc309aa0e8a019c003002a0194022807d00261bac087802d037e18c400b80b700020afc07b800d02ce058400c80888027000c009802380ae036c09f401580ae1b2a009c065004601a4022807d002e015c01784130e8a031c030802b002a06fc17b801280470194022807d0072021c00b800100d200cc02580350055008605a82970765) (ReplayFast.packedGroup 0 0x25c002802d008a01e40008631000e000c04880d5208601440b280170016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26460 : (runProg 6 (evenMask 217) (s26460,get4 s26460 0) p26460).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1.H4 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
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
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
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
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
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
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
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
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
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
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h56 h64 h72 h76 h80 h84 h100 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s26460 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3756,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z988,(R Z4852 u72 72),Z988,Z988⟩,⟨(R u103 (R u100 Z1798 100) 103),Z6152,(R u103 (R u100 Z1798 100) 103),(R u103 (R u100 Z1798 100) 103)⟩,⟨(R u124 (R u100 Z2662 100) 124),Z7245,(R u124 (R u100 Z2662 100) 124),(R u124 (R u100 Z2662 100) 124)⟩⟩,⟨⟨(R u65 Z130 65),Z4139,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1198,Z5220,Z1198,Z1198⟩,⟨(R u109 Z2115 109),Z6454,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2942,(R Z7540 u104 104),Z2942,Z2942⟩⟩,⟨⟨(R u65 Z441 65),Z4334,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1381,Z5430,Z1381,Z1381⟩,⟨(R u45 Z2300 45),Z6656,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3202⟩,⟨⟨(R Z692 u16 16),Z4675,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1509 29),Z5842,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2490 49),Z6950,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3843,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1117,Z5060,Z1117,Z1117⟩,⟨(R (R u100 Z1867 100) u104 104),Z6210,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2770,Z7316,Z2770,Z2770⟩⟩,⟨⟨Z267,Z4186,Z267,Z267⟩,⟨(R (R Z1251 u72 72) u120 120),Z5278,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2176,Z6486,Z2176,Z2176⟩,⟨(R u124 Z2988 124),(R Z7660 u104 104),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z504,Z4418,Z504,Z504⟩,⟨Z1407,Z5512,Z1407,Z1407⟩,⟨(R u109 Z2323 109),Z6721,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u64 Z3268 64)⟩,⟨⟨(R Z748 u16 16),(R Z4757 u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1565 29),Z5994,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2517 113),(R Z7009 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3885,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1143,Z5104,Z1143,Z1143⟩,⟨Z1946,Z6276,Z1946,Z1946⟩,⟨(R u103 Z2830 103),Z7384,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z308,Z4235,Z308,Z308⟩,⟨Z1323,(R (R Z5331 u20 20) u84 84),Z1323,Z1323⟩,⟨Z2211,Z6550,Z2211,Z2211⟩,⟨(R u124 Z3033 124),Z7749,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z550,Z4491,Z550,Z550⟩,⟨(R u29 Z1468 29),Z5601,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2356 109),(R Z6821 u104 104),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3335⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R (R (R Z4787 u20 20) u72 72) u84 84),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R Z1627 u16 16),Z6036,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2551 113),Z7084,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4027 u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1175,Z5158,Z1175,Z1175⟩,⟨(R u103 Z2021 103),Z6404,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u56 Z2853 56),Z7512,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z359,(R (R Z4292 u20 20) u84 84),Z359,Z359⟩,⟨Z1349,(R (R Z5372 u20 20) u84 84),Z1349,Z1349⟩,⟨Z2241,(R Z6606 u104 104),Z2241,Z2241⟩,(R (R u124 Z3099 124) u128 128)⟩,⟨⟨(R u12 Z575 12),Z4551,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 Z1492 93),Z5719,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2398 45),Z6905,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3427⟩,⟨⟨Z926,(R Z4813 u72 72),Z926,Z926⟩,⟨Z1712,Z6082,Z1712,Z1712⟩,⟨(R u49 Z2588 49),Z7177,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3761,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u93 Z1070 93),(R Z4870 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u100 Z1846 100),Z6172,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u113 Z2713 113),(R Z7267 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z4146,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1204,Z5236,Z1204,Z1204⟩,⟨Z2136,(R Z6462 u104 104),Z2136,Z2136⟩,⟨(R Z2968 u60 60),(R Z7544 u104 104),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z455,Z4350,Z455,Z455⟩,⟨Z1385,Z5441,Z1385,Z1385⟩,⟨(R u45 Z2306 45),Z6664,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3208 u128 128)⟩,⟨⟨Z696,Z4702,Z696,Z696⟩,⟨(R u93 Z1529 93),Z5935,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2497 49),Z6955,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3855,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1122,(R (R Z5073 u20 20) u84 84),Z1122,Z1122⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6218,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2780,Z7337,Z2780,Z2780⟩⟩,⟨⟨Z290,Z4198,Z290,Z290⟩,⟨(R u29 Z1255 29),Z5297,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2183,Z6510,Z2183,Z2183⟩,⟨Z2997,(R Z7664 u104 104),Z2997,Z2997⟩⟩,⟨⟨(R Z509 u76 76),Z4447,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1411,Z5527,Z1411,Z1411⟩,⟨(R u109 Z2328 109),Z6741,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u64 (R u56 Z3278 56) 64)⟩,⟨⟨(R u80 Z758 80),(R Z4767 u72 72),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1569 29),Z6002,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2522,Z7029,Z2522,Z2522⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z3988 u20 20) u72 72) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1147,Z5118,Z1147,Z1147⟩,⟨Z1957,Z6354,Z1957,Z1957⟩,⟨(R Z2835 u120 120),Z7491,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z323 u39 39),Z4251,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1330,(R (R Z5343 u20 20) u84 84),Z1330,Z1330⟩,⟨Z2220,Z6562,Z2220,Z2220⟩,⟨Z3043,(R Z7797 u104 104),Z3043,Z3043⟩⟩,⟨⟨Z557,Z4510,Z557,Z557⟩,⟨(R u29 Z1473 29),Z5618,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2360 109),Z6834,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3353⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4793 u20 20) u72 72) u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u80 Z1644 80),Z6050,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2555 113),Z7088,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4042 u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1180,Z5176,Z1180,Z1180⟩,⟨(R (R u103 Z2026 103) u104 104),Z6416,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u64 (R u56 Z2857 56) 64),Z7516,(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨Z366,(R (R Z4296 u20 20) u84 84),Z366,Z366⟩,⟨Z1354,(R (R Z5388 u20 20) u84 84),Z1354,Z1354⟩,⟨(R u12 Z2249 12),(R Z6614 u104 104),(R u12 Z2249 12),(R u12 Z2249 12)⟩,(R (R u124 Z3103 124) u128 128)⟩,⟨⟨(R u12 Z585 12),Z4599,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u93 Z1496 93),Z5736,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2412 109),Z6910,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3451⟩,⟨⟨(R Z932 u84 84),(R Z4825 u72 72),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1736 u36 36),Z6090,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2602 113),Z7203,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3793,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1091,(R Z4883 u72 72),Z1091,Z1091⟩,⟨(R u100 Z1853 100),Z6186,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2731,Z7307,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z227 65),Z4162,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u56 Z1211 56),Z5249,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2156,Z6470,Z2156,Z2156⟩,⟨(R u124 Z2976 124),Z7550,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z465,Z4374,Z465,Z465⟩,⟨Z1392,Z5463,Z1392,Z1392⟩,⟨(R u109 Z2315 109),Z6678,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3237⟩,⟨⟨(R u80 Z711 80),Z4708,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1533 93),Z5964,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2507 113),Z6975,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3866,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1132,(R (R Z5086 u20 20) u84 84),Z1132,Z1132⟩,⟨(R u109 Z1917 109),Z6238,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2784 u120 120),Z7346,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z294 u72 72),Z4207,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u93 Z1292 93),(R (R Z5313 u20 20) u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2187,Z6518,Z2187,Z2187⟩,⟨(R Z3020 u60 60),(R Z7689 u104 104),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u12 Z516 12),Z4470,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u12 Z1416 12),Z5566,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2332 45),(R Z6756 u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3317⟩,⟨⟨Z776,(R Z4773 u72 72),Z776,Z776⟩,⟨(R u93 Z1583 93),Z6012,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2526 49),Z7042,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3994 u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1158,Z5129,Z1158,Z1158⟩,⟨(R Z1971 u104 104),Z6368,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u64 (R u56 Z2845 56) 64),Z7495,(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4262 u20 20) u84 84),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1337,(R (R Z5354 u20 20) u84 84),Z1337,Z1337⟩,⟨Z2230,Z6580,Z2230,Z2230⟩,⟨(R u124 Z3082 124),(R Z7804 u104 104),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R Z562 u76 76),Z4527,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1484 93),Z5654,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2364 109),(R Z6857 u104 104),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3375⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4799 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6062,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2574,Z7093,Z2574,Z2574⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4122,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1186,(R (R Z5199 u20 20) u84 84),Z1186,Z1186⟩,⟨(R u56 Z2044 56),Z6426,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u56 Z2863 56),Z7525,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4310 u20 20) u84 84),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1358,(R (R Z5401 u20 20) u84 84),Z1358,Z1358⟩,⟨(R u100 Z2273 100),(R Z6624 u104 104),(R u100 Z2273 100),(R u100 Z2273 100)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4615,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1500,Z5745,Z1500,Z1500⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6921,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3456⟩,⟨⟨(R Z959 u20 20),(R Z4836 u72 72),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1763,Z6116,Z1763,Z1763⟩,⟨(R u113 Z2612 113),(R Z7207 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3800,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1107,(R Z4889 u72 72),Z1107,Z1107⟩,⟨(R u100 Z1860 100),(R Z6202 u104 104),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u56 Z2749 56),(R Z7312 u104 104),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z256,Z4168,Z256,Z256⟩,⟨(R u56 Z1221 56),Z5261,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2161,Z6478,Z2161,Z2161⟩,⟨(R u124 Z2984 124),Z7559,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u12 Z475 12),Z4399,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1400,Z5488,Z1400,Z1400⟩,⟨(R u109 Z2319 109),Z6690,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3261 u128 128)⟩,⟨⟨Z724,(R (R (R Z4752 u20 20) u72 72) u84 84),Z724,Z724⟩,⟨Z1553,Z5982,Z1553,Z1553⟩,⟨(R u113 Z2512 113),(R Z6984 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3878,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1137,Z5091,Z1137,Z1137⟩,⟨Z1937,(R Z6262 u104 104),Z1937,Z1937⟩,⟨(R u56 Z2796 56),(R Z7371 u104 104),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z298,Z4226,Z298,Z298⟩,⟨Z1315,(R (R Z5322 u20 20) u84 84),Z1315,Z1315⟩,⟨Z2198,(R Z6540 u104 104),Z2198,Z2198⟩,⟨(R u124 Z3029 124),(R Z7708 u104 104),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z524,Z4480,Z524,Z524⟩,⟨(R u124 Z1443 124),Z5576,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2336 45),Z6768,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3326⟩,⟨⟨(R u80 Z819 80),(R Z4783 u72 72),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1593 93),Z6022,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2531 49),Z7057,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3615⟩⟩,⟨⟨⟨Z88,(R Z4007 u72 72),Z88,Z88⟩,⟨Z1169,Z5141,Z1169,Z1169⟩,⟨Z1975,Z6378,Z1975,Z1975⟩,⟨(R u64 (R u56 Z2849 56) 64),(R Z7504 u104 104),(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4278 u20 20) u84 84),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1344,(R (R Z5364 u20 20) u84 84),Z1344,Z1344⟩,⟨Z2237,Z6588,Z2237,Z2237⟩,⟨(R u124 Z3092 124),Z7835,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u12 Z568 12),Z4546,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1488 93),Z5693,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2385 45),Z6887,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3392⟩,⟨⟨Z900,(R Z4806 u72 72),Z900,Z900⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6072 u104 104),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2578 49),(R Z7146 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4130,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1193,(R (R Z5206 u20 20) u84 84),Z1193,Z1193⟩,⟨(R (R Z2052 u36 36) u39 39),Z6434,(R (R Z2052 u36 36) u39 39),(R (R Z2052 u36 36) u39 39)⟩,⟨(R u113 Z2928 113),Z7532,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4316,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1368,(R (R Z5407 u20 20) u84 84),Z1368,Z1368⟩,⟨(R u124 Z2280 124),Z6636,(R u124 Z2280 124),(R u124 Z2280 124)⟩,Z3158⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4655,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1505 29),Z5801,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u64 Z2447 64),Z6946,(R u64 Z2447 64),(R u64 Z2447 64)⟩,Z3463⟩,⟨⟨(R Z983 u84 84),(R Z4842 u72 72),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1789 u36 36),Z6134,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2616 113),Z7212,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3758,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1042,(R Z4857 u72 72),Z1042,Z1042⟩,⟨(R u100 Z1799 100),Z6154,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u124 (R u100 Z2668 100) 124),(R Z7249 u104 104),(R u124 (R u100 Z2668 100) 124),(R u124 (R u100 Z2668 100) 124)⟩⟩,⟨⟨Z141,Z4142,Z141,Z141⟩,⟨Z1200,Z5230,Z1200,Z1200⟩,⟨(R u109 Z2121 109),Z6456,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2946,(R Z7541 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z446 65),Z4336,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1382,Z5434,Z1382,Z1382⟩,⟨(R u45 Z2302 45),Z6658,(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R Z3205 u128 128)⟩,⟨⟨(R Z693 u16 16),Z4687,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1510 29),Z5852,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2492 49),(R Z6951 u104 104),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3848,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1118,Z5061,Z1118,Z1118⟩,⟨(R u100 Z1868 100),Z6212,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2777,Z7332,Z2777,Z2777⟩⟩,⟨⟨Z269,Z4187,Z269,Z269⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),Z5279,(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨Z2177,Z6488,Z2177,Z2177⟩,⟨Z2989,(R Z7661 u104 104),Z2989,Z2989⟩⟩,⟨⟨(R Z506 u76 76),Z4422,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1408,Z5519,Z1408,Z1408⟩,⟨(R u109 Z2324 109),(R Z6723 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u64 (R u56 Z3272 56) 64)⟩,⟨⟨(R u80 Z755 80),(R Z4759 u72 72),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1566 29),Z5996,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2518 113),(R Z7010 u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3980 u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1144,Z5113,Z1144,Z1144⟩,⟨Z1948,Z6278,Z1948,Z1948⟩,⟨Z2831,Z7390,Z2831,Z2831⟩⟩,⟨⟨Z314,Z4246,Z314,Z314⟩,⟨Z1327,(R (R Z5335 u20 20) u84 84),Z1327,Z1327⟩,⟨Z2212,Z6552,Z2212,Z2212⟩,⟨(R u124 Z3034 124),Z7761,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z551,Z4494,Z551,Z551⟩,⟨(R u29 Z1469 29),Z5602,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2357 109),Z6822,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3337⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R (R Z4788 u20 20) u72 72) u84 84),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u80 Z1638 80),Z6038,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2552 113),Z7085,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4028 u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1177,Z5159,Z1177,Z1177⟩,⟨(R u103 Z2022 103),Z6410,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u64 (R u56 Z2854 56) 64),Z7513,(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨Z360,(R (R Z4293 u20 20) u84 84),Z360,Z360⟩,⟨Z1350,(R (R Z5383 u20 20) u84 84),Z1350,Z1350⟩,⟨Z2242,(R Z6608 u104 104),Z2242,Z2242⟩,(R (R u124 Z3100 124) u128 128)⟩,⟨⟨(R u12 Z579 12),Z4594,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1493 93),Z5723,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2409 109),Z6906,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3433⟩,⟨⟨Z927,(R Z4815 u72 72),Z927,Z927⟩,⟨(R Z1733 u36 36),Z6084,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2589 49),(R Z7180 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3763,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u93 Z1076 93),(R Z4871 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u100 Z1847 100),Z6178,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2714 113),Z7275,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z194,Z4147,Z194,Z194⟩,⟨(R u56 Z1205 56),Z5240,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2150,(R Z6464 u104 104),Z2150,Z2150⟩,⟨(R Z2970 u60 60),Z7546,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z459,Z4362,Z459,Z459⟩,⟨Z1386,Z5442,Z1386,Z1386⟩,⟨(R u45 Z2312 45),Z6668,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3209⟩,⟨⟨(R u80 Z708 80),Z4703,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1530 93),Z5954,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2498 49),Z6956,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3856,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1124,(R (R Z5079 u20 20) u84 84),Z1124,Z1124⟩,⟨(R u109 Z1905 109),Z6220,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2781 u120 120),Z7338,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z291,Z4202,Z291,Z291⟩,⟨(R u93 Z1281 93),Z5298,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2184,Z6512,Z2184,Z2184⟩,⟨Z2999,Z7673,Z2999,Z2999⟩⟩,⟨⟨Z510,Z4450,Z510,Z510⟩,⟨Z1412,Z5530,Z1412,Z1412⟩,⟨Z2329,Z6748,Z2329,Z2329⟩,(R u64 (R u56 Z3279 56) 64)⟩,⟨⟨(R u80 Z759 80),(R (R (R Z4768 u20 20) u72 72) u84 84),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1580 93),Z6006,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2523 49),Z7037,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3990 u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1148,Z5121,Z1148,Z1148⟩,⟨Z1967,Z6358,Z1967,Z1967⟩,⟨(R u56 Z2841 56),Z7492,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z324 u39 39),(R (R Z4254 u20 20) u84 84),(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1332,(R (R Z5347 u20 20) u84 84),Z1332,Z1332⟩,⟨Z2223,(R Z6570 u104 104),Z2223,Z2223⟩,⟨Z3044,(R Z7798 u104 104),Z3044,Z3044⟩⟩,⟨⟨(R Z559 u76 76),Z4511,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1476 29),Z5636,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2361 109),(R Z6840 u104 104),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3357⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4794 u20 20) u72 72) u84 84),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u80 Z1646 80),Z6054,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2556 113),Z7089,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4043 u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1181,Z5182,Z1181,Z1181⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z6418 u104 104),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u64 (R u56 Z2858 56) 64),Z7522,(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨Z369,(R (R Z4306 u20 20) u84 84),Z369,Z369⟩,⟨Z1355,(R (R Z5389 u20 20) u84 84),Z1355,Z1355⟩,⟨(R u12 Z2255 12),(R Z6616 u104 104),(R u12 Z2255 12),(R u12 Z2255 12)⟩,(R (R u124 Z3104 124) u128 128)⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4600,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1497 93),Z5737,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6912,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3452⟩,⟨⟨(R Z933 u84 84),(R Z4827 u72 72),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u100 Z1749 100),Z6092,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u113 Z2603 113),Z7204,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3794,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1095,(R Z4884 u72 72),Z1095,Z1095⟩,⟨(R u100 Z1854 100),Z6188,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2734,Z7308,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z232 65),Z4163,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1215,Z5253,Z1215,Z1215⟩,⟨Z2157,Z6472,Z2157,Z2157⟩,⟨Z2978,Z7552,Z2978,Z2978⟩⟩,⟨⟨(R u12 Z470 12),Z4379,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1394,Z5474,Z1394,Z1394⟩,⟨(R u109 Z2316 109),Z6680,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u80 Z712 80),Z4730,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1534 93),Z5966,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2509 113),Z6976,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3868,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1133,(R (R Z5087 u20 20) u84 84),Z1133,Z1133⟩,⟨Z1924,Z6242,Z1924,Z1924⟩,⟨Z2785,Z7348,Z2785,Z2785⟩⟩,⟨⟨(R Z295 u72 72),Z4211,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u93 Z1293 93),(R (R Z5316 u20 20) u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2188,Z6520,Z2188,Z2188⟩,⟨(R Z3023 u60 60),Z7692,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u12 Z518 12),Z4471,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u12 Z1419 12),Z5570,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2333 45),Z6757,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3318⟩,⟨⟨(R u80 Z806 80),(R Z4775 u72 72),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1590 93),Z6014,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2528 49),Z7054,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3996 u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1160,Z5131,Z1160,Z1160⟩,⟨(R Z1972 u104 104),(R Z6370 u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u56 Z2846 56),Z7501,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4266 u20 20) u84 84),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1341,(R (R Z5358 u20 20) u84 84),Z1341,Z1341⟩,⟨Z2233,Z6582,Z2233,Z2233⟩,⟨(R u124 Z3086 124),(R Z7810 u104 104),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R Z563 u76 76),Z4530,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1485 93),Z5657,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2365 109),(R Z6858 u104 104),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3382⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4800 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6066,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2575,Z7111,Z2575,Z2575⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4123,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1187,(R (R Z5201 u20 20) u84 84),Z1187,Z1187⟩,⟨Z2045,Z6428,Z2045,Z2045⟩,⟨(R u49 Z2895 49),Z7527,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4311 u20 20) u84 84),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1359,(R (R Z5402 u20 20) u84 84),Z1359,Z1359⟩,⟨(R u124 Z2274 124),Z6630,(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4618,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1501 29),Z5746,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6924 u104 104),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3458⟩,⟨⟨(R Z960 u20 20),(R Z4837 u72 72),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1765,Z6118,Z1765,Z1765⟩,⟨(R u113 Z2613 113),Z7208,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3823,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1108,(R Z4893 u72 72),Z1108,Z1108⟩,⟨(R u100 Z1864 100),(R Z6204 u104 104),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u56 Z2750 56),Z7313,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z261,Z4171,Z261,Z261⟩,⟨Z1229,Z5262,Z1229,Z1229⟩,⟨Z2166,Z6480,Z2166,Z2166⟩,⟨(R u124 Z2985 124),(R Z7605 u104 104),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z478,Z4402,Z478,Z478⟩,⟨Z1402,Z5493,Z1402,Z1402⟩,⟨(R u109 Z2320 109),Z6696,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3263⟩,⟨⟨(R Z745 u16 16),(R Z4753 u72 72),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1554 29),Z5984,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2514 113),Z6985,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3879,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1138,Z5093,Z1138,Z1138⟩,⟨Z1940,(R Z6264 u104 104),Z1940,Z1940⟩,⟨(R u103 Z2827 103),(R Z7372 u104 104),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z299 u72 72),Z4227,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1316,(R (R Z5326 u20 20) u84 84),Z1316,Z1316⟩,⟨Z2199,Z6542,Z2199,Z2199⟩,⟨(R u124 Z3030 124),Z7718,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z528,Z4486,Z528,Z528⟩,⟨(R u124 Z1446 124),Z5580,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2337 45),(R Z6771 u104 104),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3327⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R (R (R Z4784 u20 20) u72 72) u84 84),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u93 Z1594 93),Z6030,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2532 49),Z7061,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4015 u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1170,Z5142,Z1170,Z1170⟩,⟨(R Z1976 u104 104),Z6382,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u56 Z2850 56),Z7505,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z354,(R (R Z4280 u20 20) u84 84),Z354,Z354⟩,⟨Z1345,(R (R Z5367 u20 20) u84 84),Z1345,Z1345⟩,⟨Z2238,Z6594,Z2238,Z2238⟩,⟨(R u124 Z3093 124),Z7844,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u12 Z569 12),Z4547,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1489 93),Z5697,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2386 45),Z6901,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3393⟩,⟨⟨(R Z904 u20 20),(R Z4808 u72 72),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6074,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2579 49),Z7165,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4132,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1194,(R (R Z5207 u20 20) u84 84),Z1194,Z1194⟩,⟨Z2083,Z6436,Z2083,Z2083⟩,⟨(R u113 Z2933 113),Z7533,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z429,Z4318,Z429,Z429⟩,⟨Z1369,(R (R Z5410 u20 20) u84 84),Z1369,Z1369⟩,⟨(R u124 (R u100 Z2282 100) 124),Z6638,(R u124 (R u100 Z2282 100) 124),(R u124 (R u100 Z2282 100) 124)⟩,(R u64 Z3169 64)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4667,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1506 29),Z5806,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u64 Z2452 64),Z6947,(R u64 Z2452 64),(R u64 Z2452 64)⟩,Z3464⟩,⟨⟨(R Z984 u84 84),(R Z4847 u72 72),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1791 u39 39),(R Z6138 u104 104),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2617 113),Z7213,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3759,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u29 Z1044 29),(R Z4858 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z1808 103),Z6156,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2681,(R Z7265 u104 104),Z2681,Z2681⟩⟩,⟨⟨(R u12 Z152 12),Z4143,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1201,Z5233,Z1201,Z1201⟩,⟨(R u109 Z2122 109),Z6458,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2965,(R Z7542 u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z447 65),Z4342,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1383,Z5436,Z1383,Z1383⟩,⟨(R u45 Z2303 45),Z6660,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R Z3206 u128 128)⟩,⟨⟨(R Z694 u16 16),Z4691,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1527 93),Z5862,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2493 49),Z6952,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3852,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1119,Z5071,Z1119,Z1119⟩,⟨(R (R u100 Z1869 100) u104 104),Z6214,(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨Z2778,(R Z7335 u104 104),Z2778,Z2778⟩⟩,⟨⟨Z270,(R (R Z4190 u20 20) u84 84),Z270,Z270⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),Z5283,(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨Z2178,(R Z6502 u104 104),Z2178,Z2178⟩,⟨Z2990,(R Z7662 u104 104),Z2990,Z2990⟩⟩,⟨⟨(R Z507 u76 76),Z4426,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1409,Z5520,Z1409,Z1409⟩,⟨(R u109 Z2325 109),Z6724,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u64 (R u56 Z3273 56) 64)⟩,⟨⟨(R u80 Z756 80),(R Z4761 u72 72),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1567 29),(R Z5998 u104 104),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2519 113),(R Z7011 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3983 u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1145,Z5114,Z1145,Z1145⟩,⟨Z1949,Z6286,Z1949,Z1949⟩,⟨(R u103 Z2832 103),Z7489,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z321,Z4247,Z321,Z321⟩,⟨Z1328,(R (R Z5338 u20 20) u84 84),Z1328,Z1328⟩,⟨Z2213,Z6554,Z2213,Z2213⟩,⟨(R u124 Z3035 124),(R Z7769 u104 104),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z554,Z4506,Z554,Z554⟩,⟨(R u29 Z1470 29),Z5606,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2358 109),Z6823,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3351⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R (R Z4790 u20 20) u72 72) u84 84),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u80 Z1640 80),Z6046,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2553 113),Z7086,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4030 u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1178,Z5163,Z1178,Z1178⟩,⟨(R (R u103 Z2024 103) u104 104),Z6412,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u64 (R u56 Z2855 56) 64),(R Z7514 u104 104),(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨Z363,(R (R Z4294 u20 20) u84 84),Z363,Z363⟩,⟨Z1352,(R (R Z5384 u20 20) u84 84),Z1352,Z1352⟩,⟨Z2243,(R Z6610 u104 104),Z2243,Z2243⟩,(R (R u124 Z3101 124) u128 128)⟩,⟨⟨(R u12 Z580 12),Z4595,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1494 93),Z5724,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6907,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3434⟩,⟨⟨(R Z930 u84 84),(R Z4817 u72 72),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1734 u36 36),Z6086,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2590 49),Z7181,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3765,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1077 93),(R Z4874 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u100 Z1848 100),Z6182,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2719 113),Z7278,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4155,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1209,Z5241,Z1209,Z1209⟩,⟨Z2151,Z6466,Z2151,Z2151⟩,⟨(R u124 Z2973 124),Z7547,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u12 Z460 12),Z4366,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1388,Z5455,Z1388,Z1388⟩,⟨(R u109 Z2313 109),Z6674,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3211⟩,⟨⟨(R u80 Z709 80),Z4706,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1531 93),Z5958,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2505 49),Z6957,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3500⟩⟩,⟨⟨⟨Z35,Z3857,Z35,Z35⟩,⟨Z1125,(R (R Z5082 u20 20) u84 84),Z1125,Z1125⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6224,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2782 u120 120),Z7339,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z292,Z4203,Z292,Z292⟩,⟨(R u93 Z1286 93),Z5302,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2185,Z6514,Z2185,Z2185⟩,⟨Z3011,Z7674,Z3011,Z3011⟩⟩,⟨⟨(R Z511 u76 76),Z4462,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1413,Z5541,Z1413,Z1413⟩,⟨(R u45 Z2330 45),Z6752,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u64 Z3280 64)⟩,⟨⟨(R u80 Z760 80),(R Z4771 u72 72),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u93 Z1581 93),Z6008,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2524 49),Z7039,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3991 u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1154,Z5125,Z1154,Z1154⟩,⟨Z1968,Z6362,Z1968,Z1968⟩,⟨(R u56 Z2843 56),(R Z7493 u104 104),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R Z325 u39 39),(R (R Z4258 u20 20) u84 84),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1335,(R (R Z5350 u20 20) u84 84),Z1335,Z1335⟩,⟨Z2224,(R Z6572 u104 104),Z2224,Z2224⟩,⟨Z3051,(R Z7799 u104 104),Z3051,Z3051⟩⟩,⟨⟨(R Z560 u76 76),Z4519,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1477 29),Z5637,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2362 109),Z6843,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3359⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4797 u20 20) u72 72) u84 84),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u80 Z1649 80),Z6056,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2557 113),Z7091,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4046 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1183,Z5192,Z1183,Z1183⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z6420 u104 104),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u56 Z2859 56),(R Z7523 u104 104),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z372,(R (R Z4307 u20 20) u84 84),Z372,Z372⟩,⟨Z1356,(R (R Z5397 u20 20) u84 84),Z1356,Z1356⟩,⟨(R (R Z2263 u36 36) u60 60),(R Z6620 u104 104),(R (R Z2263 u36 36) u60 60),(R (R Z2263 u36 36) u60 60)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4603,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 Z1498 93),Z5741,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2420 109),Z6918,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3454⟩,⟨⟨Z936,(R Z4829 u72 72),Z936,Z936⟩,⟨(R u100 Z1750 100),Z6106,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u113 Z2604 113),Z7205,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3797,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1096,(R Z4887 u72 72),Z1096,Z1096⟩,⟨(R u100 Z1858 100),Z6194,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u56 Z2736 56),Z7310,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z244,Z4164,Z244,Z244⟩,⟨(R u56 Z1216 56),Z5256,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2158,Z6474,Z2158,Z2158⟩,⟨Z2979,Z7553,Z2979,Z2979⟩⟩,⟨⟨(R u12 Z471 12),Z4386,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1395,Z5479,Z1395,Z1395⟩,⟨(R u109 Z2317 109),Z6682,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3259 u128 128)⟩,⟨⟨Z715,Z4731,Z715,Z715⟩,⟨(R u93 Z1535 93),Z5974,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2510 113),Z6977,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3874,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1134,Z5089,Z1134,Z1134⟩,⟨Z1931,Z6246,Z1931,Z1931⟩,⟨(R Z2786 u120 120),Z7357,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R Z296 u72 72),Z4218,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1304,(R (R Z5318 u20 20) u84 84),Z1304,Z1304⟩,⟨Z2189,Z6534,Z2189,Z2189⟩,⟨(R u124 Z3026 124),(R Z7706 u104 104),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u12 Z519 12),Z4478,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u12 Z1425 12),Z5571,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2334 45),Z6761,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3319⟩,⟨⟨(R u80 Z807 80),(R Z4778 u72 72),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1591 93),Z6016,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2529 49),Z7055,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4002 u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1165,Z5136,Z1165,Z1165⟩,⟨(R Z1973 u104 104),(R Z6372 u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u56 Z2847 56),Z7502,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4270 u20 20) u84 84),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1342,(R (R Z5361 u20 20) u84 84),Z1342,Z1342⟩,⟨Z2235,Z6584,Z2235,Z2235⟩,⟨(R u124 Z3087 124),Z7818,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z564,Z4531,Z564,Z564⟩,⟨(R u93 Z1486 93),Z5661,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2382,(R Z6859 u104 104),Z2382,Z2382⟩,Z3384⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4802 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6068,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2576 49),Z7112,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4126 u20 20) u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1190,(R (R Z5202 u20 20) u84 84),Z1190,Z1190⟩,⟨(R u56 Z2046 56),Z6430,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u113 Z2921 113),Z7529,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4312 u20 20) u84 84),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1360,(R (R Z5403 u20 20) u84 84),Z1360,Z1360⟩,⟨(R u124 (R u100 Z2276 100) 124),Z6632,(R u124 (R u100 Z2276 100) 124),(R u124 (R u100 Z2276 100) 124)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4651,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1502 29),Z5752,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2424 109),Z6925,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3460⟩,⟨⟨Z962,(R Z4838 u72 72),Z962,Z962⟩,⟨(R (R Z1787 u36 36) u39 39),Z6122,(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨(R u113 Z2614 113),Z7209,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3829,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1111,(R Z4903 u72 72),Z1111,Z1111⟩,⟨(R (R u100 Z1865 100) u104 104),Z6206,(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨Z2768,Z7314,Z2768,Z2768⟩⟩,⟨⟨Z262,Z4182,Z262,Z262⟩,⟨(R (R Z1248 u72 72) u84 84),Z5266,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2171,Z6482,Z2171,Z2171⟩,⟨(R u124 Z2986 124),Z7625,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z491,Z4414,Z491,Z491⟩,⟨Z1403,Z5508,Z1403,Z1403⟩,⟨(R u109 Z2321 109),Z6715,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u64 (R u56 Z3266 56) 64)⟩,⟨⟨(R Z746 u16 16),(R Z4755 u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1556 29),Z5986,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2515 113),Z6987,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3880,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1140,Z5095,Z1140,Z1140⟩,⟨Z1943,Z6270,Z1943,Z1943⟩,⟨Z2828,Z7378,Z2828,Z2828⟩⟩,⟨⟨Z300,Z4231,Z300,Z300⟩,⟨Z1321,(R (R Z5328 u20 20) u84 84),Z1321,Z1321⟩,⟨Z2209,Z6546,Z2209,Z2209⟩,⟨(R u124 Z3031 124),Z7725,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z531,Z4487,Z531,Z531⟩,⟨(R u124 Z1452 124),Z5586,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2338 45),Z6772,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3328⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R (R (R Z4785 u20 20) u72 72) u84 84),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u93 Z1595 93),Z6034,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2549 113),Z7082,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4016 u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1172,Z5146,Z1172,Z1172⟩,⟨(R u103 Z2016 103),Z6386,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u64 (R u56 Z2851 56) 64),Z7506,(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨Z356,(R (R Z4286 u20 20) u84 84),Z356,Z356⟩,⟨Z1347,(R (R Z5368 u20 20) u84 84),Z1347,Z1347⟩,⟨Z2239,(R Z6602 u104 104),Z2239,Z2239⟩,⟨(R u124 Z3094 124),Z7846,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u12 Z573 12),Z4548,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1490 93),Z5701,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2394 45),Z6903,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3395⟩,⟨⟨(R Z906 u20 20),(R Z4811 u72 72),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6078,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2586 49),Z7174,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4134,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1195,Z5209,Z1195,Z1195⟩,⟨(R u45 Z2084 45),Z6450,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2934 113),Z7535,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4322,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1370,(R (R Z5411 u20 20) u84 84),Z1370,Z1370⟩,⟨(R u124 (R u100 Z2285 100) 124),Z6640,(R u124 (R u100 Z2285 100) 124),(R u124 (R u100 Z2285 100) 124)⟩,Z3183⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4670,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1507 29),Z5816,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2457 u16 16),Z6948,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3465⟩,⟨⟨(R Z985 u84 84),(R Z4848 u72 72),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u103 (R u100 Z1796 100) 103),Z6146,(R u103 (R u100 Z1796 100) 103),(R u103 (R u100 Z1796 100) 103)⟩,⟨Z2628,Z7231,Z2628,Z2628⟩,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3760,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u29 Z1050 29),(R Z4869 u72 72),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u103 Z1809 103),Z6171,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2708 113),(R Z7266 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z4144,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1203,Z5235,Z1203,Z1203⟩,⟨Z2133,Z6460,Z2133,Z2133⟩,⟨(R Z2967 u60 60),(R Z7543 u104 104),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u65 Z452 65),Z4347,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1384,Z5437,Z1384,Z1384⟩,⟨(R u45 Z2304 45),Z6662,(R u45 Z2304 45),(R u45 Z2304 45)⟩,(R Z3207 u128 128)⟩,⟨⟨(R Z695 u16 16),Z4692,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1528 93),Z5868,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2494 49),Z6953,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1121,Z5072,Z1121,Z1121⟩,⟨(R (R u100 Z1870 100) u104 104),Z6216,(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨Z2779,Z7336,Z2779,Z2779⟩⟩,⟨⟨Z281,Z4194,Z281,Z281⟩,⟨Z1254,Z5284,Z1254,Z1254⟩,⟨Z2182,(R Z6504 u104 104),Z2182,Z2182⟩,⟨Z2991,(R Z7663 u104 104),Z2991,Z2991⟩⟩,⟨⟨(R Z508 u76 76),Z4434,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1410,Z5526,Z1410,Z1410⟩,⟨(R u109 Z2326 109),Z6726,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u64 Z3274 64)⟩,⟨⟨(R u80 Z757 80),(R Z4766 u72 72),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1568 29),(R Z6000 u104 104),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2521 113),Z7017,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z3986 u20 20) u72 72) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1146,Z5116,Z1146,Z1146⟩,⟨Z1956,Z6350,Z1956,Z1956⟩,⟨(R u103 Z2833 103),Z7490,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R Z322 u39 39),Z4250,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1329,(R (R Z5339 u20 20) u84 84),Z1329,Z1329⟩,⟨Z2214,Z6556,Z2214,Z2214⟩,⟨Z3038,Z7789,Z3038,Z3038⟩⟩,⟨⟨Z556,Z4507,Z556,Z556⟩,⟨(R u29 Z1472 29),Z5607,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2359 109),Z6832,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3352⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4792 u20 20) u72 72) u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1643,Z6048,Z1643,Z1643⟩,⟨(R u113 Z2554 113),(R Z7087 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4031 u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1179,Z5164,Z1179,Z1179⟩,⟨(R (R u103 Z2025 103) u104 104),Z6414,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u56 Z2856 56),Z7515,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z365,(R (R Z4295 u20 20) u84 84),Z365,Z365⟩,⟨Z1353,(R (R Z5385 u20 20) u84 84),Z1353,Z1353⟩,⟨(R u12 Z2246 12),(R Z6612 u104 104),(R u12 Z2246 12),(R u12 Z2246 12)⟩,(R u124 Z3102 124)⟩,⟨⟨(R u12 Z581 12),Z4596,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u93 Z1495 93),Z5732,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2411 109),(R Z6909 u104 104),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3436⟩,⟨⟨(R Z931 u84 84),(R Z4824 u72 72),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1735 u36 36),Z6088,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2591 49),Z7202,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3767,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1083 93),(R Z4875 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u100 Z1852 100),Z6184,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u113 Z2720 113),Z7285,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4156,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u56 Z1210 56),Z5247,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2152,Z6468,Z2152,Z2152⟩,⟨(R u124 Z2975 124),Z7548,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u12 Z463 12),Z4370,(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1391,Z5458,Z1391,Z1391⟩,⟨(R u109 Z2314 109),Z6676,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u64 Z3216 64)⟩,⟨⟨(R u80 Z710 80),Z4707,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1532 93),Z5962,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2506 113),(R Z6974 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3861,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1131,(R (R Z5083 u20 20) u84 84),Z1131,Z1131⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6228,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2783 u120 120),(R Z7345 u104 104),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z293,Z4206,Z293,Z293⟩,⟨(R u93 Z1287 93),Z5312,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2186,Z6516,Z2186,Z2186⟩,⟨Z3012,Z7680,Z3012,Z3012⟩⟩,⟨⟨Z512,Z4466,Z512,Z512⟩,⟨Z1414,Z5557,Z1414,Z1414⟩,⟨(R u45 Z2331 45),Z6753,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u64 (R u56 Z3284 56) 64)⟩,⟨⟨Z767,(R Z4772 u72 72),Z767,Z767⟩,⟨(R u93 Z1582 93),Z6010,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2525 49),Z7041,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3992 u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1155,Z5126,Z1155,Z1155⟩,⟨Z1969,Z6366,Z1969,Z1969⟩,⟨(R u56 Z2844 56),Z7494,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R Z326 u39 39),(R (R Z4260 u20 20) u84 84),(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1336,(R (R Z5351 u20 20) u84 84),Z1336,Z1336⟩,⟨Z2225,Z6578,Z2225,Z2225⟩,⟨(R u124 Z3080 124),(R Z7803 u104 104),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z561 u76 76),Z4526,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1483 29),Z5652,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2363 109),(R Z6856 u104 104),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3373⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4798 u20 20) u72 72) u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1654 u128 128),Z6058,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2558 113),Z7092,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4047 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1184,(R (R Z5193 u20 20) u84 84),Z1184,Z1184⟩,⟨(R u103 Z2029 103),Z6422,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u64 (R u56 Z2860 56) 64),Z7524,(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨(R Z374 u16 16),(R (R Z4308 u20 20) u84 84),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1357,(R (R Z5398 u20 20) u84 84),Z1357,Z1357⟩,⟨(R u124 Z2271 124),(R Z6622 u104 104),(R u124 Z2271 124),(R u124 Z2271 124)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z618,Z4604,Z618,Z618⟩,⟨(R u93 Z1499 93),Z5742,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2421 109),Z6920,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3455⟩,⟨⟨(R Z957 u20 20),(R Z4831 u72 72),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u100 Z1752 100),Z6114,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2605 113),Z7206,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3799,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1101,(R Z4888 u72 72),Z1101,Z1101⟩,⟨(R u100 Z1859 100),Z6200,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u56 Z2748 56),Z7311,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z247,Z4167,Z247,Z247⟩,⟨(R u56 Z1217 56),Z5257,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2159,Z6476,Z2159,Z2159⟩,⟨(R u124 Z2983 124),Z7554,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u12 Z472 12),Z4394,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1396,Z5480,Z1396,Z1396⟩,⟨(R u109 Z2318 109),Z6684,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R Z3260 u128 128)⟩,⟨⟨Z722,(R Z4751 u72 72),Z722,Z722⟩,⟨(R u93 Z1536 93),Z5978,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2511 113),Z6982,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3875,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1135,Z5090,Z1135,Z1135⟩,⟨Z1936,Z6254,Z1936,Z1936⟩,⟨Z2787,(R Z7370 u104 104),Z2787,Z2787⟩⟩,⟨⟨(R Z297 u72 72),Z4219,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1307,(R (R Z5320 u20 20) u84 84),Z1307,Z1307⟩,⟨Z2197,(R Z6538 u104 104),Z2197,Z2197⟩,⟨(R u124 Z3028 124),(R Z7707 u104 104),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u12 Z522 12),Z4479,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1440,Z5575,Z1440,Z1440⟩,⟨(R u45 Z2335 45),Z6767,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3320⟩,⟨⟨(R u80 Z813 80),(R Z4782 u72 72),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1592 93),Z6018,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2530 49),Z7056,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3614⟩⟩,⟨⟨⟨Z87,(R Z4004 u72 72),Z87,Z87⟩,⟨Z1167,Z5139,Z1167,Z1167⟩,⟨(R Z1974 u104 104),Z6374,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u64 (R u56 Z2848 56) 64),Z7503,(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4277 u20 20) u84 84),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1343,(R (R Z5362 u20 20) u84 84),Z1343,Z1343⟩,⟨Z2236,Z6586,Z2236,Z2236⟩,⟨(R u124 Z3088 124),Z7825,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u12 Z567 12),Z4535,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1487 93),Z5674,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2383 45),Z6876,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3385⟩,⟨⟨Z883,(R Z4804 u72 72),Z883,Z883⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6070 u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2577 49),(R Z7145 u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4127 u20 20) u84 84),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1192,(R (R Z5203 u20 20) u84 84),Z1192,Z1192⟩,⟨(R u56 Z2050 56),Z6432,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u113 Z2927 113),(R Z7531 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z406,Z4314,Z406,Z406⟩,⟨Z1362,(R (R Z5406 u20 20) u84 84),Z1362,Z1362⟩,⟨(R u100 Z2279 100),Z6634,(R u100 Z2279 100),(R u100 Z2279 100)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4652,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1503 29),Z5800,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2435,Z6927,Z2435,Z2435⟩,Z3462⟩,⟨⟨Z980,(R Z4840 u72 72),Z980,Z980⟩,⟨(R (R Z1788 u36 36) u39 39),Z6130,(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨(R u113 Z2615 113),Z7210,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3830,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1114,(R (R Z5057 u20 20) u84 84),Z1114,Z1114⟩,⟨(R (R u100 Z1866 100) u104 104),Z6208,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨Z2769,Z7315,Z2769,Z2769⟩⟩,⟨⟨Z263,Z4183,Z263,Z263⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),Z5267,(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨Z2175,Z6484,Z2175,Z2175⟩,⟨(R u124 Z2987 124),(R Z7644 u104 104),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z502,Z4415,Z502,Z502⟩,⟨Z1406,Z5510,Z1406,Z1406⟩,⟨(R u109 Z2322 109),Z6720,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u64 Z3267 64)⟩,⟨⟨(R Z747 u16 16),(R Z4756 u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1564 29),Z5990,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2516 113),Z6994,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1142,Z5101,Z1142,Z1142⟩,⟨Z1945,Z6274,Z1945,Z1945⟩,⟨(R u103 Z2829 103),Z7383,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z303,Z4234,Z303,Z303⟩,⟨Z1322,(R (R Z5329 u20 20) u84 84),Z1322,Z1322⟩,⟨Z2210,Z6548,Z2210,Z2210⟩,⟨(R u124 Z3032 124),(R Z7741 u104 104),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z538,Z4488,Z538,Z538⟩,⟨(R (R Z1460 u76 76) u84 84),Z5599,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u45 Z2339 45),(R Z6798 u104 104),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3333⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R (R Z4786 u20 20) u72 72) u84 84),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1606,Z6035,Z1606,Z1606⟩,⟨(R u113 Z2550 113),Z7083,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4024 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1173,Z5147,Z1173,Z1173⟩,⟨(R u103 Z2019 103),Z6402,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u56 Z2852 56),Z7509,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z357,(R (R Z4288 u20 20) u84 84),Z357,Z357⟩,⟨Z1348,(R (R Z5371 u20 20) u84 84),Z1348,Z1348⟩,⟨Z2240,(R Z6604 u104 104),Z2240,Z2240⟩,(R u124 Z3098 124)⟩,⟨⟨(R u12 Z574 12),Z4550,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1491 93),Z5718,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2395 45),Z6904,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3401⟩,⟨⟨(R Z907 u20 20),(R Z4812 u72 72),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6080,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2587 49),Z7176,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4138,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1196,Z5213,Z1196,Z1196⟩,⟨(R u109 Z2110 109),Z6452,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2939 113),(R Z7539 u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4327,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1380,(R (R Z5417 u20 20) u84 84),Z1380,Z1380⟩,⟨(R u45 Z2298 45),Z6654,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3201⟩,⟨⟨Z671,Z4671,Z671,Z671⟩,⟨(R u29 Z1508 29),Z5838,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2482 u104 104) u128 128),Z6949,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,Z3467⟩,⟨⟨(R Z986 u84 84),(R Z4850 u72 72),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u103 (R u100 Z1797 100) 103),Z6150,(R u103 (R u100 Z1797 100) 103),(R u103 (R u100 Z1797 100) 103)⟩,⟨(R (R (R Z2652 u20 20) u36 36) u60 60),Z7241,(R (R (R Z2652 u20 20) u36 36) u60 60),(R (R (R Z2652 u20 20) u36 36) u60 60)⟩,Z3741⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26460 ok26460)
