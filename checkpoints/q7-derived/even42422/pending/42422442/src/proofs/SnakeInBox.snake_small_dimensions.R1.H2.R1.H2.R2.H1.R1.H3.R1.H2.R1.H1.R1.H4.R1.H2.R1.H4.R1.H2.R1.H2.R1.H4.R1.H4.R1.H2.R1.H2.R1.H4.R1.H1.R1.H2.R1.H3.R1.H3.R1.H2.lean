import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s30737 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 3391773) (lf 548871) (lf 548871)) (node (lf 11068532865973856059428) (lf 810742501865848876) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 59928820162573) (lf 136355548954736) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792429645) (lf 1130517868833275972) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 9597722763) (lf 3539287) (lf 9597722763) (lf 9597722763)) (node (lf 64324987297813) (lf 1080971125838446656) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426780905495) (lf 9150404810258172526636) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577896691) (lf 7969876220142187741192) (lf 16577896691) (lf 16577896691))) (node (node (lf 30238650327059) (lf 3506559) (lf 30238650327059) (lf 30238650327059)) (node (lf 12953526453) (lf 622608) (lf 12953526453) (lf 12953526453)) (node (lf 16980353181) (lf 9372062987713613070400) (lf 16980353181) (lf 16980353181)) (node (lf 9372063017957162926262) (lf 7305658333195195957270) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1351843) (lf 622659) (lf 1351843) (lf 1351843)) (node (lf 17114341567) (lf 131951999451166) (lf 17114341567) (lf 17114341567)) (node (lf 7852564549) (lf 1130504671472320532) (lf 7852564549) (lf 7852564549)) (node (lf 14093884496544902398014) (lf 1153056756886061112) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1597587) (lf 3162407) (lf 1597587) (lf 1597587)) (node (lf 61026049810471) (lf 1144008874291871788) (lf 61026049810471) (lf 61026049810471)) (node (lf 14966907023) (lf 7896017197248293535772) (lf 14966907023) (lf 14966907023)) (node (lf 1135039063399366828) (lf 1130533262130511942) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 42334217805837) (lf 3195235) (lf 42334217805837) (lf 42334217805837)) (node (lf 9002839869819446395028) (lf 136347495530563) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798001593970114710) (lf 9371765740242601426990) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13724936103172250566708) (lf 1153049057083326472) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 963870385950048390) (lf 107214061027344) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1548459) (lf 1144001175226662928) (lf 1548459) (lf 1548459)) (node (lf 1826975) (lf 9298240000213807661152) (lf 1826975) (lf 1826975)) (node (lf 136905775554793) (lf 7305793448880598712356) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1368103) (lf 16912769148) (lf 1368103) (lf 1368103)) (node (lf 17248559295) (lf 100067235512366) (lf 17248559295) (lf 17248559295)) (node (lf 7047274567) (lf 1130538756467507222) (lf 7047274567) (lf 7047274567)) (node (lf 141304358969569) (lf 1153055658179723332) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 11074117765) (lf 3391797) (lf 11074117765) (lf 11074117765)) (node (lf 131403384938639) (lf 819754092724666420) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510223377) (lf 810734799445983262) (lf 6510223377) (lf 6510223377)) (node (lf 17114734831) (lf 1130538760896692312) (lf 17114734831) (lf 17114734831))) (node (node (lf 10671480971) (lf 3457393) (lf 10671480971) (lf 10671480971)) (node (lf 101717107957911) (lf 1135024766928781398) (lf 101717107957911) (lf 101717107957911)) (node (lf 761883) (lf 7896026217641687826484) (lf 761883) (lf 761883)) (node (lf 9298276040563618513076) (lf 8707800028486463782924) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12684861589) (lf 136350381572112) (lf 12684861589) (lf 12684861589)) (node (lf 8389140541) (lf 105558217064464) (lf 8389140541) (lf 8389140541)) (node (lf 17248821465) (lf 1130512367248523272) (lf 17248821465) (lf 17248821465)) (node (lf 141303956054201) (lf 7674674288259443916838) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1515687) (lf 1080953531236483100) (lf 1515687) (lf 1515687)) (node (lf 1630279) (lf 138550545711156) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 1130538757407031332) (lf 15503777959) (lf 15503777959)) (node (lf 9482770506747171569856) (lf 1153051260938453072) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 11208302727) (lf 3473729) (lf 11208302727) (lf 11208302727)) (node (lf 7717969971) (lf 963870386754863158) (lf 7717969971) (lf 7717969971)) (node (lf 14564237461) (lf 9150593953745941037086) (lf 14564237461) (lf 14564237461)) (node (lf 132507192107217) (lf 1152999579059339272) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12013707411) (lf 3506553) (lf 12013707411) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 1135039060579942512) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056403) (lf 1144014369366573110) (lf 2056403) (lf 2056403)) (node (lf 140204444672231) (lf 8781478919489890746382) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 8191210140077751713934) (lf 11543273516) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16980091037) (lf 105563585773596) (lf 16980091037) (lf 16980091037)) (node (lf 1990887) (lf 1130531059214909452) (lf 1990887) (lf 1990887)) (node (lf 14020088513050675347548) (lf 7674737348549831868472) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 3154485291) (lf 864780749256523806) (lf 3154485291) (lf 3154485291)) (node (lf 5973352517) (lf 139650862661696) (lf 5973352517) (lf 5973352517)) (node (lf 7449976939) (lf 1130512370469748792) (lf 7449976939) (lf 7449976939)) (lf 3211529)))) (node (node (node (node (lf 1138821) (lf 3359007) (lf 1138821) (lf 1138821)) (node (lf 11611234469) (lf 107213927055404) (lf 11611234469) (lf 11611234469)) (node (lf 100344827885064449117683724) (lf 139654620758136) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104396091627) (lf 1130531062973005892) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13624270987) (lf 3440987) (lf 13624270987) (lf 13624270987)) (node (lf 134702591025331) (lf 1135012667535679552) (lf 134702591025331) (lf 134702591025331)) (node (lf 135804250415303) (lf 9150593961442522431532) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577880243) (lf 1153029265873731592) (lf 16577880243) (lf 16577880243))) (node (node (lf 10256632915856606773254) (lf 1335312) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 516157) (lf 16643981328) (lf 516157) (lf 516157)) (node (lf 6510338079) (lf 1144031961552699468) (lf 6510338079) (lf 6510338079)) (node (lf 66528440393817) (lf 7969876227838769135638) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1351717) (lf 14362894422) (lf 1351717) (lf 1351717)) (node (lf 12819226783) (lf 95669054717996) (lf 12819226783) (lf 12819226783)) (node (lf 16443580645) (lf 1130537656821645332) (lf 16443580645) (lf 16443580645)) (node (lf 141304358887615) (lf 8707755023276515573828) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1409359877) (lf 3309863) (lf 1409359877) (lf 1409359877)) (node (lf 11142328842320922066958) (lf 819750800632234030) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1071971074081079438) (lf 1008892084881031196) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 69826572574823) (lf 140754334302278) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 774704907278172292) (lf 3178857) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 31339772796967) (lf 138551552344140) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120901719) (lf 1144009971320061998) (lf 8120901719) (lf 8120901719)) (node (lf 16980549875) (lf 6789041407241773760524) (lf 16980549875) (lf 16980549875))) (node (node (lf 253979) (lf 105564055535632) (lf 253979) (lf 253979)) (node (lf 1564827) (lf 1080958476085461008) (lf 1564827) (lf 1564827)) (node (lf 1585320401457348696) (lf 9372081019704308629600) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141303956299993) (lf 7674737337554715590692) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 10847144907794593103878) (lf 17046683715) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 2105537) (lf 123156980039726) (lf 2105537) (lf 2105537)) (node (lf 7986798663) (lf 747687708499165220) (lf 7986798663) (lf 7986798663)) (node (lf 141304358772929) (lf 8560262136579375169606) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 13221798021) (lf 3178809) (lf 13221798021) (lf 13221798021)) (node (lf 16174669997) (lf 98961147322420) (lf 16174669997) (lf 16174669997)) (node (lf 16107962577) (lf 9150404802561591132190) (lf 16107962577) (lf 16107962577)) (node (lf 17114718439) (lf 1130533264412213352) (lf 17114718439) (lf 17114718439))) (node (node (lf 11745353871) (lf 3391859) (lf 11745353871) (lf 11745353871)) (node (lf 135802102669463) (lf 1080987063388209219) (lf 135802102669463) (lf 135802102669463)) (node (lf 778267) (lf 1008905279020564532) (lf 778267) (lf 778267)) (node (lf 69827109511223) (lf 8707836057283482812428) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1302559) (lf 138546787147792) (lf 1302559) (lf 1302559)) (node (lf 4094009373) (lf 131948912148496) (lf 4094009373) (lf 4094009373)) (node (lf 942181) (lf 1130522262853320712) (lf 942181) (lf 942181)) (node (lf 9445854497302812229816) (lf 7969876236634862157862) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 15637880999) (lf 1134992876326379548) (lf 15637880999) (lf 15637880999)) (node (lf 127008023044231) (lf 117659958689846) (lf 127008023044231) (lf 127008023044231)) (node (lf 8121032807) (lf 1130504672680280102) (lf 8121032807) (lf 8121032807)) (node (lf 3162371) (lf 1153049062452035672) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355835527) (lf 3293511) (lf 13355835527) (lf 13355835527)) (node (lf 12282388627) (lf 1080963973643788342) (lf 12282388627) (lf 12282388627)) (node (lf 16443285653) (lf 9372026940224896368670) (lf 16443285653) (lf 16443285653)) (node (lf 16175177961) (lf 7231862342004387381256) (lf 16175177961) (lf 16175177961))) (node (node (lf 1220629) (lf 3375485) (lf 1220629) (lf 1220629)) (node (lf 66524816023607) (lf 1135043456478969976) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810525) (lf 9371909859828724056118) (lf 1810525) (lf 1810525)) (node (lf 136905775440055) (lf 1153049057485979662) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 15101075613) (lf 13087653934) (lf 15101075613) (lf 15101075613)) (node (lf 4362592303) (lf 131951865233436) (lf 4362592303) (lf 4362592303)) (node (lf 1925315) (lf 1130493675953225742) (lf 1925315) (lf 1925315)) (node (lf 114852565098911132447113276) (lf 8560226100085774745656) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 90068884478223274941366282) (lf 107212987531294) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5973254153) (lf 16643981388) (lf 5973254153) (lf 5973254153)) (node (lf 16040943819) (lf 1130533261190987832) (lf 16040943819) (lf 16040943819)) (lf 3244303)))) (node (node (node (node (lf 1138823) (lf 3490079) (lf 1138823) (lf 1138823)) (node (lf 11611185293) (lf 1008900880973979692) (lf 11611185293) (lf 11611185293)) (node (lf 16040730827) (lf 6715389547731715719196) (lf 16040730827) (lf 16040730827)) (node (lf 132507057823917) (lf 140750642962500) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 24740152582155) (lf 3318163) (lf 24740152582155) (lf 24740152582155)) (node (lf 103916265447573) (lf 117660831105100) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804116164759) (lf 9372080991117006307372) (lf 135804116164759) (lf 135804116164759)) (node (lf 66528306159669) (lf 8707754990291166740488) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 118209782145171) (lf 85766403489808) (lf 118209782145171) (lf 118209782145171)) (node (lf 1007677) (lf 1080949679992307728) (lf 1007677) (lf 1007677)) (node (lf 15101321431) (lf 1144037459110920268) (lf 15101321431) (lf 15101321431)) (node (lf 66528440164409) (lf 1153040261929697302) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 12148121765) (lf 16107044899) (lf 12148121765) (lf 12148121765)) (node (lf 1581121) (lf 11543347244) (lf 1581121) (lf 1581121)) (node (lf 15906676933) (lf 1130494776001740822) (lf 15906676933) (lf 15906676933)) (node (lf 9445881521099733975230) (lf 7969930296323065118788) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 2483134469) (lf 3391789) (lf 2483134469) (lf 2483134469)) (node (lf 11745452175) (lf 95662612439086) (lf 11745452175) (lf 11745452175)) (node (lf 1712209) (lf 9371909845535072895004) (lf 1712209) (lf 1712209)) (node (lf 69826438291503) (lf 1130533262801600592) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 94568470126724) (lf 3211631) (lf 94568470126724) (lf 94568470126724)) (node (lf 65424767508503) (lf 1008923975214694486) (lf 65424767508503) (lf 65424767508503)) (node (lf 16711885015) (lf 9371909855430677545006) (lf 16711885015) (lf 16711885015)) (node (lf 139104933028021) (lf 1153002877862707212) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1269899) (lf 13086851088) (lf 1269899) (lf 1269899)) (node (lf 1400987) (lf 1080959575597105168) (lf 1400987) (lf 1400987)) (node (lf 15101321433) (lf 1130484879457419272) (lf 15101321433) (lf 15101321433)) (node (lf 136905775325369) (lf 8560226089090658467876) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12282290311) (lf 783715955829489692) (lf 12282290311) (lf 12282290311)) (node (lf 680003) (lf 139649654702126) (lf 680003) (lf 680003)) (node (lf 16577798375) (lf 1130511269615927332) (lf 16577798375) (lf 16577798375)) (node (lf 141304224686305) (lf 1153049061244076102) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 2617319431) (lf 3391803) (lf 2617319431) (lf 2617319431)) (node (lf 1581229) (lf 1080962877555081268) (lf 1581229) (lf 1581229)) (node (lf 16309215443) (lf 1008893184392658974) (lf 16309215443) (lf 16309215443)) (node (lf 1974385) (lf 140754334580840) (lf 1974385) (lf 1974385))) (node (node (lf 44531361898505) (lf 3162487) (lf 44531361898505) (lf 44531361898505)) (node (lf 105015642742935) (lf 1135030262339436640) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810643) (lf 8855446060660679245876) (lf 1810643) (lf 1810643)) (node (lf 69826975162455) (lf 9003074034455920082956) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 10551960982613777399822) (lf 139651063988240) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953559213) (lf 1135039055815114768) (lf 12953559213) (lf 12953559213)) (node (lf 942147) (lf 1130537656016338952) (lf 942147) (lf 942147)) (node (lf 1024123) (lf 1153030367398641702) (lf 1024123) (lf 1024123))) (node (node (lf 1908901) (lf 1144021518205829148) (lf 1908901) (lf 1908901)) (node (lf 7047012421) (lf 138550679928886) (lf 7047012421) (lf 7047012421)) (node (lf 13282196226605860044900) (lf 1130531060959739942) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3350935))) (node (node (node (lf 7305658333200028598407) (lf 3391821) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31339638579237) (lf 105564055633984) (lf 31339638579237) (lf 31339638579237)) (node (lf 1098997070428668052) (lf 9150368781461153497132) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 141303419314385) (lf 7231871349203642138632) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 99516339626131) (lf 3473789) (lf 99516339626131) (lf 99516339626131)) (node (lf 1405189058262908980) (lf 1144052856904466556) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 8389369933) (lf 9371954895824997842998) (lf 8389369933) (lf 8389369933)) (node (lf 140204310323415) (lf 7674584206371291693076) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 123158188507292) (lf 12215148598) (lf 123158188507292) (lf 123158188507292)) (node (lf 4228309023) (lf 94568603549726) (lf 4228309023) (lf 4228309023)) (node (lf 8929278100447367282850) (lf 140747891392526) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 139104664527037) (lf 1153035866164822072) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 11745452171) (lf 1080950779504255006) (lf 11745452171) (lf 11745452171)) (node (lf 7047094281) (lf 131955757547606) (lf 7047094281) (lf 7047094281)) (node (lf 68727060930667) (lf 1107986673805738040) (lf 68727060930667) (lf 68727060930667)) (lf 3490065)))) (node (node (node (node (lf 1204363) (lf 3227941) (lf 1204363) (lf 1204363)) (node (lf 130303739076749) (lf 1080971124496269356) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040730767) (lf 9150359765465805717532) (lf 16040730767) (lf 16040730767)) (node (lf 9298240007368016167084) (lf 1130517868967493702) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 42332338626565) (lf 3473761) (lf 42332338626565) (lf 42332338626565)) (node (lf 134702322458773) (lf 131952334995532) (lf 134702322458773) (lf 134702322458773)) (node (lf 8191327264458147414166) (lf 819750794793762862) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727329300533) (lf 1153035862943596552) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 118209782145159) (lf 107212987154448) (lf 118209782145159) (lf 118209782145159)) (node (lf 417835) (lf 864777994168942608) (lf 417835) (lf 417835)) (node (lf 1827031) (lf 9298167937122211463254) (lf 1827031) (lf 1827031)) (node (lf 66527500640313) (lf 1153012775078117412) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 15369281669) (lf 16644333688) (lf 15369281669) (lf 15369281669)) (node (lf 175926223028284) (lf 136350985551916) (lf 175926223028284) (lf 175926223028284)) (node (lf 15369543845) (lf 1130531059885998102) (lf 15369543845) (lf 15369543845)) (node (lf 141304359002353) (lf 9002983993249698086980) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 9463472261) (lf 3359023) (lf 9463472261) (lf 9463472261)) (node (lf 16040452263) (lf 1080959575597277230) (lf 16040452263) (lf 16040452263)) (node (lf 62128917192781) (lf 8264916051025648255006) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203907735787) (lf 1130531064315183192) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 25840603766799) (lf 3342703) (lf 25840603766799) (lf 25840603766799)) (node (lf 65424633159703) (lf 1117010366271782998) (lf 65424633159703) (lf 65424633159703)) (node (lf 778333) (lf 9371954891426951331886) (lf 778333) (lf 778333)) (node (lf 16980549861) (lf 8707691942095406694412) (lf 16980549861) (lf 16980549861))) (node (node (lf 10478164998020038606868) (lf 123156241842192) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1548349) (lf 1144013269854748688) (lf 1548349) (lf 1548349)) (node (lf 15101305041) (lf 1130504670667014152) (lf 15101305041) (lf 15101305041)) (node (lf 136905641238745) (lf 9076734923155465437220) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 127005875364007) (lf 89620667269148) (lf 127005875364007) (lf 127005875364007)) (node (lf 1728707) (lf 117659824472116) (lf 1728707) (lf 1728707)) (node (lf 16040911047) (lf 1130522264732368932) (lf 16040911047) (lf 16040911047)) (node (lf 141303956250817) (lf 9002983999846767853648) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 4764917767) (lf 3350935) (lf 4764917767) (lf 4764917767)) (node (lf 131954281660588) (lf 1116991671687995444) (lf 131954281660588) (lf 131954281660588)) (node (lf 14161584277) (lf 8855401012569777553438) (lf 14161584277) (lf 14161584277)) (node (lf 1657386792662171728) (lf 1130538762775740532) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1225023080250851336) (lf 3342711) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 9076653869361651925158) (lf 1117024659922944112) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827027) (lf 9298239976024551850036) (lf 1827027) (lf 1827027)) (node (lf 113038991888536552793096246) (lf 1153002877996924942) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 14966579351) (lf 10940039198) (lf 14966579351) (lf 14966579351)) (node (lf 12685058205) (lf 94568469331996) (lf 12685058205) (lf 12685058205)) (node (lf 1990885) (lf 140746616168456) (lf 1990885) (lf 1990885)) (node (lf 2089211) (lf 7305793459875714990136) (lf 2089211) (lf 2089211))) (node (node (lf 1908873) (lf 810737553727979550) (lf 1908873) (lf 1908873)) (node (lf 5436399625) (lf 123158187999296) (lf 5436399625) (lf 5436399625)) (node (lf 136905372803301) (lf 1130538757541249062) (lf 136905372803301) (lf 136905372803301)) (lf 3514795))) (node (node (node (lf 9195012228) (lf 3359063) (lf 9195012228) (lf 9195012228)) (node (lf 64324987412501) (lf 1008911880586788928) (lf 64324987412501) (lf 64324987412501)) (node (lf 65426915254343) (lf 8264952087519248678956) (lf 65426915254343) (lf 65426915254343)) (node (lf 9445818464107210014928) (lf 7305739390291907379208) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10537312389) (lf 3383707) (lf 10537312389) (lf 10537312389)) (node (lf 136901614297269) (lf 11677319184) (lf 136901614297269) (lf 136901614297269)) (node (lf 16980386013) (lf 1116998268757835840) (lf 16980386013) (lf 16980386013)) (node (lf 9372063017957968363734) (lf 7969885233938512265236) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 303139) (lf 12885450816) (lf 303139) (lf 303139)) (node (lf 8523341855) (lf 105563719991326) (lf 8523341855) (lf 8523341855)) (node (lf 7047258181) (lf 1130493676355878932) (lf 7047258181) (lf 7047258181)) (node (lf 9445872513899808129212) (lf 1153051259327840312) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 24741897609229) (lf 1134993975838007326) (lf 24741897609229) (lf 24741897609229)) (node (lf 12175328511995280900106) (lf 131956428636256) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 62129722662989) (lf 140754334187576) (lf 62129722662989) (lf 62129722662989)) (lf 3326229))))) (node (node (node (node (node (lf 548883) (lf 3473693) (lf 548883) (lf 548883)) (node (lf 11068532857727317475340) (lf 819749701120606252) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 59928551661581) (lf 138554572243056) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792429613) (lf 972885277557686299) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 11476770955) (lf 3277145) (lf 11476770955) (lf 11476770955)) (node (lf 93091568025198314593337380) (lf 1116998271643877440) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103367511432038939215151174) (lf 9297978762848117375020) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443662547) (lf 8560172030501967134728) (lf 16443662547) (lf 16443662547))) (node (node (lf 47830836371475) (lf 3539327) (lf 47830836371475) (lf 47830836371475)) (node (lf 136902151184565) (lf 14362001424) (lf 136902151184565) (lf 136902151184565)) (node (lf 1826911) (lf 9372081002112122585152) (lf 1826911) (lf 1826911)) (node (lf 9372058511608756486326) (lf 7305739397988488773654) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1368227) (lf 1597516) (lf 1368227) (lf 1368227)) (node (lf 12819292335) (lf 136350046027806) (lf 12819292335) (lf 12819292335)) (node (lf 7852564517) (lf 1130512368053829652) (lf 7852564517) (lf 7852564517)) (node (lf 14093884496544365527102) (lf 7674737355146901635140) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 7158066364012550996100) (lf 3211559) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61026049777679) (lf 1144008871808360492) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040648847) (lf 8264952078723155656732) (lf 16040648847) (lf 16040648847)) (node (lf 1957999) (lf 1130537660177088582) (lf 1957999) (lf 1957999))) (node (node (lf 81000834017446539126980612) (lf 3228003) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9002857884217955877012) (lf 136352529055820) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1777753) (lf 1008901980485681198) (lf 1777753) (lf 1777753)) (node (lf 139104933028083) (lf 1153051256106614792) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 963870386419851398) (lf 98966985670672) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 2056381) (lf 783720896249823248) (lf 2056381) (lf 2056381)) (node (lf 17114587295) (lf 9372026976508780085344) (lf 17114587295) (lf 17114587295)) (node (lf 136905775554777) (lf 7674728330355460833316) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 30239724199943) (lf 16912449603) (lf 30239724199943) (lf 30239724199943)) (node (lf 1581245) (lf 105564793733166) (lf 1581245) (lf 1581245)) (node (lf 7047274535) (lf 140747891458070) (lf 7047274535) (lf 7047274535)) (node (lf 141304358969537) (lf 7969930297422576746566) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 13221601413) (lf 3424565) (lf 13221601413) (lf 13221601413)) (node (lf 8781505959233624260750) (lf 864790095440904244) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7583965201) (lf 8264952079822667284510) (lf 7583965201) (lf 7583965201)) (node (lf 140203907735727) (lf 140751985139800) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 11745222795) (lf 3482023) (lf 11745222795) (lf 11745222795)) (node (lf 135802102669491) (lf 1144031964036055126) (lf 135802102669491) (lf 135802102669491)) (node (lf 778323) (lf 8264961099116549947444) (lf 778323) (lf 778323)) (node (lf 2023543) (lf 9076734909961325903884) (lf 2023543) (lf 2023543))) (node (node (lf 12684861581) (lf 136347495456784) (lf 12684861581) (lf 12684861581)) (node (lf 4094074925) (lf 1116998268757737488) (lf 4094074925) (lf 4094074925)) (node (lf 17248821457) (lf 936833943771676680) (lf 17248821457) (lf 17248821457)) (node (lf 136904835801273) (lf 8707691956389057855526) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1368201) (lf 1080949679992627228) (lf 1368201) (lf 1368201)) (node (lf 12027736550504384708614) (lf 139650057355316) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9076870068535266164902) (lf 140748495478820) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 9482770506746634698944) (lf 9076870055333542608976) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 13355786375) (lf 3506497) (lf 13355786375) (lf 13355786375)) (node (lf 12282405043) (lf 1008906383028650038) (lf 12282405043) (lf 12282405043)) (node (lf 16443449493) (lf 9298167906335885885470) (lf 16443449493) (lf 16443449493)) (node (lf 16175194345) (lf 6124994647185017716744) (lf 16175194345) (lf 16175194345))) (node (node (lf 12013723795) (lf 3539321) (lf 12013723795) (lf 12013723795)) (node (lf 1515577) (lf 1144046257687216240) (lf 1515577) (lf 1515577)) (node (lf 2056395) (lf 8265105215404137693238) (lf 2056395) (lf 2056395)) (node (lf 140204444672215) (lf 1153022669206519822) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 12953313437) (lf 13087637548) (lf 12953313437) (lf 12953313437)) (node (lf 9298023808193998979228) (lf 10469605404) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1892547) (lf 1130533258238197772) (lf 1892547) (lf 1892547)) (node (lf 14020088513050675347516) (lf 7969885253729721565240) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 3020251147) (lf 878307491057238046) (lf 3020251147) (lf 3020251147)) (node (lf 7047094341) (lf 14362001484) (lf 7047094341) (lf 7047094341)) (node (lf 16040960235) (lf 1130517868027969592) (lf 16040960235) (lf 16040960235)) (lf 3293449)))) (node (node (node (node (lf 1204357) (lf 3408159) (lf 1204357) (lf 1204357)) (node (lf 11611234445) (lf 963864889196724268) (lf 11611234445) (lf 11611234445)) (node (lf 100344827939109294114947084) (lf 139654889193596) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057873069) (lf 1130533261996294212) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7453250302387237781643) (lf 3473755) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 99517816152213) (lf 1135014321366990912) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441649815) (lf 9298167914032467279916) (lf 119311441649815) (lf 119311441649815)) (node (lf 16309182643) (lf 7674737322161552801800) (lf 16309182643) (lf 16309182643))) (node (node (lf 10256777044238822162438) (lf 548880) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 499763) (lf 16912449552) (lf 499763) (lf 499763)) (node (lf 8523604055) (lf 1080987063388209228) (lf 8523604055) (lf 8523604055)) (node (lf 66528440393785) (lf 1153029266813255702) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10773348927599370608674) (lf 15033720928) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 17114325167) (lf 98967589650476) (lf 17114325167) (lf 17114325167)) (node (lf 15638241477) (lf 1130538756333289492) (lf 15638241477) (lf 15638241477)) (node (lf 140204310388959) (lf 9002902928456405270596) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 2483101701) (lf 3326247) (lf 2483101701) (lf 2483101701)) (node (lf 11142328850567594852366) (lf 819750794189783086) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1071978771065159822) (lf 1134992876326453276) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 62129856897071) (lf 972891879123910736) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 85771370446980) (lf 3211625) (lf 85771370446980) (lf 85771370446980)) (node (lf 34638441930791) (lf 139648916504652) (lf 34638441930791) (lf 34638441930791)) (node (lf 8120967257) (lf 8265105211006091182126) (lf 8120967257) (lf 8120967257)) (node (lf 139104664576181) (lf 1152999579327774732) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1286299) (lf 105557613084688) (lf 1286299) (lf 1286299)) (node (lf 2056383) (lf 1135001672419213328) (lf 2056383) (lf 2056383)) (node (lf 1585320401457348688) (lf 698134917183275016) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141303956299961) (lf 7969885242734605287460) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 10847144912192639614982) (lf 17047249022) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 565315) (lf 131953073193006) (lf 565315) (lf 565315)) (node (lf 7986798631) (lf 1130494776941264932) (lf 7986798631) (lf 7986798631)) (node (lf 141304224751857) (lf 9002983994349209714758) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 1105927) (lf 3211577) (lf 1105927) (lf 1105927)) (node (lf 1581231) (lf 963869287243235380) (lf 1581231) (lf 1581231)) (node (lf 1761491) (lf 864777994974527518) (lf 1761491) (lf 1761491)) (node (lf 16040911023) (lf 1130534363923857512) (lf 16040911023) (lf 16040911023))) (node (node (lf 783713206178758790) (lf 3195253) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 100617327796375) (lf 1080987068958376032) (lf 100617327796375) (lf 100617327796375)) (node (lf 614427) (lf 1080962874132234292) (lf 614427) (lf 614427)) (node (lf 66528440148023) (lf 9002983962463372509196) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 10551816850382935736334) (lf 138551552344080) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8389107757) (lf 136347495530512) (lf 8389107757) (lf 8389107757)) (node (lf 827427) (lf 1130531058946473992) (lf 827427) (lf 827427)) (node (lf 9187586568371679461560) (lf 1153029267886997542) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 15637733513) (lf 1135014318951071772) (lf 15637733513) (lf 15637733513)) (node (lf 1035945575395639430) (lf 123157516910646) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66528037642341) (lf 1130511269750145062) (lf 66528037642341) (lf 66528037642341)) (node (lf 3260675) (lf 1153055659521900632) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11208417415) (lf 3424585) (lf 11208417415) (lf 11208417415)) (node (lf 16308953267) (lf 1116992774085738550) (lf 16308953267) (lf 16308953267)) (node (lf 1098999269854691524) (lf 6641611587432091074604) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 141303419347153) (lf 7305649318299359805448) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 29139004465171) (lf 3391869) (lf 29139004465171) (lf 29139004465171)) (node (lf 66524816023605) (lf 1144050655733727352) (lf 66524816023605) (lf 66524816023605)) (node (lf 6510321741) (lf 8855446061760190873654) (lf 6510321741) (lf 6510321741)) (node (lf 136905775308983) (lf 1153051256509267982) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 12886196380) (lf 12080930868) (lf 12886196380) (lf 12886196380)) (node (lf 4362592287) (lf 136349911810076) (lf 4362592287) (lf 4362592287)) (node (lf 1925283) (lf 936833944174329870) (lf 1925283) (lf 1925283)) (node (lf 141304224719085) (lf 8707800052675719594040) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 11745468587) (lf 963857187447791646) (lf 11745468587) (lf 11745468587)) (node (lf 7046995977) (lf 16912449612) (lf 7046995977) (lf 7046995977)) (node (lf 16040943787) (lf 1130534360702631992) (lf 16040943787) (lf 16040943787)) (lf 3375377)))) (node (node (node (node (lf 1204359) (lf 3522847) (lf 1204359) (lf 1204359)) (node (lf 15906218149) (lf 1008913530458210348) (lf 15906218149) (lf 15906218149)) (node (lf 16040730823) (lf 774704902915325980) (lf 16040730823) (lf 16040730823)) (node (lf 139104396091565) (lf 140750642700356) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 42332338626571) (lf 3375457) (lf 42332338626571) (lf 42332338626571)) (node (lf 134702859493557) (lf 123156241842252) (lf 134702859493557) (lf 134702859493557)) (node (lf 122609976533143) (lf 7084360467899201519662) (lf 122609976533143) (lf 122609976533143)) (node (lf 68727329415221) (lf 1153030365385375752) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 100615985488007) (lf 107212852920336) (lf 100615985488007) (lf 100615985488007)) (node (lf 516139) (lf 1134992876326060048) (lf 516139) (lf 516139)) (node (lf 1843423) (lf 1117024657037197388) (lf 1843423) (lf 1843423)) (node (lf 66528306077785) (lf 1153049058022850582) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 15369347237) (lf 16107462768) (lf 15369347237) (lf 15369347237)) (node (lf 1441187619047702584) (lf 117659287601196) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15906676901) (lf 828747553654112278) (lf 15906676901) (lf 15906676901)) (node (lf 9445881521099197104318) (lf 8560226106682844512324) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 2483200005) (lf 3457325) (lf 2483200005) (lf 2483200005)) (node (lf 16040452267) (lf 963865983540813870) (lf 16040452267) (lf 16040452267)) (node (lf 6510223437) (lf 9298275991627431346204) (lf 6510223437) (lf 6510223437)) (node (lf 13503584177088541573222) (lf 1130537660848177232) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1171471) (lf 3244399) (lf 1171471) (lf 1171471)) (node (lf 30239992635415) (lf 1008923970718318659) (lf 30239992635415) (lf 30239992635415)) (node (lf 136904298930391) (lf 8855446057362144362542) (lf 136904298930391) (lf 136904298930391)) (node (lf 16712114405) (lf 7674584201973245181964) (lf 16712114405) (lf 16712114405))) (node (node (lf 1286173) (lf 117658683621392) (lf 1286173) (lf 1286173)) (node (lf 2056363) (lf 1135002771930857488) (lf 2056363) (lf 2056363)) (node (lf 15101321425) (lf 1130485978969063432) (lf 15101321425) (lf 15101321425)) (node (lf 141303956283625) (lf 8707800041680603316260) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 15503646887) (lf 810737553593761820) (lf 15503646887) (lf 15503646887)) (node (lf 1614019) (lf 100067638165556) (lf 1614019) (lf 1614019)) (node (lf 15638257863) (lf 1130512369127571492) (lf 15638257863) (lf 15638257863)) (node (lf 141304224686273) (lf 1153055658313941062) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 4764803079) (lf 3473723) (lf 4764803079) (lf 4764803079)) (node (lf 1974445) (lf 1080962874132160564) (lf 1974445) (lf 1974445)) (node (lf 14430134419) (lf 1116979577060163614) (lf 14430134419) (lf 14430134419)) (node (lf 62129856946281) (lf 140754334613612) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 44531361882121) (lf 3252619) (lf 44531361882121) (lf 44531361882121)) (node (lf 135802505322663) (lf 1135030264486920288) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810635) (lf 9150593965840568942644) (lf 1810635) (lf 1810635)) (node (lf 69826975031351) (lf 1153051256375050252) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 86441664369572064459407374) (lf 10940022812) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953559197) (lf 1144050653250650128) (lf 12953559197) (lf 12953559197)) (node (lf 106994141370981130044981282) (lf 1130538755527983112) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1040507) (lf 1153035864956862502) (lf 1040507) (lf 1040507))) (node (node (lf 15637717129) (lf 774708756708950046) (lf 15637717129) (lf 15637717129)) (node (lf 4765294601) (lf 139650191573046) (lf 4765294601) (lf 4765294601)) (node (lf 136905372803303) (lf 1130533259983028262) (lf 136905372803303) (lf 136905372803303)) (lf 3416479))) (node (node (node (lf 1122313) (lf 3457357) (lf 1122313) (lf 1122313)) (node (lf 31339638579221) (lf 107215269232704) (lf 31339638579221) (lf 31339638579221)) (node (lf 1098999269451923604) (lf 9297942734051098345516) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 17248952553) (lf 7305658325498614562824) (lf 17248952553) (lf 17248952553))) (node (node (lf 10537312403) (lf 3506557) (lf 10537312403) (lf 10537312403)) (node (lf 1405189058732695604) (lf 10469212176) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 6241755165) (lf 9150666024534118629430) (lf 6241755165) (lf 6241755165)) (node (lf 140204310323383) (lf 9076626827968315326484) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 15033958558) (lf 12214362166) (lf 15033958558) (lf 15033958558)) (node (lf 8523341879) (lf 95668115193886) (lf 8523341879) (lf 8523341879)) (node (lf 1876069) (lf 140754333843470) (lf 1876069) (lf 1876069)) (node (lf 9445872513900345131228) (lf 8781623057767711047736) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 15772016811) (lf 1080971123556745246) (lf 15772016811) (lf 15772016811)) (node (lf 7047159817) (lf 136353804124246) (lf 7047159817) (lf 7047159817)) (node (lf 68726792478797) (lf 1130538758749208632) (lf 68726792478797) (lf 68726792478797)) (lf 3522833)))) (node (node (node (node (lf 1335435) (lf 3260709) (lf 1335435) (lf 1335435)) (node (lf 8707709974640019669132) (lf 1116987276527599660) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040681671) (lf 9297933718055750565916) (lf 16040681671) (lf 16040681671)) (node (lf 1080994218402152620) (lf 972886381565771846) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 24740957921293) (lf 3490145) (lf 24740957921293) (lf 24740957921293)) (node (lf 6936804533563976614036) (lf 131948912148547) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798002144061571222) (lf 7896026214343152943150) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 112434676557187077582389300) (lf 8560262102494514708488) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 819742003734659206) (lf 94568939094032) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 94905178124558540946620442) (lf 1080950779503951888) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 17114587351) (lf 9371954913417183887446) (lf 17114587351) (lf 17114587351)) (node (lf 13872496543863466033208) (lf 7674674287159932289060) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 99517413499013) (lf 16643981379) (lf 99517413499013) (lf 99517413499013)) (node (lf 175926223028280) (lf 138550008840236) (lf 175926223028280) (lf 175926223028280)) (node (lf 1892455) (lf 1130533258909286422) (lf 1892455) (lf 1892455)) (node (lf 141304359002337) (lf 9076770969544670511172) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 10000343173) (lf 3408175) (lf 10000343173) (lf 10000343173)) (node (lf 16040583343) (lf 1135002774548742190) (lf 16040583343) (lf 16040583343)) (node (lf 53331750395921) (lf 9371720695450234617886) (lf 53331750395921) (lf 53331750395921)) (node (lf 16175194347) (lf 1130533263338471512) (lf 16175194347) (lf 16175194347))) (node (node (lf 25840603750411) (lf 3375473) (lf 25840603750411) (lf 25840603750411)) (node (lf 93694038668630720082395158) (lf 1117010363385823299) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 761939) (lf 9372026949020989390894) (lf 761939) (lf 761939)) (node (lf 139104664461493) (lf 1153022669072302092) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10478164998020038606860) (lf 131952334995472) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362575925) (lf 864791188308672528) (lf 4362575925) (lf 4362575925)) (node (lf 17248821469) (lf 882790748243132424) (lf 17248821469) (lf 17248821469)) (node (lf 136905641107641) (lf 1153035864822644772) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 8486322024707295297670) (lf 85767007789084) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1613893) (lf 123157382692916) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 1130531060825522212) (lf 16040911015) (lf 16040911015)) (node (lf 141303419248833) (lf 1153040265822011472) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 4765048839) (lf 3375425) (lf 4765048839) (lf 4765048839)) (node (lf 1466419) (lf 1144013272338382900) (lf 1466419) (lf 1466419)) (node (lf 16443400341) (lf 9298122870339612098590) (lf 16443400341) (lf 16443400341)) (node (lf 1657386792662138960) (lf 140754334679156) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1225023080250834952) (lf 3408249) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 9076653869361651925142) (lf 1117024657037197379) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827019) (lf 8265006136212335362102) (lf 1827019) (lf 1827019)) (node (lf 140204444672243) (lf 1153003977508569102) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 12819095695) (lf 10603749406) (lf 12819095695) (lf 12819095695)) (node (lf 16980091061) (lf 95667980976156) (lf 16980091061) (lf 16980091061)) (node (lf 1876163) (lf 140754333794312) (lf 1876163) (lf 1876163)) (node (lf 2056435) (lf 7674728341350577111096) (lf 2056435) (lf 2056435))) (node (node (lf 15637880969) (lf 810734798842003486) (lf 15637880969) (lf 15637880969)) (node (lf 7047159879) (lf 131954281152576) (lf 7047159879) (lf 7047159879)) (node (lf 16712016101) (lf 140748629696550) (lf 16712016101) (lf 16712016101)) (lf 3547567))) (node (node (node (lf 1006739467) (lf 3408215) (lf 1006739467) (lf 1006739467)) (node (lf 31339638464533) (lf 1008911876090257472) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106488855) (lf 8855247897879028072492) (lf 48934106488855) (lf 48934106488855)) (node (lf 1990771) (lf 1153022668803866632) (lf 1990771) (lf 1990771))) (node (node (lf 12147990677) (lf 3408255) (lf 12147990677) (lf 12147990677)) (node (lf 12953526455) (lf 12080021520) (lf 12953526455) (lf 12953526455)) (node (lf 15101304989) (lf 9150548936441364922432) (lf 15101304989) (lf 15101304989)) (node (lf 9372063017957968363702) (lf 1153035863748902932) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 319523) (lf 13087801408) (lf 319523) (lf 319523)) (node (lf 12953575607) (lf 10603823134) (lf 12953575607) (lf 12953575607)) (node (lf 7047258149) (lf 747682760227078164) (lf 7047258149) (lf 7047258149)) (node (lf 9335178535360133824700) (lf 1153052358839484472) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 59926403964965) (lf 1135014319085289502) (lf 59926403964965) (lf 59926403964965)) (node (lf 1925323) (lf 136354475212896) (lf 1925323) (lf 1925323)) (node (lf 68727060930637) (lf 891820488761327684) (lf 68727060930637) (lf 68727060930637)) (lf 3277079))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3490077) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11068532865973856059404) (lf 864785697394393132) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 100344827939109294114947140) (lf 139654083887216) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68726792233005) (lf 972885282054144068) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13624254603) (lf 3359067) (lf 13624254603) (lf 13624254603)) (node (lf 93091568025198314593337364) (lf 1116999922857476160) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103366625961301253300994070) (lf 1008900880974053420) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16443662515) (lf 9002893888271801679880) (lf 16443662515) (lf 16443662515))) (node (node (lf 47830836371463) (lf 1335363) (lf 47830836371463) (lf 47830836371463)) (node (lf 16711622837) (lf 15033171984) (lf 16711622837) (lf 16711622837)) (node (lf 6510338135) (lf 1008923970718318668) (lf 6510338135) (lf 6510338135)) (node (lf 2039929) (lf 7674674279463350894614) (lf 2039929) (lf 2039929))) (node (node (lf 1400995) (lf 14362632278) (lf 1400995) (lf 1400995)) (node (lf 12819292319) (lf 138549069316126) (lf 12819292319) (lf 12819292319)) (node (lf 6778560549) (lf 1130531059751780372) (lf 6778560549) (lf 6778560549)) (node (lf 115457101795695841518534718) (lf 7969885260326791331908) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1089541) (lf 3227943) (lf 1089541) (lf 1089541)) (node (lf 11142112669538808283150) (lf 1144021519279570988) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1071978771065159878) (lf 7896026204447548293148) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 69826572574827) (lf 1130538759688732742) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 95118293049483) (lf 3309923) (lf 95118293049483) (lf 95118293049483)) (node (lf 9002857885867424645268) (lf 138549404860492) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510288983) (lf 1080959575597350958) (lf 6510288983) (lf 6510288983)) (node (lf 16712114419) (lf 1153052355618258952) (lf 16712114419) (lf 16712114419))) (node (node (lf 7896026205551422750854) (lf 98960543219728) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564851) (lf 864785690750451728) (lf 1564851) (lf 1564851)) (node (lf 1843297) (lf 9298276029010826690656) (lf 1843297) (lf 1843297)) (node (lf 136905775554745) (lf 7969876235535350530084) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 56628540203047) (lf 16913031292) (lf 56628540203047) (lf 56628540203047)) (node (lf 1581241) (lf 11677564974) (lf 1581241) (lf 1581241)) (node (lf 7986864231) (lf 140747555692566) (lf 7986864231) (lf 7986864231)) (node (lf 141304358904033) (lf 8560226107782356140102) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 11074183301) (lf 3359031) (lf 11074183301) (lf 11074183301)) (node (lf 1433773) (lf 878307492533633076) (lf 1433773) (lf 1433773)) (node (lf 62128917192721) (lf 9150395795362336374814) (lf 62128917192721) (lf 62128917192721)) (node (lf 17114718443) (lf 140751984877656) (lf 17114718443) (lf 17114718443))) (node (node (lf 96217938911367) (lf 3506545) (lf 96217938911367) (lf 96217938911367)) (node (lf 105015777091735) (lf 1144031961552699459) (lf 105015777091735) (lf 105015777091735)) (node (lf 778315) (lf 9150404814656219037748) (lf 778315) (lf 778315)) (node (lf 66528440377399) (lf 1153035863212032012) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 14832345229) (lf 136352529055760) (lf 14832345229) (lf 14832345229)) (node (lf 4094074909) (lf 1135012667535654928) (lf 4094074909) (lf 4094074909)) (node (lf 9445746397716005191888) (lf 1130517864806744072) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 9445854497302812360920) (lf 1153022670817132582) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1908903) (lf 1080971123422527516) (lf 1908903) (lf 1908903)) (node (lf 15503909063) (lf 105565330604086) (lf 15503909063) (lf 15503909063)) (node (lf 1908841) (lf 140754334023716) (lf 1908841) (lf 1908841)) (node (lf 9482770504547611443392) (lf 1153052360450097232) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 10134610055) (lf 3522881) (lf 10134610055) (lf 10134610055)) (node (lf 12148170899) (lf 1008913531129298998) (lf 12148170899) (lf 12148170899)) (node (lf 16443482309) (lf 9371954882630858309662) (lf 16443482309) (lf 16443482309)) (node (lf 17248952559) (lf 7305586267904576503816) (lf 17248952559) (lf 17248952559))) (node (node (lf 14161436819) (lf 3187075) (lf 14161436819) (lf 14161436819)) (node (lf 35737953558581) (lf 1144046255204073539) (lf 35737953558581) (lf 35737953558581)) (node (lf 1663131) (lf 8855401025763917086774) (lf 1663131) (lf 1663131)) (node (lf 140204444672183) (lf 1153029266276384782) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 15100797085) (lf 11678277678) (lf 15100797085) (lf 15100797085)) (node (lf 1564735) (lf 117658213859356) (lf 1564735) (lf 1564735)) (node (lf 1892515) (lf 140747891376140) (lf 1892515) (lf 1892515)) (node (lf 14020088513050675216444) (lf 1153030368606601272) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 7181017131) (lf 89620801486878) (lf 7181017131) (lf 7181017131)) (node (lf 5436383241) (lf 15033172044) (lf 5436383241) (lf 5436383241)) (node (lf 15906726091) (lf 1130522266074546232) (lf 15906726091) (lf 15906726091)) (lf 3178765)))) (node (node (node (node (lf 1335429) (lf 3440927) (lf 1335429) (lf 1335429)) (node (lf 15906218155) (lf 963864884029186092) (lf 15906218155) (lf 15906218155)) (node (lf 100344827939109294114897932) (lf 6420241642551826022428) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104127639725) (lf 1130534361507938372) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1155085) (lf 3490139) (lf 1155085) (lf 1155085)) (node (lf 134702322573477) (lf 1144019869408149568) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804250415255) (lf 9371954890327439704108) (lf 135804250415255) (lf 135804250415255)) (node (lf 9224480056519836713138) (lf 7969885227341442498568) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 100615985488019) (lf 1597456) (lf 100615985488019) (lf 100615985488019)) (node (lf 499755) (lf 17046683664) (lf 499755) (lf 499755)) (node (lf 6376054815) (lf 1117015860944044108) (lf 6376054815) (lf 6376054815)) (node (lf 66528440295513) (lf 1153030366324899862) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10773348923200854310916) (lf 15033172035) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 17114325151) (lf 100067101294636) (lf 17114325151) (lf 17114325151)) (node (lf 15638241445) (lf 140754333892628) (lf 15638241445) (lf 15638241445)) (node (lf 9445881521099734106334) (lf 9076689904751377694788) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 4630585349) (lf 3244331) (lf 4630585349) (lf 4630585349)) (node (lf 11142328850567594819598) (lf 864786796906020910) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1071978771065127054) (lf 1144000075715411996) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 69826572574767) (lf 1130522267685158992) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 94567463469188) (lf 3342697) (lf 94567463469188) (lf 94567463469188)) (node (lf 31339772698647) (lf 139646433067075) (lf 31339772698647) (lf 31339772698647)) (node (lf 1549304248956297302) (lf 9150548926545760272430) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 139104933028069) (lf 7674512144379207122956) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1302683) (lf 10939367440) (lf 1302683) (lf 1302683)) (node (lf 1466539) (lf 1144008871808172048) (lf 1466539) (lf 1466539)) (node (lf 1585320401457315920) (lf 698136016694919176) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 136905775456473) (lf 1153030367264423972) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12282355879) (lf 734173611149213724) (lf 12282355879) (lf 12282355879)) (node (lf 581699) (lf 136351119769646) (lf 581699) (lf 581699)) (node (lf 6912794663) (lf 828752501791981604) (lf 6912794663) (lf 6912794663)) (node (lf 141304224751841) (lf 9076770970644182138950) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 1006706695) (lf 3277113) (lf 1006706695) (lf 1006706695)) (node (lf 1974447) (lf 963869282075697204) (lf 1974447) (lf 1974447)) (node (lf 1990867) (lf 9150449838557864919070) (lf 1990867) (lf 1990867)) (node (lf 17114718383) (lf 1130537662458789992) (lf 17114718383) (lf 17114718383))) (node (node (lf 9346855575561) (lf 3277173) (lf 9346855575561) (lf 9346855575561)) (node (lf 135801968418983) (lf 1117015863829921888) (lf 135801968418983) (lf 135801968418983)) (node (lf 104576584825608356753915930) (lf 1135006070465986612) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 69826975260759) (lf 1153040261258608652) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 10551960965571011592206) (lf 139648916504592) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8389107741) (lf 138546787221520) (lf 8389107741) (lf 8389107741)) (node (lf 942183) (lf 1130533257969762312) (lf 942183) (lf 942183)) (node (lf 9445854497302006923448) (lf 7674737338654227218470) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1515685) (lf 1144003926019784732) (lf 1515685) (lf 1515685)) (node (lf 5436399685) (lf 131953610063926) (lf 5436399685) (lf 5436399685)) (node (lf 8121032805) (lf 1130512369261789222) (lf 8121032805) (lf 8121032805)) (node (lf 3293443) (lf 1153055660595642472) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355901063) (lf 3244363) (lf 13355901063) (lf 13355901063)) (node (lf 8929043885775664726162) (lf 1135007172595253302) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 990910679371776148) (lf 6715398563727063498796) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 17248952557) (lf 7674584199774221926408) (lf 17248952557) (lf 17248952557))) (node (node (lf 29139004465157) (lf 3416479) (lf 29139004465157) (lf 29139004465157)) (node (lf 1405158271937331252) (lf 1144052854756982908) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 8389402717) (lf 9150593966940080570422) (lf 8389402717) (lf 8389402717)) (node (lf 140204310421719) (lf 1153052356020912142) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 15033680028) (lf 12080144436) (lf 15033680028) (lf 15033680028)) (node (lf 8523358271) (lf 138548935098396) (lf 8523358271) (lf 8523358271)) (node (lf 1990851) (lf 1130531059349127182) (lf 1990851) (lf 1990851)) (node (lf 141304224653501) (lf 8781587028970692018232) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 11611234443) (lf 1008893184392585246) (lf 11611234443) (lf 11611234443)) (node (lf 7047159889) (lf 17046683724) (lf 7047159889) (lf 7047159889)) (node (lf 9224444023324234301610) (lf 1098979474550980664) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3408145)))) (node (node (node (node (lf 1335431) (lf 3178789) (lf 1335431) (lf 1335431)) (node (lf 12684992653) (lf 1080958479508570156) (lf 12684992653) (lf 12684992653)) (node (lf 14027382927) (lf 8264916049926136627228) (lf 14027382927) (lf 14027382927)) (node (lf 139104127590573) (lf 140754334285892) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 42333143932939) (lf 3408225) (lf 42333143932939) (lf 42333143932939)) (node (lf 134702591025301) (lf 123151745384515) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804116066455) (lf 8264952088618760306734) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727597867061) (lf 7969930263337716285448) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 118208171532423) (lf 89620801110032) (lf 118208171532423) (lf 118208171532423)) (node (lf 516123) (lf 1144000075715018768) (lf 516123) (lf 516123)) (node (lf 17114603743) (lf 8855446079352376918102) (lf 17114603743) (lf 17114603743)) (node (lf 66528306077753) (lf 6789149506826970382372) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12148056197) (lf 16107044931) (lf 12148056197) (lf 12148056197)) (node (lf 1441187619047702584) (lf 123156845821996) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443547845) (lf 1130504671606538262) (lf 16443547845) (lf 16443547845)) (node (lf 9408965512754617893054) (lf 1153035866970128452) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4630683653) (lf 3506477) (lf 4630683653) (lf 4630683653)) (node (lf 12819226791) (lf 1008901984982138926) (lf 12819226791) (lf 12819226791)) (node (lf 7583965261) (lf 9372080982320913285148) (lf 7583965261) (lf 7583965261)) (node (lf 13503521126143666995246) (lf 140751448268880) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 17043571204107) (lf 3285391) (lf 17043571204107) (lf 17043571204107)) (node (lf 65424633258023) (lf 1080981565829988419) (lf 65424633258023) (lf 65424633258023)) (node (lf 16711950553) (lf 9150593962542034059310) (lf 16711950553) (lf 16711950553)) (node (lf 136905641205941) (lf 1153011673955860492) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10478020865789331144716) (lf 117653516083216) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 2056347) (lf 1144009971319816208) (lf 2056347) (lf 2056347)) (node (lf 17248821471) (lf 1130493675550572552) (lf 17248821471) (lf 17248821471)) (node (lf 141303956283609) (lf 8781587017975575740452) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 15503515783) (lf 878300893853155356) (lf 15503515783) (lf 15503515783)) (node (lf 1630403) (lf 105565196386356) (lf 1630403) (lf 1630403)) (node (lf 15638257831) (lf 936838892849070116) (lf 15638257831) (lf 15638257831)) (node (lf 141304224555201) (lf 8560262142076933308496) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 2617368583) (lf 3506491) (lf 2617368583) (lf 2617368583)) (node (lf 16174817453) (lf 1080971125033140276) (lf 16174817453) (lf 16174817453)) (node (lf 16443449555) (lf 1144001175227039774) (lf 16443449555) (lf 16443449555)) (node (lf 62129856946257) (lf 1130537662861443182) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1224988445433233416) (lf 3277175) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 135801968320663) (lf 1144037461594194016) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056413) (lf 9298167918430513791028) (lf 2056413) (lf 2056413)) (node (lf 113039213253971786519593046) (lf 9076870017950147264524) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 10671546511) (lf 10469531676) (lf 10671546511) (lf 10671546511)) (node (lf 16980123837) (lf 1144052852273938448) (lf 16980123837) (lf 16980123837)) (node (lf 1892581) (lf 140746615382024) (lf 1892581) (lf 1892581)) (node (lf 1007731) (lf 1153040263003439142) (lf 1007731) (lf 1007731))) (node (node (lf 1515657) (lf 878296495940796446) (lf 1515657) (lf 1515657)) (node (lf 5973352519) (lf 12885524544) (lf 5973352519) (lf 5973352519)) (node (lf 16175145191) (lf 1130534359494672422) (lf 16175145191) (lf 16175145191)) (lf 3449251))) (node (node (node (lf 1140924423) (lf 3490125) (lf 1140924423) (lf 1140924423)) (node (lf 29140480991253) (lf 963875884313002048) (lf 29140480991253) (lf 29140480991253)) (node (lf 1098999269854576788) (lf 9371729710346070769708) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 16175145169) (lf 1153012773199069192) (lf 16175145169) (lf 16175145169))) (node (node (lf 12147925139) (lf 3539325) (lf 12147925139) (lf 12147925139)) (node (lf 106115288719541) (lf 10603446288) (lf 106115288719541) (lf 106115288719541)) (node (lf 8389369885) (lf 9298276005921082507318) (lf 8389369885) (lf 8389369885)) (node (lf 140204310192311) (lf 1153022669609173012) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 15033958556) (lf 13087719478) (lf 15033958556) (lf 15033958556)) (node (lf 4228243487) (lf 98966650126366) (lf 4228243487) (lf 4228243487)) (node (lf 7315726437) (lf 698140415546802196) (lf 7315726437) (lf 7315726437)) (node (lf 9445872513900345131196) (lf 1153040264211398712) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8633859947400709554314) (lf 1116982328389730334) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12101532535098593296452) (lf 138552827412566) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 68726792478765) (lf 140749836845083) (lf 68726792478765) (lf 68726792478765)) (lf 3195157)))) (node (node (node (node (lf 1597579) (lf 3309861) (lf 1597579) (lf 1597579)) (node (lf 1433647) (lf 1135001675037114412) (lf 1433647) (lf 1433647)) (node (lf 13624729743) (lf 9371720694350722990108) (lf 13624729743) (lf 13624729743)) (node (lf 1135039063399415980) (lf 1130522267014070342) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 42333143965709) (lf 3514795) (lf 42333143965709) (lf 42333143965709)) (node (lf 9002857885867424759972) (lf 131954482479180) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076770979996205891734) (lf 8264961095818015064110) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13724936103172250681396) (lf 8707836055084459556872) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 963857191810515078) (lf 94562496643088) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1564861) (lf 1116979577059786768) (lf 1564861) (lf 1564861)) (node (lf 14967038111) (lf 9298239994716249522262) (lf 14967038111) (lf 14967038111)) (node (lf 13872496543862660726840) (lf 9076626836764408348708) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 125906229502117) (lf 16644595832) (lf 125906229502117) (lf 125906229502117)) (node (lf 175926223011896) (lf 139649520484396) (lf 175926223011896) (lf 175926223011896)) (node (lf 7449944167) (lf 1130534358420930582) (lf 7449944167) (lf 7449944167)) (node (lf 141304359002305) (lf 1153040265016705092) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 13221568645) (lf 3457327) (lf 13221568645) (lf 13221568645)) (node (lf 16040452239) (lf 1144009973803499566) (lf 16040452239) (lf 16040452239)) (node (lf 62127843418129) (lf 6715398556030482104350) (lf 62127843418129) (lf 62127843418129)) (node (lf 140203907735783) (lf 1130534362850115672) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 9961448981879698046982) (lf 3408241) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 93696104730989123407855654) (lf 1135024764781297750) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 761931) (lf 9298276001523035996206) (lf 761931) (lf 761931)) (node (lf 16980549813) (lf 8560181039900245147660) (lf 16980549813) (lf 16980549813))) (node (node (lf 85837127663780156267462668) (lf 131948912074768) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362575917) (lf 1116992771199516688) (lf 4362575917) (lf 4362575917)) (node (lf 141302345441489) (lf 1130511267736879112) (lf 141302345441489) (lf 141302345441489)) (node (lf 141303956185305) (lf 1153040262869221412) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1368229) (lf 107212853313564) (lf 1368229) (lf 1368229)) (node (lf 15369543813) (lf 131953475846196) (lf 15369543813) (lf 15369543813)) (node (lf 16577781959) (lf 1130534359360454692) (lf 16577781959) (lf 16577781959)) (node (lf 9482770506747171700960) (lf 9003056057440805912656) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 9597689991) (lf 3408193) (lf 9597689991) (lf 9597689991)) (node (lf 3691421747) (lf 864791194952532022) (lf 3691421747) (lf 3691421747)) (node (lf 16443482329) (lf 9371909846634584522782) (lf 16443482329) (lf 16443482329)) (node (lf 1657386792527921232) (lf 140754334695542) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1543675923) (lf 3424633) (lf 1543675923) (lf 1543675923)) (node (lf 9076626847213796245654) (lf 1135039058432458864) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056415) (lf 1008906378532192310) (lf 2056415) (lf 2056415)) (node (lf 136905775538391) (lf 7674584203072756809742) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 14966579343) (lf 13087522846) (lf 14966579343) (lf 14966579343)) (node (lf 12684992669) (lf 98966515908636) (lf 12684992669) (lf 12684992669)) (node (lf 1876131) (lf 698136016963354636) (lf 1876131) (lf 1876131)) (node (lf 2056427) (lf 7969876246530466807864) (lf 2056427) (lf 2056427))) (node (node (lf 1044936279761125512) (lf 819744752982736926) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 5973270537) (lf 136352327729216) (lf 5973270537) (lf 5973270537)) (node (lf 16712081641) (lf 140754334040102) (lf 16712081641) (lf 16712081641)) (lf 3383707))) (node (node (node (lf 2885804043) (lf 3424599) (lf 2885804043) (lf 2885804043)) (node (lf 64325255864357) (lf 1080969474624847936) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426915254295) (lf 9297969755648862617644) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986913395) (lf 7305793433487435923464) (lf 7986913395) (lf 7986913395))) (node (node (lf 810733704834072708) (lf 3441023) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 136902151184567) (lf 12214255632) (lf 136902151184567) (lf 136902151184567)) (node (lf 2072797) (lf 8855446067257749012544) (lf 2072797) (lf 2072797)) (node (lf 9372063017957968232630) (lf 1153055654958497812) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 352291) (lf 622627) (lf 352291) (lf 352291)) (node (lf 12953575599) (lf 117658348077086) (lf 12953575599) (lf 12953575599)) (node (lf 7852630117) (lf 1130494775867523092) (lf 7852630117) (lf 7852630117)) (node (lf 2089087) (lf 9076897063737167347768) (lf 2089087) (lf 2089087))) (node (node (lf 59926403915789) (lf 1144003926154002462) (lf 59926403915789) (lf 59926403915789)) (node (lf 1663115) (lf 138553498501216) (lf 1663115) (lf 1663115)) (node (lf 68727060930605) (lf 1130512371275055172) (lf 68727060930605) (lf 68727060930605)) (lf 3293463))))) (node (node (node (node (node (lf 1106053) (lf 3522845) (lf 1106053) (lf 1106053)) (node (lf 11068532865973856010252) (lf 94568939356204) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 100344237589254090412032012) (lf 138555109113976) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 110016382146554406048989228) (lf 1130522266879852612) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 11476787339) (lf 3391835) (lf 11476787339) (lf 11476787339)) (node (lf 101716973740181) (lf 1135012670153392192) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804250415315) (lf 8855446056262632734764) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577880275) (lf 9076680864566774104072) (lf 16577880275) (lf 16577880275))) (node (node (lf 47832447049751) (lf 286736) (lf 47832447049751) (lf 47832447049751)) (node (lf 1116998273120780468) (lf 16107044880) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 8523620447) (lf 1117010363385823308) (lf 8523620447) (lf 8523620447)) (node (lf 66528440393833) (lf 1153022669743390742) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1466531) (lf 14362001475) (lf 1466531) (lf 1466531)) (node (lf 17114325175) (lf 139648580960286) (lf 17114325175) (lf 17114325175)) (node (lf 15906709733) (lf 1130534358286712852) (lf 15906709733) (lf 15906709733)) (node (lf 141304358953199) (lf 8560181070686570725444) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 872488965) (lf 3260711) (lf 872488965) (lf 872488965)) (node (lf 11142328850567594852390) (lf 810743594935025710) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 999913480043151502) (lf 9297978754052024352796) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 62129856929839) (lf 140750777180230) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 95118293049477) (lf 3342691) (lf 95118293049477) (lf 95118293049477)) (node (lf 1499191) (lf 138546787221571) (lf 1499191) (lf 1499191)) (node (lf 66526963769431) (lf 1135002771931103278) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905641320629) (lf 1153055654153191432) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 237595) (lf 100066497314832) (lf 237595) (lf 237595)) (node (lf 1564843) (lf 94563100622864) (lf 1564843) (lf 1564843)) (node (lf 12986944728738600517712) (lf 9372063005305799114848) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141303956300009) (lf 1153029267752779812) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 10847144912193109418018) (lf 17046986878) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 17248559289) (lf 117659421818926) (lf 17248559289) (lf 17248559289)) (node (lf 7449927719) (lf 140754333909014) (lf 7449927719) (lf 7449927719)) (node (lf 141304358904001) (lf 1153035867104346182) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 13221666949) (lf 3424567) (lf 13221666949) (lf 13221666949)) (node (lf 12953444525) (lf 98966985867316) (lf 12953444525) (lf 12953444525)) (node (lf 16175079633) (lf 8264961087021922041886) (lf 16175079633) (lf 16175079633)) (node (lf 16040943791) (lf 140754334449752) (lf 16040943791) (lf 16040943791))) (node (node (lf 10671480967) (lf 3539313) (lf 10671480967) (lf 10671480967)) (node (lf 135802505339063) (lf 1080987066810892384) (lf 135802505339063) (lf 135802505339063)) (node (lf 1007711) (lf 9371810779537410097204) (lf 1007711) (lf 1007711)) (node (lf 69827109511255) (lf 8560262104693537964044) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 8117414155484147122316) (lf 138549404860432) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8389107765) (lf 1144019866924613648) (lf 8389107765) (lf 8389107765)) (node (lf 843877) (lf 972862740790706184) (lf 843877) (lf 843877)) (node (lf 9445854497302812360888) (lf 7305793449980110340134) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12416508041) (lf 1134996726765027356) (lf 12416508041) (lf 12416508041)) (node (lf 14430036103) (lf 12214435894) (lf 14430036103) (lf 14430036103)) (node (lf 66528037642343) (lf 828753601303609382) (lf 66528037642343) (lf 66528037642343)) (node (lf 9482761497348356702400) (lf 1153055658985029712) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 11208351879) (lf 3547567) (lf 11208351879) (lf 11208351879)) (node (lf 16308936883) (lf 1080963977066709046) (lf 16308936883) (lf 16308936883)) (node (lf 14832672917) (lf 9150666011339979096094) (lf 14832672917) (lf 14832672917)) (node (lf 16175194321) (lf 1153003977105915912) (lf 16175194321) (lf 16175194321))) (node (node (lf 7748434236364146507923) (lf 3219847) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279136309) (lf 1144046259834699888) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956932425629850) (lf 9298122883533751631926) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905775440087) (lf 1153040261392826382) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 15101075615) (lf 11677491246) (lf 15101075615) (lf 15101075615)) (node (lf 4362592311) (lf 123155772080156) (lf 4362592311) (lf 4362592311)) (node (lf 1990891) (lf 140754333827084) (lf 1990891) (lf 1990891)) (node (lf 14020088513050138345532) (lf 7969930289725995352120) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 7181033515) (lf 86866519416862) (lf 7181033515) (lf 7181033515)) (node (lf 7047159877) (lf 16107044940) (lf 7047159877) (lf 7047159877)) (node (lf 15906726059) (lf 1130531062167699512) (lf 15906726059) (lf 15906726059)) (lf 3211535)))) (node (node (node (node (lf 1597573) (lf 3473695) (lf 1597573) (lf 1597573)) (node (lf 95119232770189) (lf 1008900885470511148) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027415751) (lf 6641602571436743295004) (lf 14027415751) (lf 14027415751)) (node (lf 139104396091621) (lf 1130538759554515012) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 15944059559947) (lf 3539291) (lf 15944059559947) (lf 15944059559947)) (node (lf 134702322573461) (lf 117658683621452) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804116164807) (lf 9298276000423524368428) (lf 135804116164807) (lf 135804116164807)) (node (lf 2007157) (lf 8560181037701221892104) (lf 2007157) (lf 2007157))) (node (node (lf 118208171532435) (lf 89620666875920) (lf 118208171532435) (lf 118208171532435)) (node (lf 499739) (lf 783712100156669968) (lf 499739) (lf 499739)) (node (lf 8523603999) (lf 1135030259721961548) (lf 8523603999) (lf 8523603999)) (node (lf 66528440295481) (lf 1153035863883120662) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10773348927598900822020) (lf 15033983072) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 9371810785588483047582) (lf 105564659515436) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 16443613413) (lf 738675561106538518) (lf 16443613413) (lf 16443613413)) (node (lf 9445881521099734106302) (lf 1153030369411907652) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1409392645) (lf 3375405) (lf 1409392645) (lf 1409392645)) (node (lf 11745452199) (lf 95668450983982) (lf 11745452199) (lf 11745452199)) (node (lf 1071978770662473870) (lf 9150548916650155622428) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 69826438324271) (lf 1130531063778312272) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 94568470126730) (lf 3244397) (lf 94568470126730) (lf 94568470126730)) (node (lf 65424767508519) (lf 139651063988300) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101272279) (lf 9298122879135705120814) (lf 15101272279) (lf 15101272279)) (node (lf 16980582645) (lf 8707529812508821061644) (lf 16980582645) (lf 16980582645))) (node (node (lf 1269907) (lf 5100822544) (lf 1269907) (lf 1269907)) (node (lf 2056371) (lf 95662612267024) (lf 2056371) (lf 2056371)) (node (lf 1585320401323098192) (lf 1130481580922486792) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 136905775456441) (lf 7969930278730879074340) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 15503581351) (lf 774708756574732316) (lf 15503581351) (lf 15503581351)) (node (lf 614467) (lf 138550143057966) (lf 614467) (lf 614467)) (node (lf 16040927463) (lf 1130504672546062372) (lf 16040927463) (lf 16040927463)) (node (lf 141304224751809) (lf 1153040265150922822) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1543577607) (lf 3359035) (lf 1543577607) (lf 1543577607)) (node (lf 16174817455) (lf 1008905283517022260) (lf 16174817455) (lf 16174817455)) (node (lf 1728659) (lf 963857187447865374) (lf 1728659) (lf 1728659)) (node (lf 9372026984762366017710) (lf 1130538761970434152) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 44531361898509) (lf 3342709) (lf 44531361898509) (lf 44531361898509)) (node (lf 135801968418967) (lf 1117015865977405536) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827037) (lf 8265105214304626065460) (lf 1827037) (lf 1827037)) (node (lf 69826975260727) (lf 9003056020057410568204) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 10551960982613777399830) (lf 139646432993296) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953559221) (lf 1117024657037197328) (lf 12953559221) (lf 12953559221)) (node (lf 843843) (lf 1130534357481406472) (lf 843843) (lf 843843)) (node (lf 9445854496202495295672) (lf 7969885243834116915238) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1351817) (lf 1144000075715338268) (lf 1351817) (lf 1351817)) (node (lf 5973270597) (lf 136351656640566) (lf 5973270597) (lf 5973270597)) (node (lf 8121098345) (lf 1130522264866586662) (lf 8121098345) (lf 8121098345)) (lf 3326211))) (node (node (node (lf 13356032135) (lf 3375437) (lf 13356032135) (lf 13356032135)) (node (lf 1482805) (lf 1144014371850010678) (lf 1482805) (lf 1482805)) (node (lf 1098999269854691476) (lf 8264925065921484406828) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 16175177937) (lf 1153011673687425032) (lf 16175177937) (lf 16175177937))) (node (node (lf 1243022085866012676) (lf 3441021) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 11511308769138242404404) (lf 1144052852273938499) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 6510321693) (lf 9298167919530025418806) (lf 6510321693) (lf 6510321693)) (node (lf 140204310421687) (lf 1153055654555844622) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 123158188507292) (lf 13087703092) (lf 123158188507292) (lf 123158188507292)) (node (lf 4228309039) (lf 139648446742556) (lf 4228309039) (lf 4228309039)) (node (lf 1990819) (lf 1130533258372415502) (lf 1990819) (lf 1990819)) (node (lf 139104664527069) (lf 9002947957855609290808) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 15772000427) (lf 1080953531370700830) (lf 15772000427) (lf 15772000427)) (node (lf 5973352457) (lf 123159664394326) (lf 5973352457) (lf 5973352457)) (node (lf 1941613) (lf 1130537659237564472) (lf 1941613) (lf 1941613)) (lf 3457297)))) (node (node (node (node (lf 1597575) (lf 3195173) (lf 1597575) (lf 1597575)) (node (lf 15906218125) (lf 1080958476085649452) (lf 15906218125) (lf 15906218125)) (node (lf 16040845521) (lf 8855211860285916020764) (lf 16040845521) (lf 16040845521)) (node (lf 1135039063399416036) (lf 936857584546742342) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 15944059559941) (lf 3440993) (lf 15944059559941) (lf 15944059559941)) (node (lf 103915996881045) (lf 123158389325900) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798002144061571270) (lf 7084369475098456277038) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528306044981) (lf 8560226073697495678984) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 118209782210711) (lf 86865915133968) (lf 118209782210711) (lf 118209782210711)) (node (lf 1007679) (lf 783713199668314128) (lf 1007679) (lf 1007679)) (node (lf 15101321375) (lf 9150593984532266614870) (lf 15101321375) (lf 15101321375)) (node (lf 66528305946681) (lf 7674593222366639472676) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 15369412773) (lf 16107724912) (lf 15369412773) (lf 15369412773)) (node (lf 1441187619047702584) (lf 131952938975276) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443547813) (lf 1130512368188047382) (lf 16443547813) (lf 16443547813)) (node (lf 141304359002361) (lf 8560262135479863541828) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 4630814725) (lf 3522861) (lf 4630814725) (lf 4630814725)) (node (lf 11745419407) (lf 1080959579020197934) (lf 11745419407) (lf 11745419407)) (node (lf 5436448785) (lf 6420241643651337650206) (lf 5436448785) (lf 5436448785)) (node (lf 13503584176538450182190) (lf 140754334384208) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 17043571204103) (lf 3309935) (lf 17043571204103) (lf 17043571204103)) (node (lf 65424633258007) (lf 1080981571400237142) (lf 65424633258007) (lf 65424633258007)) (node (lf 136354476007638) (lf 9298167915131978907694) (lf 136354476007638) (lf 136354476007638)) (node (lf 16712114357) (lf 6789149493632830849036) (lf 16712114357) (lf 16712114357))) (node (node (lf 10478164980977407000588) (lf 117660831105040) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 9224227824150015983770) (lf 864790088797028368) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101305049) (lf 1130494775062216712) (lf 15101305049) (lf 15101305049)) (node (lf 141303956283577) (lf 9002947946860493013028) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 100617059360903) (lf 864780749122306076) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663171) (lf 12080218164) (lf 1663171) (lf 1663171)) (node (lf 16577847527) (lf 1130517866685792292) (lf 16577847527) (lf 16577847527)) (node (lf 141303956250849) (lf 8781623070961850581072) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 2617434119) (lf 3522875) (lf 2617434119) (lf 2617434119)) (node (lf 1974465) (lf 1116991674574110772) (lf 1974465) (lf 1974465)) (node (lf 16443400389) (lf 8265105202209998159902) (lf 16443400389) (lf 16443400389)) (node (lf 62129722695761) (lf 140754334629998) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1225023080250851340) (lf 3309943) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 7010591510958326464662) (lf 1144037459110920259) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810587) (lf 9371954894725486215220) (lf 1810587) (lf 1810587)) (node (lf 113039213253971786519593014) (lf 1153052355886694412) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 12819095703) (lf 13087506460) (lf 12819095703) (lf 12819095703)) (node (lf 12685058221) (lf 86871887822876) (lf 12685058221) (lf 12685058221)) (node (lf 1925349) (lf 140747891343368) (lf 1925349) (lf 1925349)) (node (lf 2072827) (lf 1153055656166457382) (lf 2072827) (lf 2072827))) (node (node (lf 1908921) (lf 783713201077731358) (lf 1908921) (lf 1908921)) (node (lf 7047094343) (lf 117660629778496) (lf 7047094343) (lf 7047094343)) (node (lf 16712016103) (lf 1130537658029604902) (lf 16712016103) (lf 16712016103)) (lf 3482023))) (node (node (node (lf 1188959098322862084) (lf 3539277) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 64324987412517) (lf 963875879145463872) (lf 64324987412517) (lf 64324987412517)) (node (lf 1761367) (lf 810742496027377708) (lf 1761367) (lf 1761367)) (node (lf 17248952529) (lf 7231952413996934955016) (lf 17248952529) (lf 17248952529))) (node (node (lf 99516339626117) (lf 3359103) (lf 99516339626117) (lf 99516339626117)) (node (lf 12416639157) (lf 11543085072) (lf 12416639157) (lf 12416639157)) (node (lf 1843421) (lf 1008911876090331200) (lf 1843421) (lf 1843421)) (node (lf 135805189939383) (lf 7969876226739257507860) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1335331) (lf 12886237248) (lf 1335331) (lf 1335331)) (node (lf 8523341871) (lf 100066161770526) (lf 8523341871) (lf 8523341871)) (node (lf 7852597349) (lf 1130485979774369812) (lf 7852597349) (lf 7852597349)) (node (lf 9445872513900345000124) (lf 1153049060304551992) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1417261) (lf 1134996726899245086) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 139652339056726) (lf 1663051) (lf 1663051)) (node (lf 68727060930661) (lf 140749837656120) (lf 68727060930661) (lf 68727060930661)) (lf 3277077)))) (node (node (node (node (lf 1335443) (lf 3326245) (lf 1335443) (lf 1335443)) (node (lf 25841409253391) (lf 1135014320024813612) (lf 25841409253391) (lf 25841409253391)) (node (lf 16040681615) (lf 7895990175650529263644) (lf 16040681615) (lf 16040681615)) (node (lf 1135037413930598572) (lf 1130531063107223622) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 42334217707533) (lf 3539297) (lf 42334217707533) (lf 42334217707533)) (node (lf 9002857885867424759956) (lf 136350381572172) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798002144061472918) (lf 9150404811357684154414) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13724918087124272316468) (lf 1153040260990173192) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 963870386419851410) (lf 95668450738192) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1548467) (lf 1134993975837704208) (lf 1548467) (lf 1548467)) (node (lf 2089183) (lf 9150666047623862812768) (lf 2089183) (lf 2089183)) (node (lf 141303956300021) (lf 1153022670682914852) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 8412526040113556504708) (lf 16912449571) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1581247) (lf 98967723868206) (lf 1581247) (lf 1581247)) (node (lf 7986815079) (lf 1130537656955863062) (lf 7986815079) (lf 7986815079)) (node (lf 141304358969585) (lf 1153049061109858372) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 10000375941) (lf 3506479) (lf 10000375941) (lf 10000375941)) (node (lf 131403384971407) (lf 819754099167117364) (lf 131403384971407) (lf 131403384971407)) (node (lf 7584096337) (lf 7895990176750040891422) (lf 7584096337) (lf 7584096337)) (node (lf 16175194343) (lf 1130537661385048152) (lf 16175194343) (lf 16175194343))) (node (node (lf 96217938911371) (lf 3441009) (lf 96217938911371) (lf 96217938911371)) (node (lf 93696104730989123407855638) (lf 1135024762163740739) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1007709) (lf 9372080992216517935150) (lf 1007709) (lf 1007709)) (node (lf 16443547829) (lf 1153030365653811212) (lf 16443547829) (lf 16443547829))) (node (node (lf 10537312397) (lf 131954482479120) (lf 10537312397) (lf 10537312397)) (node (lf 4362575901) (lf 1135007169977434128) (lf 4362575901) (lf 4362575901)) (node (lf 15101272273) (lf 891797947497889800) (lf 15101272273) (lf 15101272273)) (node (lf 141303956185273) (lf 1153055656032239652) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 15637733541) (lf 1008895937198424092) (lf 15637733541) (lf 15637733541)) (node (lf 125357547602052) (lf 136351522422836) (lf 125357547602052) (lf 125357547602052)) (node (lf 16577781927) (lf 1130537657895387172) (lf 16577781927) (lf 16577781927)) (node (lf 9482770506747171700928) (lf 1153049061915164752) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 10134560903) (lf 3440961) (lf 10134560903) (lf 10134560903)) (node (lf 7717953587) (lf 100066497495094) (lf 7717953587) (lf 7717953587)) (node (lf 16443449541) (lf 8855446048566051340318) (lf 16443449541) (lf 16443449541)) (node (lf 141303419363565) (lf 1152998479547695112) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10134659219) (lf 3449251) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 1135039055815114819) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728715) (lf 1080963973643862070) (lf 1728715) (lf 1728715)) (node (lf 136905775538359) (lf 1153011674090078222) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 105014031999119) (lf 11544059948) (lf 105014031999119) (lf 105014031999119)) (node (lf 16980091053) (lf 100066027552796) (lf 16980091053) (lf 16980091053)) (node (lf 1925351) (lf 936833944040112140) (lf 1925351) (lf 1925351)) (node (lf 2072701) (lf 1153029269094957112) (lf 2072701) (lf 2072701))) (node (node (lf 1400875) (lf 819741998096760862) (lf 1400875) (lf 1400875)) (node (lf 7047012361) (lf 138551351017536) (lf 7047012361) (lf 7047012361)) (node (lf 1117024664621465828) (lf 1130511270958104632) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3178761))) (node (node (node (lf 5033287691) (lf 3490135) (lf 5033287691) (lf 5033287691)) (node (lf 64325255864341) (lf 1080969471201927232) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426781003799) (lf 8264961094718503436332) (lf 65426781003799) (lf 65426781003799)) (node (lf 111830139851395719213236274) (lf 7674728314962298044424) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1237015) (lf 3473791) (lf 1237015) (lf 1237015)) (node (lf 16711622839) (lf 12885426192) (lf 16711622839) (lf 16711622839)) (node (lf 1810589) (lf 9298167925027583557696) (lf 1810589) (lf 1810589)) (node (lf 9150697582724241866934) (lf 7674584207470803320854) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 417827) (lf 1335372) (lf 417827) (lf 417827)) (node (lf 12953575583) (lf 123155906297886) (lf 12953575583) (lf 12953575583)) (node (lf 7315693605) (lf 828747553519894548) (lf 7315693605) (lf 7315693605)) (node (lf 14093884496544902529086) (lf 1153055657374416952) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 11068316684945203691532) (lf 783720904101576748) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 44535388872717) (lf 139653010145376) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129722466349) (lf 936856485035114564) (lf 62129722466349) (lf 62129722466349)) (lf 3375389))))))
set_option maxRecDepth 524288 in
private def p30737 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x421a468c8e511a1439e39e8f3aa1cb3cdc79184691de1438e3398f3aa1c30ea40b950df8e663cea86ec17b00a2424e2d59092a1b7178c30d50d9892a3bfa86bc1f3066d434e0bd85ad0355127e24f8f34a19f00b40148ef1219b11847914f4d8e4e3cea030d0cf1e664334736806300be018479483db1e5e117c79b90d303aa3d3478b8eff1e523c6c15690bb1056216445688d90ba219443298f351e7615041d490d70e523ce4240867d0db1435e3e284b70a361e1c86ac44b0941434e38a81d51e35433686783df07e63ca4797806f00da3c5c77f845f1e6e11847788215219a1c143838f391e761224868c541096d433678d88659e5e43347978f1b074a2f7479d839b0a8221945fd8867113e14b210ac2ad0e2a09fc84190ba841708541058336a197432c25b50cfa19e39b41f58f22a19f3c8c03183d11e5143363a08f3aa197150479d50c98ace193a863c27f01dd127e3c38f3a893b127426c849ea18b112c24d50c3857242ea3f1c8910fc50b7e2de806307950b7616e832505bd430601c90a0a10b05e484250bb82f642ea85fc121001601e285ec8d30fd142ee2d18057035542e634087250dfd0a960bd80dd055a06ac0858827116a1fea150c2a5063e0a8285bc1290ea6141c1bc87811fbe053a85ac51f0c821e3281dc38b207542ce1a0833b067a31f2091c4d5099e0e1c3c8411f8246004c08f46218dca1e3a30ec0df01f9155e31085570c3942c6191831d0f361e4a857c75109e2027c83a8605040a42b64788833918620ca855c42d084a0224065483790ce20da854c1e10455429e2cc819e88b3116427350a58d021b027dec5950d810b1e16382c3066d3dbe2ff843d013e3b027b3c38305ad3b3e7b38f6f1d9e3ed27dcc5550aae193a7b7cf671ed13b3e38b8fbc9d970b945ec4c29813e30a2763cecf1d961c547634ecf8e321c5c7674f4d8b42168c7a6418d82f200c40fe818c9ecf3dbc7dc87151ecd3dbe38c87131edd428e07d829e8103020406550a1810202b284fc7590eae1f02380d01b066e1a2413646fd8dfa1584380509d830606ee2df81baa13710f42fd8fc0a133240c42bc31b10ce215a47ec2bf11fa211e46f8846a12f1bec37c82d509311136226868c9197239c4655095830a07b40115093855e06aa3c4c0150ae108ee11d87890c9d424640d88cd916a2332847c3f107ae35027f5cdef04f63622477c7511fd523ae32680cb084d1a1e2b8875b0d0e139a1cac36907291f4e47587d3112a14a246ec8ef0e361f563ea88dca11b05e40c647638ea21d8a845c05f00f11d863a88760a1131d441a387628d071d6c3415087841a0cda341c68309cd421613d857b0066063a841c2f11042239442450818d7a1dda058c523071a1e4a057c0af001202c283fc43b01ad41f68358528a0f71d6428d86f50f2141e61b49058a0ef1ae43548570a0eb0d2c3028766a0e70d04276850520e314ac835c3990ef3226c44e8862897b1d641c085150f521e442db835509f21de42f18490881b14548354409881212f4206506f8eae13f4357877aa0db13c42fd8feaa0d71d643d4906987021e4a833c3fb0eba147c3228793064e17b2248c7570eee1de4340858f0ae1021600c80850242124427350658a561e0c831cfdd112541861c58794a0bf0ed4817478f870e1e3a82ec4890795119622b846509cd416e13182d8a0ab055482a80caa0b30d041cc5057902e212a82ac01902391e563ac8794909b22d44265053902e22aa828c59900920efa827c15502360064065481791ce205a817c48b0795207e07083368fa31f4440f41318a721122045c131011508d611a822f066d305e04e809f182d220e45a8882901340bc4045043a08620223eec8090fba224c295504d8eb206ec2dd85bf0f29412e0c181baa093038c08d504781be046a822cb7902ca2d82821c8f91125410607c80f3004540fe0b3816916ad40f6818852aa0771d6428f864d0f2540e60b18b5aa06f060c2e081ba8fef22d43fb48af91a622ba81ac7570ef121e644988f910f140ce4008894906323b441850319fce2252817c8f911d121fe44e887ea05b1f5443e502b970e40a65f0816316dd1e3e3ac878ea04f1a541a38764a04b178c30c48f791ee1962421c84311be23ba811c5890d8215842ef50219fa623ca47bc8f711f222ea460c6590faf1f5c460500d8692403280fcfdd11d140661a29018a03b0b841968242a03706140c383369ffb1d447fe50198ea213d434a87649fff0d9c7ff50178fae1fbc06b501590ba20064768800a027400c1ca47f190c6035c3ecc7d90fe121064768840a0230edc1dc84e69fd33fa432e500f8bfa0812806c4f50bfa1d9a805c263201307ac1ab8336a00f049c27a8138a00b1d441758695072a1d8c801cfe710b9400618c82be9fff097415f4ffd89ea1d927fdc8151ff323944104ff79fb20e6a7fac9031fe70e543edc7db10c920f6461883c9fe308ac45d883991f220e27f7c44b08dd3fb60ca81dc9fd719643b38fe9917a3f9e47688ea9fcb04a41b5839902a23f8e42d8fe191f220227efc901102322744084fdd91f223da7edc3991fb323dc47c885a9faf0da47eac33f024e0e6404d886302763f4e3ec88049fa3049c04d813b073b035c40088ed0fd90e6e1ce8309073514be094850906d6053a296c52f097214b27e7c3fb0849) (ReplayFast.packedGroup 6 0xf4830874b11b2037c01183fd08b10b7e16f82d509163cbc216806100be01e401e87e987ce3c8a16fc7f900c20b5478d8f2f00be0ed41e585b91e6a15542b082df1e7210b478b85a302f60abc3f48edd1042069c10e90549043219403082d500be10b4415882110b2239445688490ba20bc4329826f1e763ccc8828ef104fe3cdc39a90e68fd3018416a805f00aa088c849882511a61fa403c800b0072047475981491e513c6e21683e71e4640bc0304eff85aa10b438c870d0e263c6c79c8f37092a16f416490b885ab0b5477f50bb89a610aa830c03d076a16541df4eff80c20754030842d1dfe3cbc1f38f23205f00f4030849f2017018c03c4eff9dfe127c0308f3105ba3c5c78d82ad085a018424f8f311e721c3c5e780631e761cd48828f37042a3bc2798c3b509120b7a794c07b017939b62c890fc91130e0c8054805900a0c6c44e885490cb3cc421647fb90b220aa24fc42d1e52127c1ed8f2e893f127c794842d07a243323fcc7f91e35127e24f87f983aa01823efc51b20c117361c882f2893f3ca424f8f2f07b610b22e4c5b70bc615c224fcef11e3601842168f2907a23c8c22f8f37007a0b5478b821521163bfa16ac1c300c106ae26f84a080c339b421683eb07be0fcc7918f291e5e0ecc030804b00a2013c78b8eff0b8240ba030ce6d085a0fac79183f31e5e11843fc8e6d085a0fcc79783df1e5201842458f3b02171d0486840619cda3bc401487f9085a0fcc79783df1e523bfc06e806108ee122479c90df02161fec45a882721764362030ce6d0ff20184171842d1cda0fcc4324061885a0fac79183f31e5e0f7c79485cd0b92018479c870705a901861d9842d0b7a0f2c034806f1dba3c5c0d5882111ca1f7c03b8061019a164487e8eb2835705ec38281ab03520a9c111849f0df91fe6736842d07d63c8c1f98f2f08c239b421683eb1e460f7c79483f31e5e3c6c1d98ef10ff2122c03683cb0b7a170479c8f17218e0b523fccf1b1cda3bc4014842d07d63c8c1ef8f2907e63cbc77f888908ee122479c859f0ff122262168e6d07be3ca478d8ef107d63c8c1f98f2f1dfe22241d985c5079617040ee50e78ed61b02872c18303b9438e80a839288cf0ea40ba445988ce116286fc2b921b3070478b50cf82f606aa832c17b0b4643fa798c5771e613d362f390f09e633cdc2bc845f1e450b5622f8f36837701ac0c182d50375239e3cc8258911310b4037845f1e2e085479b487d8906133443e88df111122e63269060914320ac2a98859114d1fd603690f8885b3cc40eb842c884310842734663876a01b424a83ca8c6f178431a85531162239c45042a580ae0a92216cf3103b2445478b8f1b085a3cc473680510c6e198c0368eff055a1fd479c85ab21ce3cbc23e83e908ea0a9487247f59e623d3431b46638c6e39b488a8f171e363cc421685b3076a0f2c23b90d90cc63cdc23a8f3920ba1bac79783e91e46162c3fa8ef1054209fc5d947f5808e0efa331cf3121be18de88a8f171e3639b42168f310fea01b40348eff055a198c2c48f370c6e3ce416e870b179d18de798858b1e460fa479785871e66156478d8eff222a3c5c1568edd00a210b42d984890df21df424f817b0b4e088c2f081ab117218da331cf1b1cda10b43fa806d1dfe445478b82ad00d23b74028817b1e6216cc2ef86510cc619a479a8f330b4e088c2f090cf03551fd688a8f171e3639b4798842d0b660ed41e5847721b21fd479b84751e72417479783e91e46438c87a447580a216ac38584748feb10b479885b30b12438c2ef47438a0e4192216d0ed0fea10b40258f291e620f741e98f2f1e461d0c396873908c23c6c79c8f371de20a84258827f218e2ee478b848100d63bfa881c39102d51fd6876842d00963ca479883dd07a63cbc791845f08c23cdc77887f50b6a16c478b8f39218e440c78d50c784fe1c2c88d47f59e520f4c7918f310b16177c8718f30885b3ca479890c7223e1fd2214c42909b610b288fd0e71e6144762c0869ea2370abc84190928feb1fd4881c1d71e6122ce46988b28feb3ca479887f5218f3cbc1ee91028feb3cc48818f29222a3c5c79883d31e46162c23087f51dba446c86385dea23716b402d817b0ca2198c3348f351e66088c2f081a9219f18d445cc82b10b222e23facf291e620f4c79187f5218f16c479c845f11b33bc446c8f1a8feb3ca488a8f170fea3bfc79883d31e46162c2ef824d0cc6055482a851921551fd61e98f231e36433c02d91071046239c3fa90c6919f20ac34f8859119d446601e8078a22f147c8085115838a3cc2427c8f9109e0c6a46cc2a11e6e09fc3858bbe8ff30ac422f90c71e6e1fe433e870b10b2236436c50c788c2117c7788f3701ba431a889c5590bbd44462ed8570a1eb16cc87a510f86ae0a8a886c5130a89442e34086f8a2130d6c14d5107855a434a882c03b00f143b673681d91e6111d6849867d0db243b4415447188e2134423a510383b239b2880c4df09b6125a2a5c03900f1151e2a5854721ff0ab40d550fd8766010c1df509382f6424a86cc2af055a436479c50fb8bc2181a87cc5b320bd43de22784e6a1eb162c2ef50f38a32139a82ec3b50b624172878c231041a021c0fa42d38db615c2166c2cd05a60cda877c26f07220bb2876c85911b143ae47388a10aa543a630b861b0ee2)) (q (ReplayFast.packedGroup 6 0x6ae28c81ab085d42de36180ff216d463e1a4809b027546361bf838d0f89436e25584a917dd198633090daa3170f941f18ea0a3133e5474483f11f3d461e27f87ad0d5e461289dc751227546161b08776a30714048a45181867a453a8bfc597033d45f6371851b0f2145ee3cf86e3117145e637187f8a2ef01a41e5489b89d6441c44d5175835a0b728b9c7a522e3190c8b8513ba2761d9a8b8c38b0f2545be7ec8780a2db070412150c989f243228b5c4ed10cd45a60f088c2a2cf0d5481a51658c5a458e1bc850f0f0545861fe808aa24303a489050c98f6a40d22b0c5612191457e2788766a2bb455c115515b8a3e21928acc6e50f21455e408883ea2ab12e43b351538816131429351518c5a1dfa869c50721a5453e0f08204a29b18142788768a29701cc0ee514986c240d28a3c4f1113545163d686b10eed450e31187828c231f34443460b8c22182c2b851278a16449a8a0c36d0f01203634a880ca1ff23dc32c84c521fe22f2470c52710ea2382897c4f906be14543cd8387206a1e443c9860d225d442e1af910aa27f18b43c1513d84c60a7a89dc85311e544e68098764a26f1b0c07f82dca26b06c416b51338a1e4362898d0030ecd41fe1af87ad09f21dda421d07f0809203612e834710861d920a9c3710a1a041c3658153057e211c406510b89f2442a897c5b7092144b67ee8782a25709a4894c44f01cd238e3ed88e2a2171ec488551278d8e1e02892c44b0931448e1e28570a2431a3c14f511f81d20a8288dc62d11ed445621e88d4a217184c81a510791e621d429348f791ee1e0a87fc871081543e62fe888d215a080287ac4a70a5943ce1bc87811fbe0542878c5ef081543b67ee87809087210c14250e99fce219a873c4c50815407e80f876488ab115427350df8da61e0286cc37321a71b243c050d184ba213a866d0810809432e2038873100521fe43f8900a0ff21644794f0191e221cc2054ed188d63b260238eb29ce703fc36182da9ccb3ae476487171da1398e04f80b902a241fc02cc7ef101d014e0298e6500b601647314e6580a639cc02b8e6480a7013c02880531e011f9683a827d0fc9431e2d681a8a1730384136424180ce0902416c22b107a20b285ac5150f2142c6427882f040942be19b86858d0a09b2853c1f5066d17ae2f581f4a1330e940ba509788164206439886c88431074210507584fa41d283dc5890e66177a83ac583031d415e13182da8fcb415c17847c980863cd2051c7c90fca028a836c53f096d00d601a827b031d41a602b82ad219d419622590f2a0c342643bf504b80ba01e2120c2410b76412a82fc38505b541560b28b82a0a320cc416504f8a52214444a504d84c60a6a822c26b089940fe0f98570a06f136426f842aa05f14840b05027810607d280ecc01094e2fc2807c38502e540361c383369fff14940b64ffd8b22185a7e8c13302e93d3602b90649e77129c58140f581ea039a79cc521070a058279bc03d1e6b162c1df4f33807a402a797c26501cd3ca62d8872122153c8e13480e69e370efc2ca846e9e2f018c47c4eff8a460582778c38320393b762dc83ca9d6716441df47f78bb61cb439c868d0ae100163fb80049b6f17041e548f98b660f2a476c58f21d10216008808491cb16fc84b48df80ca42fa46ac75120d9234e1a48fd09193014488d48c3869642ba45ac065209d229e0c1904c914b0d2c8074475855e11d2451c051218d151e02b8546913b016c883423b8cca08ea44dc75120e912f63ab9080881b12f42064891a07e411209cc1270271052e094814a82a304a40a847698ea21da20c5c1790315063e0bc818e8277049c09d413d824e04f209ac127026904de0938136911f0b947ff41538252054a0a7c129029d0536094814c835305ec0d441a782f6069a3bfc7530efd1e163a987848f031d4c3c0488d8ea24032433c751204d1d963a8876487870eb41e147678ea21d9a3c1c7530f05204e4338812900f219c40347f390ce1fca429c89d10a521d644e889a90b3227443a47cf90b21f3a3e6c8910f9921a644888688ffb22443fe4873918621ca3f7c8c30fdd21ae46f886a8cff23b433f485191da21423e5c8ed0f9521c6476887090ab23e442a484591f22112445c8b511a90fe646983f883d3234c0f447c991ca1f2233fc8c90cfd154e4538552910f22942a948859146154a266c88f099921b644584cc90ab22142664853911a1332428c88709990fe643683f88637215418d482d90a60c6a3e5c851063507a641681e8800b1f2c00247c98f9200123e6c7cd00091f3e3e780049b6b016c86948d98302429a226c75b089906362bf818c91731d6485a48ad8a2a42c2432c75920d120ae036905e81cf04bc073468d8eb61a320fac18503e91e363ac878c8f231d643c847938eb21e4a0a3c12b028d067e0c0819e8bdb1d742f647778eae1dda3bac7570ee91dce3ab877287970ed41e5426d830e09b20b0c12d02c11dee3ab877a90430d347fe43bf87660efa3fcc51f1171198e2de86628fd306147a6449f870e41ea058c7590161124e0379036885b0ecc82842df865a0c9c16c406180c2127a16ac44b092d018616a80610e0a3bfc797848b2195018621682d505be1704030805f076a0f2c2458f2f0fd20b542e086631e72018402f83b50796124c24581c7030610b42e28db51b6e) (ReplayFast.packedGroup 6 0x46740f99264a57b496424c52bb87f619142f652b9814e229a93dd27b23a9189e80884908483065414d406780ce090491f439d813a0e720f3c1e70c4e08aa95bc64125354ad619f91d4a5474a8c63f52b3a4164ac67ef814e9ce7482c739814ea55f062415052ad90ba0e62955c18724c54aa632180b0a5430db49504f5b88063d6a953c75d03de0cda952c357033a1ad414e42b382523f8441c82b3109d4a8e644913318714936287924ca3eb47d4113525ba4b60362950c8e911ea48147f9529f8dca49ba94ec5fd03c20802938d27119654a6e28f8792a5331e7c3105017a02e203a3ecc0d70fb220d2453c0c7114d4a5e12d884ea45f0c6411082bca3f748bc8fd529586ea0542062c4f5069a4a2c09c40bf818a02fa949cf531e1e0ab47b8529184ca03c4894528f83120a6a946c0b906ea48b2945d02110414a268c092879066200a040c081000e4282942c0fb05354a0e27f9010a50313d47eb527f81e203dc011527d97f60ba45e5527ba02a0e6293ccfe3073149de9138be4a1470d6485152759fc60542939c6bf0ae149c605c8c5ea4a703ec0ba48a78182008a033c1bb114e019c77f42418482229c0358160a477494c1a0839910ba3f9c91d526f8a3e1e42936cbef020e2dfa935c32d06420a7205fc0bf004546d61db91b4a4d3099c3464a13941e284c2b84acb958e2b2c2b852678bfa321210cc35701f613fc0a3821905411f7e37187dea4cb0fec2f6526384ca008a930c37522b90ace11282b30295477e1a584f523be487a92fc08d028d497634782a2a46f1bcc91b525b8fb2218a92cc4df0849021605690a1010a058281fd01b207e0cda92bc25b065a0af40d08242a4a70da49295255a02a0e6a929c3671939494607d82a2a49f099c19b524d81720542925ccb5017231822acc5590aaa1bfa374c6e9054520664578818a4930cdc80d81ef0ae1491e8089094a48b0064090524380ba3bfa920c08703e948fe291838d0f2948f607d8146a4770d045fc9239a2be2f9291bc6ef0ae148d68f48172a46740ec12c51ff8c0a47fa918c09f01ad48be37287f8a0270d9c809522d8a1a0542915c80123a948a63118658a44f0d048a388c311ea0c4c912c7db0731488e1c28336a443041c286814e9fd317ec21e8fe922bf17ec8af521f89ea463a90ec88d09ea40848c7521b8ae21b7c0dc82d88dd30cb410d46df8dbe1ba42b851ff813e081231fc22b1072216a31dc63b0c7e15c282fc26320bd47ce28c842a9cc70dd4731511b86ee446a87cc34d21f11d0e3a98742a377144c8f951ad868246b289fc6b72375386e1bb913e916f13fc8ff47558b06386a014c029116d19fe3aa867e83d305f40f443f9875e0fe290cc3492361482e287920aa1bf0dcc86f51eb86b647aa8f3c34d23cd479628f91e4a18f016c86351498a0245228a6c34b229940161a09004a407148490150c986aa43228c2c501230936de0378db691b3012446c45c9870221942e48790a42f0de47f08fdd0a1e482c0a786c301fe126a90ac4eb087214aa8d8c4f32361484e2798397202a46c2908c543089103e607c8146a377098c07d91baa41f23d4906c7db20f1482e1bc8780a2430d3427a88011fce04e489088209ecf06b47b350df8a16437a904c515070e1e42903c33d072548162878fe11fba053c1588780a3ab13cc8ea5203871203240b052018a0e14a28ffc0fb0d6e11ba8fec7a710c945e68bc91fb8f8e40ea8fcc50509de14a28fbc6430f3e02c279cc1171e7147d67ee87830efe132415a884e80b3054402c80d8a3e7111c03dc42b09a61512002c07b005e00128f8c52923df418c3c051ed8a460e343c851eb8d621dd28f4c6410161479e27a813aa3cb1924370878ca3c710f406b51e18276477e40388f50ecd47762238544a3a7474c21551db8c8a15c28ecc52502e5475e3ee8150a3ab027409d51d3810201a421242d38dc20b4a77fc38d1dfd474618c836707260aa411251cf80de12246db486d86220c3c43651cd8a7a1ef270dc281031d385e0e6829e9c0b1abc3bb412580ca04926fdce051c36385c1f08dfa9c0b473470283d51bfd47361e783cd1c55472e16d84928f13005c3c440358b0a00d281ed03d0ecd472633485870c3542364d8809b13fd3fee7fd908c9ad700ec2364d5f8a1e05426aec4f5069a1d9a6a1cfe3072d34b641988609a5734b469580cd019e350a695cd2b01a2357a696cd2d1aba034c6b54171825604b40b840ef825a05aa002c00501dd471e095812d02d947163718496a38716448e0c03d077d46fe3cb8776a37b1a8c34650f38a1e43ca8ddc2f9053d46e68dc83dd07a638128dccdfb07d2386a14cc045053146de0508b228cc31644330461d808e18723e8c7d10aa522de027807690d321a445b51b5876a10ba8d9c36b072d12f627e835b097946c6050813aa35f16442c7846aa35b13b48098766a2931eac8a451ab8f560d842809185206a1a8c8cf51a986ce0aec8d3c397108f211c42f51a58eba17a427351a3821e045401151a18a0e1d4c09384ef10a10a6614c917ea33f183c3048570a33b1aac35d8570a337141c86990630a514666277918ea1a70dcc869519789de463c8198528a32b13bc8c790330a551fce3f9889ea087137c26d849a840f410c2944203840e0c3410151939fba3f841bc916302a2188c8c8c0b3085d))) (q (q (ReplayFast.packedGroup 6 0x21743a986650ce619dc35d86ab10c21fbc418885b10723f7409590df01aa1b243c084c90f96096c894928f028e124c07b82992016077206ac1e106b22b3c5668d170a42448c05982250342035497c814681ab023489480d5051a452a89fc1a506b244fc9ad535f9fb24d629adcba9268633c49ad8bfea6bb386c5fc535ba68231443d593170ea607845ec8bf917960cf49ac862d23ea216a9acc33d0731428e35e90a2a6834d045fe5123885610a41fd9122a6a30d6489f52eb870a4baa9a0cba926824d0a9a3ca93152e008a9a0c1e111862f92997c6b72145453635b84ff22994bc663292f0856b04a405c924d21e6202c40787cb107a0ad4112531b82e64c5e1d48c509ce7143c1bc8fe11fba39ca8acc38722b1314625e8c50a60f1b0c2504d2d972a2f940f0833d240e027c6968204a55f0e1416c528f8a4210a4212815b0111488e1fe842e98a331441438b9524ee2ff2628cc5117b144d60368120a2530d64046813f251d445e4538265225134461c29134991b098c9114c51834a0d640958c510eae14048c28c8d0702406c3ab9117268132360d2816316fe2ea412b931b17fd31465fe8ba9268634440d28c8d18a2058c5bf8bf90172147c98b515d817245728a6c0fb26a531465fe81a502c6344464693430d1e2ea40f0914d18a207841c080b925ee23a41a5868f265e2fe23b4c4f10bf61da28aed15d2499323668881a502c62ea4632930698df32346374d11a676344218dc811063534469a181a502c62ff45d48bff16fe0d2c0f08c65249a202c41891ff17c9132e25c8768834b06945b344bf840a42c441a84cb10b2102a0d2c175024e06941ad934726b22ea49ad879d26860d2404d81e1255e4d4412d826319e2213c3a984bf1a46463c4018833229e17fc688535b897a06929acc1a526af1ecc25e5355a50e08129a7c1a105b140962c99024a3eb0ddc41c91f4a62f0dd40948381069e1d441a581e125ee21944178623253a08ac0c4883b262e0a720d2c1a516cd4a5e1b68398834b05d45fe8ba9269e0d3c9a393430136078494b826326a1068e0d281a30c214d3e9a78bfca55f0d243ff882f026a4abc0ff535186920a7414f818901d24d429a7cba9069e049c9a38751069a4d0c04d81e1243e1ffc401883303fe062414e825b064a098c4278cf10f4e4d3a917c36f1fba2114917884ea52f078404d8349024e1d4490f87ff100620cc0ff88a5031233ac14e836f252d4d4e2588feea6a34c7c09a534f824e1d441a693430136078490f87ff100620cc0ff8189053a096c42792b719e14abe07492aea69b400c41052e984c64ba29a3c6bd268d4d2e1bb862d04554d262e7865ca68f4d1c5b3514d8696453485691fea68f4d0c347928b17f94d162de86faa6870a1c5ca4cf186de0ddc67852f786ea3f8441c81510456140c97b53418f3a4cac8ad533b87024ada997c5fd0ec54bc669492f118c532366468c392602321a945d28b243d4c7e94381fea477201c98f4c6586ea0ddc63250878702421a044c4e301120fec85350878f4e4ada143d23b06ae4cec28093410ef6184c8c2812b0eae4d0c182932f231a421c1ab8287042e051a997d32f02e54d0e91d8357267614049a082190ef54d0635e923aa67f148c808533da486077498cc5af26314cee9978174a32321c43f7840b01ae0fdc8c850ff887a0ddc31690fea657191499553398166035a923c1590226043492353378a424042313c75723da02c429185b70c4d4c1e9838ba8a66b0dbc8a85333852a051a15fc2bf01fe480a998c79d09794cbe1d484bd247516ee2dd864ea65b147c3c987910c8a48da995c64923394ace36180ff2565022e052808aa6530d348ea5327869a401a992c4510dba1a9c93452658c1649942b853238c9a090a395c0b1247e1cac3e352b186f2143c9589162918317bc460532184c60b5a921c05f24854b7e1a692dea3c30d3427a91e0a63f23d43b4531d914e40ba98dd30117f14c662d88794a62f096c3e550618552418295ec51925794c5619b84e301154b1e9638ebaa6270ddc7ef8b7ea62316c437d530f8012032a986c2210cb54c2e22193098b9e196a981d30319394c1e5fc8b7f1fbe2ffa8edc51f23ca476c3c953058a1a0de486f810725614c0e6758c4719e24c061ba8fdea5ff0ddc893428b85160cda97ec3f7081541861b782af043e41820cdc19b05414bee1ab819b01ee0a6a97cc0f101ee229a97bc6230f254bd602f8120a47748ec1288bd8a5e70b643618784a5e33f7c69052ef801604827efc62d249a3f7c8b15135822644d291dc39124762ff2976c6e523d9489691288f4a477091491d52858a16386a91dc17506ae064491d826305ee4a1291dc25324754bae37592e9822e0b6a91ec4ff24794a663209298a5cf14641c386f525a94b9627884010ecd4b8e22588b6a5c30e343cf92b6a437098c95288890eb6486a96fd00710424976074925ca5bb424434f52db8a460e3403352d986821d9296bc6f50f294b563208794a5a71ac4968c7ab23094576316915ca59f13243c052cd8c261eac8f551518d924542965c43d0c5a1962917d22f0efd486e131888907061d7490d528fa51e07fa964d27924994b1e0668e7aa58b1e5c37281230eed4b0e2ff8d0ea58317bc10252bf8d6a065c15052ada3020cf441892ac9a0b10f468241f38ef6) (ReplayFast.packedGroup 6 0xc6a416d099026909de09a909904ee05ca15ac383035a0de42878f6725660b6213bc25104ee4bc41258cb684ef092c637875106960ad45d4931317fd080641887cb04ee080215acd23196649c462f8379249a43cc0f081290d860ad4981837b05f64be2265c5fd03c20d2c3a88129105a08ac41d883f10623f9c408929d02a209dc26552f99016203c3e5883d04b64d3c1125267a5f217ec93352f9a5f2321a423c25d06ce1a8442382bca6f70d7c3518776a6f33f8c350537786be0cda359c2e50d6518ae00d80150195171e31585c70cb54dd63068615246d4dc61c68759025a406c9b89034a6bb1b8c9ae537391161b5a9b8c60d0c4d4dbe1b790d0a6db147c2b892370c921e5234ec34d0d391a2e345845304d94dae13582d8a177133c85d4ff586da3fd28d4c25d05ca46a29b4c56d004209b299bc33b25e549ee12e9336a4ef0cfc93d5007a00e20840749276a6cf0d1c8af53618a3a4d727f9c34d11f6240c1478ff2826b04d40ba4e0589fa381209ac25102694d7625890c4a69b34849428d18a67b48bc47453378ea61b249174d299a5232dc67793351a4108b6116885aa5e70db496bc2eb072d46fe15c920aa363216c7ee9126a2bb3f847ee8d5f22c602cc8ae47f18fe20e6a8b6d1bf17b13bc61b6850f1fca0e64059885b1fc23f740a7920b22c603fc36186231de145763118242826b04d40ba50b18d021bea09ac24b0269414635687729c2f0e1c96b469786ea4572348c6910d2e154a678c5b30ae104d609a816c99af12e470d4cb98d5e1dca611c79923d117ae3cb92ec826b04d40ba427381663ce20ffc27b04e641440ff42278686385a09acb9522da04d43ce91e9010a17ac1138c2319a2325499e8cc9069220d68a792872361089e5d48b6703c20d0c2f58bf917ca17fc9aa91b0826b2e5412b8b67044e2ea441a808517762ffc0f0809b06921d4c5fc81350c5a23ec3c184b9231e1ffc8fa8bca906b33c464e83731971089e8b6822717fe0ddc5d4422787520bec04d8349024e0dfc042933719a2335c64a862d0ea6078499e8205216220bc41a825b1fba20e47e98227231e068425c92f2a67b17fc664533797fe2ea43a9809b0692078409a88fb266e463c25c935ca66f200c41982050bde13f48b341358692049c40088310f9604d413a81fea53f06b4778527d870e1b943d18790a4ef1a3c9a9524f870e4a7a141c1fb050548ee1c386e50f4649ba910c79f25d946fe1758bfaa34f078464e428f869a0a3a8b6d16d02e908fe11e8258810f08fc043516da2da2ff270bc7ff1006213c4198e16a2db095c9274e17863209c40ff48fd86e61b4c47e90de9a4f215c47a876285bf1e9c954422f845e0b7a116cfe11abd08a611683130451345e40388f520311ace8d3888e8d57401c78f828110411a861b383968d3b4ca4810915e86e30dc4910428f90023f9c803827f10410a1e2c486c084cf0d0411ad34d072508ce3598570846313d41a6923b23cd07c600d800d015506be1dc83b308d500fe020803f053505663cc92a881ab035469386cb1a35035636486d31a2d02fe35085490d39021693b835b0eae035493e9361025614040b983892036021413182f71a223d9c19b824102b204340f890110045021693b936106b648f493b835b26c214040d7936703e604ac3ab80d524fa05cc143813f017e1f14118832d0a460e2406487f90c9a45b460a80848463385c15140bfa6c204ac93b875724fa05cc280933724ee0d6c9b08501035e04fc18292bf01aa49f40b98389053e0cb43ab812b2036099460a80bf04ce0a820d7d36703e64d84095927706b61d5c06a927d02e60e2480d8501050e1ac435586bb0ed61f142919011035e051c14a828f01ee03c414c903f046a4cf48df41af82560d6c3ab838920361aac35d85010a464044118832d07120d6c064864d035e090a118c52320220e2419b903f03e208cc118923f1dfe1bc4977d35b25de02b29b3c24d01a94d962bd818ea6c70cf41025361a4fa05d20aec3a90979011614f8045053902fe0ae9011017d4d6e0088007015907ce25e9276835f06bc0f953438a1e0de40a7534186b61af427e877aa40b0de49024d5f86f2357a98dd015240d4c5e2fe8e52a5f318146855277a4ee2ff2947c1df0c4645b293bd27d24ed099e13381bd0c8e090a93bd34324ee2f6288fc68f223d49f612580d4a49f2fe45ca921d16cd159e2b3855f0dfd46fe01180bf03e24c527facff50f0544a61fd9064a1af146c3ca4c858b261862325c75d21ad191e323864b0ae13146089810d00450ade1b9850f24160adc0a74c298eb6493a60ac03f00820a82473c35b0d6246fa2f5cc29182a02746424087810e17aa06ac28726821d5c1ad912918a204ac0b980d5071a406c473913e851b0e3429187951dfe125421440d581aa0bdc146514b8cda1dea146cba919e244a49a08c510a020a1c1ad80d505c62f6435e828ca27f140409591830c4e178c0585129874a0352614c09b185142660b18bd898a3426406ad317050e4d0462888e701a9448e22581a59cda11ca06ac1a526820354696c26321452b3e43f848284830d6407b824081ab2ea40d283592682140498b8287227e33c45ec927d01aa0a363bd85ef1a5903565ff8bcb18a24c5c89f87c5050e06949a083590a024c6c5d4934303c233c45ec833d26b2)) (q (ReplayFast.packedGroup 6 0x1f43ac813523da02c41c68c6303e6223c0708091028a3bfc24f841908463dc47b283d5096e3dd20a2c12b02aa09e416480cf8416112406740e180fa318c12291ed016203840ea8731028a3bfc5fc84190846110c74c8fbb07ba3e9a0a2c07d071a4bb40f981350eb204ac1ae901b227e223c8f680b10c461b0c07f815504f20cdc105820d028a0b3c1048c5f0bf6328c67b8cc906d20d0435942cf99b633bc86c8cdc828b0514675420999aa32dc67f836906761aca0a2ccfd1a420d044f640e180fa318c12292ed25b607cc09a835d0256321c070814503ba176c03e8eff23da1b6c97681350eb20e34095901b016216dc322841923b62b2c54b8a65087a4a4a0a2d1ed0db64bb43ac838d2036064c104833726d2476a072c41f01c9038603e8c871dfe318c12292ed25b647b41c681f3026a1d64095835d203644fc44780b103b2191420c8423028a2ff45fc8c8b192a083419b82770c2e0b3c070858f087a3bec7e38f53042a3efa64ad09b059d322e7898f0f07ae3c320a2cf771eca0f5c7b840e58256051410584e701ca09da643c07d18c6091497692db23da1b6c1c6917d03e61d6409a812b06ba406c05885b704f20cdc9538209190e07742ed82d30f1200840904c8780fa0e34976917d248642fa167ccdd1d96332213cc2cf04f1318e03e888f2465317e7518ed3019a3baa61cd2c71dc5033e0678ee293db33f466888fd86ce1aca447c163026920967508e990cae3a8a3bfc0190026032a34bd15b00f9192e3c4801d0195130630a86ad0ee90a0e927807c84f3038c13bc68904d9089e27e846a83ff041c47e413d824e089c0ff813c81f313fc1ae80a701f1033e75d80cf1ee109c61bb924c84d31474862425f84f21f2a0fcc34303f209f41388d2684531bac08e420186aa381203ecbff04ee321c03e8085072202468b68bba80fb0244122807d012204d48c191850d1e0d8428087570d2e02142f7839b10c21f5c100885d108204ac10b820d028e03a406a825b04ba0cdc114825f193a4b2c66e425f870a097a114cc5f070a33aa100cc9519a24b2c66440d586760a12048c69704be1a5c1c8825906da321c09a807d23060e6c42d8fdd230a0d8409580850122334c8939203199e045c10040918d2e0e4412c836d190e04d403e91830736216c7ee918506c204ac0428091060e0354100c3890b1e480c08786850451035637e8f8101aa33b48938ce281231a5c19d839104b20e6c42e883110b63f7409a807d230646141b0836d035a0964153813502560e240a4821d0bde163c90180c9172a024410082c10453192c30d42019e8a3b8c8f981a700aa1302048c1e30122081203ec697190e04d403e836d010a09141cd885b1fba08041148269050634a46924269992a334c8a88cc284530e6c100885d1fce02141148cd506822092114c39b10b63f7410088610fae21747f3824504be08a42f78269196e18b4687426986760db43b390050972386c65a422986da0e6c42d8fdd107209141ae838505062b445698cb70c5a4d343bf81171e721b0c059822b0452077c0d082dd05c2073413492b904350a0e19d839b10b63f7442e8fe7048a457c6868ca319ae219a100c39b10ba3f9c0428cd11a42347c43384f11a1501f634b839b10ba3f9c04290b317f227b434b8391190e09645fc839b10ba3f9c42d8fdd010a42cc1b6807d04024a8c447915f0bfa0a0a447ccef1a4a44cc631420186da0e6c42d885d1fce211485982010c06457c141d0051a1908066778d250d92480c07f888e80fb1a5c1c88c8704b22fe4141839b10b63f7442e808521660db403e8ef1040231846318c39142317f4802420187060db47f38753142208045ca4a119a4a449c5084c879a462ffa63cc85b26b1310e28c921693db3354412d15f1991180e93392c31915130641290bd017908062fe80c90ece1d8c25c84c104024a3c3c14283848a08e40e081c51ef63ddc32985571ef1097e1c8817280fb06b404282830736091442d885d21663f747f38ef100fa335463c8c430bfa455412f407d86da06b47a2839b10b63f748f9885d1fce09146fa82a7043a1d4c03e8c6313da30e42fe860280fb0e6c42e8fe710b63f7412281ad1e8a0a9c1b6825f0972142c03e8a119a32228608b920280fb01f43b3425f870606b41b691410f061b0c3119175045e0554121407d843a3f748f981a7104a42f46fa87530bee17c42fe8a1101922284771825f00aa02f403e884e850706b47a282a706da1d4c0428cd11a420cec1cb885b10ba3f748f9821d034e208c7f38841159205ec6fa8245190e0a0c301d0890d321a4c10081e511410a0e30185f5050643aa8f9c5a70b561dfa450c17b1142069a141c25f0d260a0c4275115842e096286cc3412229343e32c843d1a1d42667ee8753259e48ba691c135107e348a62fc36d010a33446598c5f06764b22691c69717fa0d045fc929710ba3f9c91c4c6f86821d9a41dcfdd24f6132486c482d89fe4192343c5bd0d0d1a5e13b825717b1179e278886684ef09dc4168173026a09441258697230646141b0812b06f6092c5ff87570bce4c4c5d445e78b1e20ec12d83370bce186a632c44923e51a5e5ff8c6517521a5c5bf4c65810a3344675825d107520fe1b08e048d2f1a5c0f08b9490771d4c0428c87196649c46688c5f068607846328d5f0252) (ReplayFast.packedGroup 6 0xbea085c0c701821484096810b0a4a056c22787b90d6e05d41ac932f09fe338c196832f182a40443524ce386b248f2227c0670a4a19b41d493410f8103d622780f4991b04b46464c898c264d02085c3a700ce14940ba83a70216322466ec3050f81042e1ac923d09fe03ec1d387410f824d0435e9123021532261ac923d01f64d0435e8c89008611c266dc4331261335e283852a99ab0cfc09d4ccf999e3e5c1e98fa899a7333c7408cd187a23a32667c3df07d63e12664c341252d330e2528b029137141c44d4195832a011c1504cb98d921b4c67d4cb786da41f265ac36d088532ce818876499470d249094c9d86b646743bd45c9899e172264ac50723e1322e033852507521f02644c5010c2642840a34c8786b24aac14f829d030249fa0ddc1bb092d27a607f89e898ff06048724c6386920d345cd4c61885a0a8262fc433169509962558b08840f0efc006857081eb099407a414d8a12081c0a64c478d7e0a72615c4ed09de13ac6154a6589da13ac5a640098012001c065445d9e762c2222ac45d08a927ee1ab924893db3d6c7b5486990024862319cfa31f6a0f7c74a43c3878621a431949e98a12081c0a749d586d649d2447c75904c6403241ac5050a51123e247842080cf019c3d388258a4a05d2033c7a70a4a019c0b947e9867a0d0450e478b89da4b62380c35902561a9680d9263066d192e43a852a8c07400c1cd45c989a6109225bc68f08870d0491292d8857b3f9c8a3420f86ce0af2044c9e913aa451c4fd406786b204ac3cf86410a3e1d64292838d247e406c044806701f613fc808820f1dfe110c2ac84b7077e198c23684cb89be10ba164c4ab094a2fca107c155222d019e03383590eb204ac1c6901b0c8248fc28f82630dde1bcc19b92a706b204ac07d923d09fe083c808927305450a2643a852c811303e4033c3590eb204ac1c6901b0c8248fc28f80670192480c8da80890886132c00880ad247902263208067240648fc325826305920902033c3590eb204ac1c6901b00ce098c19b80890512132e320923f0a3e46d43524289818249042b488a718a24a42044c26305ee0902033c51f071a190491f83590eb204ac80d879f00ce46d477f80890886159c00881f518521bfc2de85c88113180c77f406786b2019c850923c80cf147c1c680670c8248fc1ac87590256406c3cf800f01120a2437886ed0995121e19e834116550a261ac812b0a3e159c9208c290dfe121c98c8fec81131d641c680890f3e0e3428f80f70c8248fc1ac812b0eb2159c9208c29066e1bfc14485bd0e02051c269867708491dfe92d839a8e03149402184b708e11a9677f8c5107fa198c21746978a0a120a325d2030192180e320923f0016001c09084950b9319dc21444cb86b204ac91e84ff182a419435f83fb0ae1022607b8359025648f427f844b0086419423982890111121e1ac90c12479110e24a9223234500460089244826b0dd4094813484671a941194353886a4d2217dd219202a4d62167c4fd19710b0e05085ff10690a0e09682c302c1082e2c7861a841313f483b877683e7078487c41359fc22114427814b043e0aea040d26d179501f6141808100fa0e04937807d026a04ac2809183230a163c3ac83610702406c340851f0eb240442e4408181020a0a0ccc3411fc90206040807d070249ba040c081207601f2048c5970d8102060488173074a04d41a9807d070207cc1288081041602443ac84cb0d2e188c3c585b703320b3c243820920460bec938844308923eec7e387171ee10826048820924e2110c2e784491f7d121e095848709fe139c8d283fd03ea0cdc13b80f30c7e051a167c6ff22260b3a265c07d03e6024424f84b70d2e188c0cc82cf20460bec938844321b611247dd42fb9dce3b8c38b8eee859f12dc048820924e2173c86d8fc884133b9c77487191dc5066692584ca810302440b9807d0122147c3bf813502561d641a9838104a2219404383370d12020417d830104d9020604882cf00fa147c43285b70832188c128813506a602cc105812b03e60824265849f010206622c3c62b0c9615c2040c085012212dc2ef90230b0e02045fc86031cca3f040698ea2833304d41a9807d070204ac048825104120bec3ac851f10ca021c166849f066e09e434485b708320244211807d0c8a18ac25b82cf03ba409446c86b30b2e066476790a10e023b1c06988251cce3a4c74f847b1a291c067b28f7707a23d7a359c571001e067a265cd1f19a632246308cb51a4a0dd426542cf80ba4c3c03c42c384f20cda092c77f0249082e1058283812205ca105c091026a04ac03e835307020944125917d03e60a0c104851f10ca188c161811f1db649b4167820a8c7f002c00c80ac859f469c63f42c396fe02e45d4420b988e338c64e9261251908261c087590efe147c4328791010e1c020a2c305257d039627f846c81c30e34095875906c2406c89f40cf871a4bb48be8120812304d403e8759071a318c4478523016247b40f980e10122051418380cf1dfe039475d841908463dc47b280d31cf607641eb8f76819f04ac0aa8279019d0516447813500fa1d641c6812b18c60d7480d913f01c207cc04882450162188c8f681451dfe02cc10481d703aa0b0c19b81df0fd21064211820b104a110c7df83df1f4d082e67e8d21196641e41b4863e8413)))) (q (q (q (ReplayFast.packedGroup 6 0x222c44184811c4608546c14883855e1d5c1528ce719821b643498d8890970f9c1f68e00909337e43878e5c8f93104c700472f8e5e0f441ed8e068e5f38741f38dfc8e431ca4714469f8b7a1254381467b8916237a303c75d0eb606041d985990ae116862d085a31b99153670f8e0907a6352a2a3c355200912b643b880724310bce21c85fb1d950aae1558b510c0a2d22155c5ff0bfa2d32154c6550bc207f4303413586d60cec12e8393026a216a0e9c36d09da3dda0e5c62d0e8500c622280b9006106561b5850920e102fe1a585fd1d9500c628484ed23ad00a61ad84f92289009617486a0801300a4390872d0e4e1c142ee8009004a00c405f81d303963d4c7a58f571eaa3c64812803720ea3c5c40d8477110612b42928448817f1c9c3968009006202fc0e28f5507d239d2098cc391eca3a4a05fc1c51e9500c638287270e5a1c84014800900623e840ec81d118723a247938f8f0056198c3f282ad1e1500c638287270e5a1c84014800900620fa41e780bf0cc6076474940bf8262074405f41318e0a1c9c39687210052002401883e903b23a9a05fc7050e4e1cb43908029001200c41f4813104fa02fc0ec8e6682631c9c0ec8e6e80633e747e581d918723a7c7d7802d0cc63c4415687e50555009621881d91cf500262ee80290e5e1c843968727001200c401281c51ea9009615483d507de0654098802503a606fc73a4195a136072c7a840259e6e0fbc73a8e6f1b6e3cd413e8195008e3fb401242a9838a3d4a018c0090e5a1c9c01881d9213500c6393872d0e420024098803105520aae0e88f3c85531c9c3968721001204c401882a907de074403042a99e6e1c9c3968721001204c401881d11cdd02fe15682f1109202fc7fc854682633f2c7e383ef1e6e3a9a018c0290e4e1cb4004866300620ab4382827d0b060bc405fc84b1092232c7fc909080633c3c78883ef1e6e399a012cbbd087e2eea004c0090bba1c842d88025000e011c1e58fed089100962ed83be8013076401887270e5a1c1439085db005217740e280bf1f660ecc2d883bf085a00940238f2d0fca41d477e8d270b060a9c40a881b1ff2233434f854d0cf6002410340bf9eaa0f747a8400980a206a410e84490a263fb438186450162002421740318e4e1cb43908fb30e0a176c01485dd038a1f246aa8d591ab6355c72f8e751d260744796827d0b0600c4841818f054e0aa415582ad102a206c7338ff9109a233486382f3043a0efc02380bf1a4e0d0483c885b0262213c832821f1cc204960aa8124a107420c6da4fb39f963a9c1ee8fb2a137426c8508faf07b23eea850c3dd07de3e9a84dce9f1d320f547494f2d9cde3cf41ee8f2c8fc31f847d38f8f07c23eba77ec27b04fa3bf27b2cf8f07d23eba73dce7b1d123a7c1f08e989cf739ec1f783e91f2939ee7ce83e51f7530e661c8e9f07a63e7261cc3cf07ba3a223f0c7e11f3a0f347dd47e187820f5484d4029a1421cbc39087271efe1cb47ba85db0fc2011c0248043007a3bd478f8e7b0eaa0f7440e8f650fc6198c61c80291e0d1f860ec8e7b07de0f747b88f6521fa3acc20a8ebb18723de47718027009a01dc3f08817031a42ca61cc0731d7630e406984151ee142ce0e88f1ea1431cbc3938f5f0e5a3dd41f481d91cf5426e7ca83cf1f4d424634f854d20d13d66848818e9cf33d8c7ac83e91cf142261b6850b22de332281ec801264d192e283864b228140967a883cf1e953a16284852b20c6482a735ce8504fa39da734ce69079e39aa811c4f708d613642a25021888210cc5a4500d97ce2e5c0508b689a47141c69150058f6a1dda7f7c4fb028d3fb627b84af1fdd1ba61ab81910dd108b6116839a9eef0d049008c95112a227c7f387db25b21c2c1cb48dd91ba4b627adc3410bfa44c49ac4f3b8f5e459a692c6b11a493c4e32c87d7113108063d782009e1b14b43bc92f29df7418c2964ef18f560b3a777c2e919fb33f487a4eeb86f2449a774c33b25ad3b9e28284a70a513b6e1bb8c9489830d7c260475580661d52768c34122753b3e28791928fef175c3fb4ecb89da40f2162c2c52085325e1b98c969d470cfc7514d218a0e34842944ca186da0da41b38ca08c67333c3198e8107c63a6a763c34902753a8e871813a9ccb141c284850518b9042e292810b21c137d622f829e9a5340848a34cef81724a52648cc9126523072668c4e30855322e28c84988997136426547b980da0f2a35fc5c10ae119ae237846d0d7e43f2227c4ab1811042e33285210216149422787b919161cd43a0866a9917113c3dc810b0a4a19dc6454c618ae207bc932444f889e019c2928c8919dd197e7408cd11d35113e332865f089e1d0435b87b902161484292866ba4a619ac33b842a8cd7137c2698c6108e5197e332865f0f72148408585251a5219ac2174d2982ea1adc07d8ce325c611c49ad90fd0aaa0f2a645c521085619ae26f88b702e9197e085852119164d0435e84fd0cd6197c21584df1da2349e26f84d308dd34961ad877a8c97192c4804d23a3de14aa690d12d112521e629488790909347e28391409a330c9418e829c9a1f124c79c8db69a1b141c1b6833d20e1342e283836d20e133fe2968cfd8ef20e6a67dc5010ef533de1b6874299db0ed46764cef84aa1f02676c4dd09c61092085c44f0f72042c8ec4ceb86da) (ReplayFast.packedGroup 6 0x1be22a9cdd102f60cac3ab832f05b2393c2d582af21ba1c2c33e87fb19ea32042fa855288f7074409280910c0e073c2a64091854a04940e88041012216f470f847b07b238bc1ee906d1c7111ee24683dd1c71024609281d11ba20a94024804109c61374195832f05b2393c15790dd104e2134048824d1ca219dc3328e2f1c9611ec64f8b3d0446034c6b68d6102aa474a23dc70b0e22393471c845f07ca3822048c75b0eae1d642d08e4908f61c2c7288e4d0f7e43bc048447b8eae1d646798cf50bfa320472882510f7d0bb62a18e2c854b04940e781d11a95069e24686f8833f1d743ad83b519e104960248041039e0cac197842d033e34dc69e85a30af20f446a082a500aa34bc33182d91aa61c3c15781250ba21bf42118d4e824b073c2d188a91ff2069c10e81250916166a152c1cf07a235042d1875b0eb20a944548ff92126433c6a982a70d3d0a960e783d11a8201b42bc85a307ce352424586631aa61c3c2e886fd1dba353a0cfc3df033e10b4024804107d6372c6fe85a3054a43747fc88a907e238042098e0d0e42382c33785a0854b37f43318e0e833f10b4024804103021c1438c870f0e2a067c2cb83df07d61d74271833509ba13547078dfd042b0ed4343419f8eb61d5c3ac8e3f1cb2396c24686f90b7a388c1eb8e330cee4732024c049085a377a024c0491bc207441e88de680931d743ad8181076a01246f3858d19e101260e783eb1a7101060e781d1008234e46f380491be60fac1ef8ddf1bc216f43034049839e010469c81d11bce0c8c197804907e60fac6f28ddf08c237d446c404983a201046f381cf1a720fc40e880411bce37246ca90c31ff222a42d181cf1a72084c6f483eb1bbe0fcc1ef8de51bc2117c36c8def1bd61c1c390404183a2073c3ae875b0302012436182a5042a374402890dd104620a43f185751c120eac01680770a9a0f941da8e2f05da09bc020819f032611ec2b8419f8b5605ec8bf819f1c9a15cc2c9867d1c9243ac2f084131c9501060208d61019a10546b642eda1ba209c42682af0eae1d6446482ed0e0a0e4472886770f7d15d60e88dd121ba20a43f186c30c0e11ec46c826f11921c2c3888e4d08be38e223dc1d11ba201441088d61004e01dc06680d31ada38bc20a84190b850856024832f06560b5c10a847b0b4215d46c88dd30562194c5e6457588f61684311870f0b3e0a94361805121ba20a47fc87e311521c84464826f0aea0fac70545758b42074430385c311b208446b1802700ee0fc40668e31082a35ba23dc70f054a094c1f883eb08f6152470086771c2915262ba88d888f710b46e5421580920a94197832b05ae0854129847b1baa19946ee447b8cae1c3c2cf90dd1ff20fcc1f583df115211ec2e885730a9215d613788c88a931d743ad81810a92236435985b91c19085632b85a10f9215d46cd82151ba51f26387859f0ba222a47fc83f121ba220c6ea46578ca216843e48dd31baa195c441c3eb07be1b646e647c98ca2168410a8d9d1b36195c1f583df0db2365a2d0c75d0eae168210ac70f119209bc1f583f107e60f7c23d85490db23834230845f1b0e085472a46d98b72181c3e445498d86137427084a11bfa118422f888288f738747038e3d0b72181a152c1d1039e352c69b8d330b461c3c15285490dfa353c2dc8d41090211ec1ed8d488a93430c7fc88a9104e222c157870f0b46073c2e885490af215dc36c8d3d1aa211f422f8d488dfb1d743ab86510ca635342d0c21319090a968618ff91152168c0e7875d0eb606043038d3d0af20f442e883e31a8235141da85710b26353432984131a9d01260e8832f06560b5c0e7875b0eb201241528d4b1aa616f430387031a7a12242cdc3e71a910a961528dd11bb216f430383eb1b950a9615285bd1c9e36841f58e0f07e63904230845f119d0a96303875b0eb20a947278e090e060fa42448e38854b1d6c3ac83f307d6383c703805389121c0a024c1d1065e0cac16b81cf0eb61d64024860718722d442a68b4d0e06168423b805307be0fac6fe4053839e11ec6a04049839e07440248dd11a6e0f7c6e64049839e074402485b71c9e354c1ef8e248093073c02981d1065e0cac16b85c300920ab46998d9907be365a024c59b03a2073c26e84e1009211dc24c86fd1c3e365c6a082a51b060fac2308dfc8dfb073c23d83df1b32153415284611b0911ee0e78d4b1a660f441528d3d08c234c2024c59b219e3fe44548827109a15540e881cf0eba1d5c3ac86fd0e0a11ec0248245049a18646748d4b1a9e3534390c5750ca6174223dc1cf1c3e35041f987211c3901263ac86fd0e0a166c8678ff91152209c42681d1039e339423d865104a633a46a583d10ba234f42ba80491d663532674c1cf07be0bc42a6826f11b1339669983df1b3111ee6aa847b1a9e0f7c725447b8eb21bf4672847b19d133963ac86fd0c5a11ec6724d558eb21bf464d847b88f635543948d579c720f7c6a44d559ca2339e1ef8d5a998338541e98d5a9873354c71283d31c1d2d4669b8dcd07a6372a5a6cb491a9238741e98e0696932d2469e83dd1bf92d261e783e91a81212e4258e0707c638b246fcde507b63782467cd8b042a3962441c5a1110636446e68d7d1bae0ac4240827f1981220e38782af1106367c6bb8d970aee09fc33e88cf1b69220e3878f4d104e)) (q (ReplayFast.packedGroup 6 0xf5c1da83b31ec60f4c7ae453b87660ed41eb840307aa15a42b1855b07ba0fa42bc85df0e0a181c73c8131001241ec7c68f8b0ca6089c30b853b1f11194e33e83e907ba0ed41d984a508ea3d1c0df8f210056160c83a827d25b9181e1d983b507ae100c2ad85630af216662ef873f026115e61d983b507ae0f3420185318ce204c2201cccf07ba0fcc1f48f8687af0f341eb85750ce2100c298457587660ed40984403876a0ecc2018539879e0f6c74142278d5e089a1f1c46b09fe03f21e6c3e3079914c61da83b30cbd0f5e2b183b5076614c41eb8cd30a723a6a1ebc3b5076614c42b183d7079e0f9c29c8e8e8a7715a42b1855b0ada2b2c54b85fb15a514c61eb83d50ad2158c2ad83b50ada14c429d83cf094a2b2c1138a970c2e2b4c2fd8e908a770f341ea8448844f0ecc1dc82268a63156c2b1857507660ed46698e9b0bbe15a41dc846b099e13f430b8e9d0a7614c22bac3d70ad2156c1da83b307720f3c2ba846b09fa185c2988e908aeb156c2b183b507ae0f3c1f38e8f0bbe0ecc1dc846b099e14ee00484968a7341ec098453195222adc2fd8ac087af0ecc74083b51cfa0f6c74181d7038a074473883d71cd10f8628f865287af0ecc73b855b0ac63a041da8e7d07b63a0c2ef87050262002483d8e871cd60abc84143d587660ed45a683d507c60f841e783dd1a760f5a201ce7d07ce3a3a1f0c3d507c60ecc1da8b4d07c234fc1eb43e187aa0f8c1d983b5169a46e41eb43d587660ed45a683d5079a0f5e1db83b907c10f361da83b307ae3a0474683cd1d290f5e1da83b307ae0f641f28f8487af0ed41d98f9107a63e8a1eac3b5076646e46a342ed87aa04961eb83b5076e0ee4092869f0a8214c429b83cd1c4e38a4273412587ae0ed41d98125080637ec21885430cae0f3c713412587ae0ed41d981250862150c17683cf1c51100e1da83b707660ee42cc87e107c314e429984e687af0ed41db83b3077215e421883d70fc214ec29a81251bf6139a1ebc3b30a8214c429b8e151c2240421eac3b3076a100c1eb83d50aea0f841f183ed03b23e1a2bac3e3076a0ecc7c183e703b23e921eac3e307660f541e783db03b23e4a1f1c575076a0ecc38943d78ac6156c1da83d70c0e0f941e683e30e321bf474987311d1d1c661eb860707c60f341f283b51d1a07647d4460787ae263c29688950c0e260a1ebc4030ac6156c1da83b307ae3e447c18f950dfa39fc1ef87311f250f5e1da83b307ae1c647c383f10dfa39f238cc3b507660f5c7c287411f1d0f5e1d983d907ae1c6474481d91f3d1c661eb83d907661c6437e8e828e331c643a0c5630ab61cc639e86730bbd1c661eb83d907663a040ec8f968e271c1c73e83d51cfd1c1e1f083cf1d1515d61f485748807100c4c746bf9a5248622fac5030a55100e0078133003a02ac22484310d7e100c4c1834d09ea181c8ea88950a5a14ac25584a50a0e1c1a201c43109ea0ed44008807112a23d42968d5d07ce12ac1e785f508063af43388ebe8d7f10c427a86bf112a14b429584ab094a131428385f50e0e1c3e2d093288e0f251449b917b12a117d629585030bea2a8a37ec017001e01e2373c8950a591b660be817f0f9500c61ba80308d7f2434400932913051ace27a88431ab91a7e29f85410a6214dc71a8e372021195e71585431c850bb61768e468ca70ed41dc91c48c0f20047f391e7080635722fac3b5077214b429584a30a0a141c54891c5155d16ee262852a8b43027486545798b42150c29c85788b430ecc7ca8e011bfe16622cdc36d072d166629a853b2021165e4c18439132d164e4ce84a7131116363208424818b1a3c07480c48af30ecc7088e150a6640422bac3b507660fbc1ee8f828abf15542af861a8aa7160c01b8f59223915361a585fd09da1d9a178c71105e1152638a87e48a8f13e42a3453d8dce125a23dcdf90e323942216c715078238fa020c5410081106621d8d12854b19dc15243c18e261c646f7423d847a109a1ddc3a90f7d08e6333823880831d0402042a58eae1d641d385430f8508e63ae8759047216ea14cc3a90f85073e72887071cb5073629e87570eb21cf433887bc837b06f46a08e1907de38720dec1bd1a8a0f546a441bd87b20f747164193a11e35141ef8e18824b04940c98e1d079a38b20c9c3e1079e3862092cdfd1c020f5470340538eb61d642de8052804f06f401340df8eba1d6c1da86be804f073401340498eb61d64398804881a71d6c3ac9344812335141f68d48809316f424486f880830e9c84f402786560cbc0208049024a0a940e88dd101220eec16c80271c3e10b41da83bb1c9e0abc3ae875b0eb2060470480d304a6064c1098211048a15c47248d610b72100c64c8e4b19c218b466f40d380da393c38280df1b0a034c00583e91c7212c409040df81be0a643a5848b2269034e45188c91c9a09bc8bf4027824a07440e783c10a9a074409282a5008201246e880910776393c86e882907821f8c02886070b8611ec1088d61004e01dc06980cd1c5e10646b6447b9c9e1c142a443bb89ba154c0c084d50eba138c19a83bb1c120ecc3438e1f07ba15d21ddc1cf077611ea2bace390e5239422a9c1cf0b3211ee331854c812307441528125009201043ae875b0eb2060404886071c120eac23d83b50ae215cc2c98597032639247268553092a) (ReplayFast.packedGroup 6 0x3f847ee852f09024502065c00f12f5022637588cc805b14543c64021867e166a00bc98f011200b400b80b0803b003c4bd899d05d625ba00bc00f0f8e1f1429185a8801f02242b18017001e254400e81630041003e092898f0ac624c427581cd037e24fc00785070a56224c7ee8e1b048e248200ec52310c9005e2b18919001e005c00e80cb024a263c2b1893109d606fc2cb893f001e02241da83b7048e10bc490851f06ea072c4a84579912614b22b4c5210b51032e12380ca8ac715e40b189d1037e02242b485630ab60ed41db856d0b0e10bc28f89968af304940b6812d0a4215e43ab84fd20211f4e1bd87d2932f265c4d5895d260225a24f1c5071c352746123800e939711144dec3770395260e28383e08beb0f5c86941bf84aa003e092898f037e10c400785f490cb1e7443245f581120ed41db896312ae2434277918f11a6200405988950bea10ba4a5c7af23d51f4e17a9056801f252c095800f09fe404409281bf04ae1f4a4a5c4ff0ad2156c12b861b0752459a49bc6c71d091f4e4c784310a06258c4cb80bf13491a7e43384a7220d0ece1e98fa6837f15a42ad82570c36073404483b507520ecc2b4855b0c3606fc7e043b38b92459a0e6c125131e095c2cb400f801e1a7c12b85690eae156c30f83b5076606fc7108e0b1ca607341e88e488e271f4c3b3469f99da0226044890d086e260a044c089131e1a7c007408981121c4a413c3610f563812044c25701111c4e4bd8937104e188c3898982926f110466d491388c60a6a413c089005a26aa389c4eb19ed109e1b9874287ab3a242138e9281130f54044453786d64d62213c3d11d4106fe0df8ae1143e17fc554441786d20e62044c91301110f56044800f0a7e209c29b86d485db3c4c2964289840205ba11ed18b231102262b48563047a144c3278089084e003c311898f0946165c49b852c847b158c2b4864f01120edc1da823c8113003c29f85690ac6105c327800f0c460a244c78431094614b444988951fba3f9c38982ed02c6091c04442ed87aa0bb42838783138a26f44e5830922bd1c4e251898f0a5a224c7ee85a91356141c3c183091306128c4c7852d112a20044ab91d512190a264c784170862003c25186230a5a224c44c889f1fba1f5c3ed82890b5205d2144c98f0e2610c4144894b0a0e1e0c664830915020bcc539494b95ce2abc465c5fb0cb11c4e46587570e310bb6176871308620f5455485070e8614ac184894b24562252161c34905850f561ea8af085132a2c67b8af08113224c44a8fdd1fce02248b1828915e124de4498fdd126d109e1da83b70a4203242134945a02e054249bc95d22c626aa0d7c4ff035d244e4c788a391461b5427f88a30daa13f42bc48eb8682457a468c34120f9233e172833b26f20dc2466c2ff22e9232e274871302564042451c51f0eb214940b691c72505222e27683410329220e21888278a3e0ed400b83b7003a23ac21247fb81621ca491f47e5887e40823e4c873113100b6016812b0eb2147c94147bd85d61a5436188dc8ef31de41cb474180ce4ada39fc86911291b5609686d4805b00b4398c391104916361c6917c805b16341da8017076e007428f8641085e47f4539800f09d6128c01680cb13c640ec284879f0f32019c2938a85151629148748894805b147c32091fd001e128c53984eb0b1a47a43cf879900ce2a145458a45005a219a38cc4ed09d62aa22c6c431076a0edc28f858c8e2713bc27589bc8dfb1ac43d791848dab1d6499f469ba2964612338c6132291199e1af86130ee9197e27e86578f66184c8b34607a00646ca1dcc36d0c0d03961d983b901c9194e1b08146853f0d3c14f4607867646c497945cd8f8a01f22d5c341227116a63ab812b0a0240422ccd01502710a7e13182f5053d160e1bd82d68b030c140c882a08af3255c17689a48aeb0db464a453b83b63942298c6670161120607f86c309390f8e21d907087c310ec29543d7a0c6149a1eac2ed13a10f3627c85150f361512177c43d1d810a265579147144906fe0df8a9d0c0a28620dfc5fb0bfa2822010c91305da252a007c00f002e01e41e683b3076a0f5c2018531004100b614488f280430ecc1da83d70806156c2b185df0e0a16642bc857520f61c9c177877d005a06fc1f083b3004211c2016c53b07ae0ed41d983d51f5a3eac7a7867d21ba0abc2d5802c87ab0f4c7cd8f991e9216a433e90dd055e00b69b9882680431df42bc853b07ae008400b83b3005a0f4c7cd8f991e4a16a433e802b20ea205446886d50dae120415381211e1100b61f1826f0a760ed41d983d71f0a3eb47d58f2b005a160433e92dd20e90bbe1d983b507ae100c2ad85630bbe15d4393907b0b3215e4382853b07aa173401683d31f5a3eac2c0867d05de3d3c0df85831e550bbe1da8fab0cfa437415788a31046209c77c88cb109a0f8c137869b05de1d7c1c887c287c7008400783b307720f8a2e6c3b3076a0f5c201855b0ac6177c393907b0af214ec0108017001e0ee47c28f9b1f32173479281bf1e9211d4451847709023bdc7848121023a0e1482d83e28b9b14ec1d983b507ae100c2ad85630bbe1c9c7cd907b1f3219f42bc870507aa00ac2c1d07504fa160c40d875f109a17343e14583805641d42c1827d1036233434d45998ab60ecc1da83d70806158c2cc45798a76))) (q (q (ReplayFast.packedGroup 6 0x352c1ec8e1e806713542708f1a801300240258e5080130024714806d19cd002600780491cba00243ae875b06560cbc0348e47023200cc72885b30fea162c6d381c90ae2377417082b912e100ce00480331c6e0fc40294033801201a47238119004e37142bd81c71b1a00cc40b88ab009239742098e570b3e009c6e2857b0b8a1d743ab845f039e174439086511ffa394a0e3c11900d2118472341a98b2a037a019c0271b8a00cc3ad8757031e1d541378e5b0e763ef208cce150012012c72883eb00a501a60348e15001216b472883e903b6356a036c1d5001101a60248e5d00963944386859f00120fcc1f68d5b1c6e104c8e184151cae394c6b98721038e22a46ee8ff9044601540d4404b83ae0022024c00f0012012c72880491c8e16f43ae875b00d2356c1f48e150b16081a034c0090a76012e004804b00a707546ad404b8012012408c40098ada356c02580091ca201a41ef8e2900a60462034c0091ca215b46ad806d00d20f7c714406d8012009c2b681dc80d3002472e80690e9a012c2e08db7092620ac259824b240605ca034c0091ca215b46ad83df1c5201a4036411987e6391a036c02703b901a60c18069001239442b68d5b0232037a034c0091ca2012c0348df9004e37142b68d5b06460cbc72d829d04fa33141ef83f3056207747148e470b26369a004c04b00d237e40138dc50ada356c191832f00da391c0048e5d066a396c14e874904fa19f452b88c90aa60f746ee8e151c52162c06f43358ada356c0368e470b120cd40cf83dd1c510cd60048e5d0ada356c6fc806d1c8e012c03480271b8a060c6ee88c904f60fa46c684691c29002602580090b5101b6025806d1cba1cb42d4406d801e37e40138dc50ada356c015875d065e138403687391cb641d440a8ff921ba37740c187f680db003c6fc86eb009601a42b680270eba1d6c191832f0daa0a746628a57055e0ac46ee8da70b6a20ac2b88e290b163302034cdf90e0a01a42d48e5d0e161c4472d86d51c8d01a63828df9004e1d6c19187570eb20cbc728847b0e2a21247238e5b0df615542cd404b8ada356c0258e5100d2060c0368e2901be009c6e28df900560a9c2a48e5b023316541f58e14809701a40c1806d1c52037c2e0804b0ada356c195832f0b1638541f48e4720ba20ac16d406d80d201b40e28e5080db15b46734069854e37e40138dc50ada356c015832b0eb20cbc6ee82d905ae198c7148db51046205c83a83dd1cb6391c2cb848d031e3ca42bd8e50809737e40138dc50ada356c015832b0eb20cbc02582a700d20cd46ee82d7023201b47148db51046205c83a83dd1cb6391c794859726ca394219ac1b1009501a6195832f05b201ac16d404b8ada356c3ae875b009601bc71481b519820f7c3c4858b1ca1012e00780150eba138c19a84dd09aa012c72e80691c52014c06986871c8e176c3a785951ca216b61f38e1480d337742d6804b1cba37e40138dc50ada356c015875b0eb20f7472380691cb641d440a8ff9218e41a46d38065091a35cc38182230b6e395a034c72308be16a470a83eb1ca1012e6ee804b1bf2009c6e2856d1ab600ac8498823102e41d472d806900da1c6471440699bf2009c6e2856d1ab600ac6ee804b2126208c40b90751cb620a43f182af00ee1c6471483c700d11c666ad83dd1982117c72340699b4e377402580271b8a00ac0bc833309ba0cac0348d7302c2034471b84131cae090c1118a2b187a326c08180b50f99069e3ad832b0eb20cbc16c82d70b62069a36ac0270eb60c8c3ab832f0da91bae0138dc50eb61d5c137827d1cb61ce414346d592260a1a308c70b055e33122d4c75b0eb24c422cdc9132149165e0138dc504fa09ec72d84631b19164e2e0882a8adb0764728856d0b26391c1f391191c29164e2b681d91ca2070c6ee8df9004e3714195832f220a363484288151ff23d346d3908b001600f470a83d11c523cc424582d9024115b60ec8e51038637746fc80271b8a018c02f8e291b4e0f441ed889d1c2a391c4118817210a11846c6455b8076422a1dbc44b095e11aa1dac14708da11bc0218595077d0cb683c8fe304e1089e2229070835f0e0486b4125865a0c8414d40e58eae1d6439e87be8197129c64a401d82f2161401b8610802f0cfc012400f801e04944c7400f876e255c00784a3035e003c251801701f6039200bc01d0d1e005a00ec00f0ab615b42c986c1003a16a4281851d0a36032a0dfc85b2365032e065800f09460ed44d5896f12ba0cec8d981bf10b5005e065800f0946228c11389ab134a13b465a400f801e25ec1db801712ad10be2228cfe802f165c4d5859b085e1c14292801711062694445895c8b37165c292800f0a0226ac36a81728b2f10bc0e989a50b521484292800f02e515a628e8172885f003c4bd842f114626aa217c90d06da10bc4b1935910c6120643a8562885f26741b68507076e10bc240875712d2158c449889f1fba1f6c8a083990676255c09585a912de146444489890da625d22b1c4410a5914be1b6850709da2342217c36d0a0e0edc21784810a5e348483e862d067626d43388a548a5f13ac1af850720de17bc309859722362a72217c3b7085e120638c836d0a0e41f41a089a4885f141c96685970a5a224c7f08fdd04e2386c4e2856913e50ede292800f1fa10736222852c837f) (ReplayFast.packedGroup 6 0x12462528562891b13ac21d8194891718142164489a5e6485c42d40d98fe6036200cc04b0f21004e00c8013053111ee37886ed009111d68938fd90041104e289849d0936104c268854488d71424677446781364d548cc442d868244c41cc40c383d602940619160881b14543d483810f210fc62f792fc87df0cfc2cc802087db20047f3900687cb03a481e43db88de187423543d98f9210121e7c51b0f19082e2809183230a0b6c10543c189f20b3c3578fed1d920eda1ddc51509f21e440258792866b1a5417588dc80a319243228048805700ac0288ffb219d0c8e03e893885e31ddc26784d70f22406c07242e1a4aa463a16dc35f26f6130481a860d0091012e2db90350bc6012a169c6e5241105462f185b9009100160a89327000a479a152c51105a9081e37f888f0df1003e00782068533003c6434287801e27ea13ec00f18c108e60078c9c846f003c3524233801e1c02104c00f0411076e007927e839f003c11941c9801e4dd20e3c00f18a10716007936c8387003c32341bd801e4caa0d4c00f0c75069e00791da833f003c98e4193801e4cb20c7c00f114d062e007903e82f3003c90d4119801e48da072c00f05a5037e007860a81a7003c36f40d1801e468a048c00f235501de007919e80df003c8ce406d801e4102034c00f225d0176007909480b7003c83b404f801e1032025c00f0921012600785708047003c01140418cea177a01ac51b0dc61e32019c4ed0a0e32542948309196500260248033006a17140208009004e0c8c26e832b09aa013c0ee8541075205cc0b0805f0ab6012a027c041006a01242e28027009e0772029c4ed0a0e1c4a027c05d0066002419184d5220a012e027854b028d0126004804100661d5c02484e309ba1d64029804b0cca1092027c54108cd012e2a0829880930cbc6db84890656170441582db09261d5c3ac80490eae1d64259824b049a1f0a024c24b049a1efa01bc0491be500ce0198035006e012c1f983e7038634f2025ce0707d6070c6a440378012010401a803300b601a434780370306013c03680df0b2238ec0e180271b72012c6a48413005638f483a859d20a61c82036ce1d0b8a070c6ab404f87e60f6c02781c31a81013e1f9804f00da070c025406d80de104c88c8d4e809f060c06f859100de0fcc02791191a99013e2ce83f300b601a43478037004e0cbc191829d0aee1d5c0e1804b1a6a09f439088ab102e062c0fb8677009d016e6f288df00b60f9c03191191bbd01a603681c300d101b60c183f307be0fac71f8e1d0352381a034c1831a9235441ed83e71a8206a469e4033806a171402080270066077202dcde507e634e201bc42d07823792019c035001200cc33b884b007a412c26e86770cca3342019c035001200dc02d803d08d200ca02dc7570eb2014c4254037806e1354270855b08dd00de01a8009006e1d5c3ac80531e66212a01bc04106560cbc16b80350b8a00243ad84dd0eae1d64270849907521efc3a587030aaa47043974035806a076401b404f809e016c63b85fb18f5016e30285fd1995013e6668c7d0bfe336201bc0350012010403480371a9219cc013875b06461d5c19781c5009e354402d907b053616cc2348b48809f003c69b8d49004e34d469c875d0eb60c8c195832f0d1e1c5c13e829d009e354c39385b100da295c2b8858b1699013e00786c3055e0b6451f804f198900de0138d351a720c8c197873d0daa071414e8d511a6e069c13e80370c22354a034c035001219cc03483a901c901a601a80090082071401380691b72009c6d58daf06660cac19783ef07d20f740308db11b661054209858b00da067c6b482431b7a0b646e08223055e28a2036c32b065e198c16b803680d300243ab875900da00d400480410ce61d5c3ac83bb0ce616cc83d81c50eba1d6c39385db0f1223e423b806900ee3792034c19f0b66009c19783230ce641ec14e87570eb20fbc03487570eb202440298e32812309f44b540779c7e390423a8dce80db014c0de406980a6378a02dc733050d015601380551b5e36fc13f8d7880ab3fac13e82811b01013e2eb91108093009c6e0827b1b1500de39385a8806b009c0208009006a07746a580550eae1d64024804f1c120f9401b404f8306037c6f38d99009e009c6dd802b06560cbc2ca8e4d20ea20743f1807700d238bc1f780d11c7235b48e78237239501560c180271b76352c0158de702f20c8c19780490cc636dc06f848b1c9e15cc71c871107d20fbc7048e2f0b2a164411c829d1c9a1d2c7248e4b04fa41d433e8a590b4a17843e840498eae1d640298048806f014c7174035808200dc0e180271b76379c6e8908b001600ec01e8d851c1209ec01a881510363fe4426806d25ea02447279093055e016c02a82f11c3e35b433d8e388123198c24680911c3d01b66e8832b065e0a9c16c8db50cc6387a01bc0271b7601046f3800906460cac1978d9900da09bc14e829b08d238240e18585006e0b5c6e88057031e20547fc9093113a393c70f871f01a501b60138dbb0082379c036827d04f639346c284690076382403c80631c3e118c048c3cf1c7101b602081c31b32379c195832f05ae37441568bb280d31d5c3ac80538cee150c14c404180120a9400481d70082014c7178e3907de07546a5405383aa012e04883f107e638b2024c1931c5e)) (q (ReplayFast.packedGroup 6 0x288490f894c8e270cfc0c3818106da1c64010885b10ba3f744008fe70e26449c55e8235264e479c80c868f01d2292c1518357151e0284505471993320ba45368a610d8e422238aca6f05d22baa389cab921be29aa383c9990d9225c22e0c5c115d11c0600484208de31e948f446ed8a2a45ca375c8b10c691b7e17286d58682404c3b246ab89da181e1a082eb0c0e219a352d0311dcd156e2ad895e8d0f15742b782f705fe1b02308c12d0c2119ee1b5836713b9191e1ac86468ceb1444257854488b313b429442c5825606143ab859708b20b1c1624663a64e194e0748fec8c8f061c0c092508c771e6c8c246338e36238c1cd461d89da110a308c759071a406a305c85b1fc225644d3827112c917b628086528baf0e5c471871c8b37166c4b845d1869617f421f8eca8b6b16d452343a181fe0e822e0c6c914d916e63c186550a5516d634a8a9e8b5b294456c869515b916a64a089470d2a248a2cfc37f06aa406a2cec56b0aba06140c081f10c2e086a2c6c183002a007c0c3811d255e0482157d059148629f49b38a70851f27948af89ee84ff29b4501922714bd08c687f8a8c843f29c48b48a2c83ff28548a38a98806f242401b82e3046207fc1a0827f0b5246cc42e8fe7096a254c27d83410476087c4c9423b8a2608ea13fc1ff046200dc171839b10ba20042c641ff83fe2682118c037074a25da055c2e5073500de01b80ab12d607fc006801f134225dc07e834702660a3c2d4899306d60e6442e8fe7043f457c4bf40ab801a007c0b480fc806f02ac0b38169002a007c1d182af023a0e8401b8970815707fc4d0896b03fe167410f814902ca16a448480ab1325087e10f89150b5227bc09980ab815625fa10fc977068e0dac10f82310732216c7f08d5f134d08c60c087a1207618ac118421f86d60d1c059827f0f420b4c81d839910b60dac09483470ea2060c4b8825d05ca213c7a2821f12c909fe1b583470732216c4d38fdd1fc2060c9a1920b01fe1b0c16e859f03063f849a180ff1fba482c36182dd22c6188c28985410a8640dc90b8971260a2612118cee31db209ec76f40ab8ad61574006801b0bf6027405586171d723abc13f82308b3b25dc147c90912d60a3c2ce85a992b205944a9459d8f6e0d1c0c1836b0b3a269c2878cc910b63f847ee93430f0203fc36182dd0b3f25c417282b91e8916761b587b705a625c4172839310b63f841b8917b13090a3e3db896b03020a3c3db89a70a2a0b4c8b8859d06ce0da4514428f868e332442e88011fce0a3c355459d8f6e0d1c169858d100221741c982e512e11636994897e8b0705240b543a18306061c2c142af896a13dc22582af08d90ca63d0858c855f157400683be84cf0dac1b689fc84771edc8ee4229870645720ffc4b5230e07fa110c00d0036442c05641ff801a007c07e855d001a1abc1df847083e71abc9a940378b3200dc4b5415f9bf2406a02ac9f7071228ea01bc037003e00342cc80fd045206044a9805512ee0d9c0af901b0eae36046d789a10502099a0afc05512ee0d9c4a98345024e097401b801f001a166407e81f3055e269c3a981ff0712259419480ff02be1a8442d8845109e0aec2b58565043e088411d8ee0865325943a98345024e097419486c3245e216c1ca43298ea60d14093825d03020ca4779922f1e3a23a414088211efa1abc4d043298da64d844c241ff92ee254c1a2825d002a007c08d8959236607fc42d89851fba482c36184b1089605bc29a849a855f0e343d0816e83e701544bb8037003e00540f989a7071a0e2c08d895912ca38144d08751055e26140838134855f146c9ae41f380aa25dc4a98037030607cc4b2838912b20abc2878367068a3fcc26e91bf1e8907ce3be8055043a0e3c0ab8953006e007c006859901fa07cc157ce05134101564a98037003e00342cc80fd002a01541bf837d0702046c4b289a7074207cc10089a083e71d4c1a2812704ba060c0c08ef51e8a3c7c783828105724cf441040558452002480d4037803e00342cc80fd045200540c081f30236166c1bf901b0b3a25ac13d805506520abc01b871f1b89167600f800d01fa25ac0c18d7d055e362c02a871f1b19166e4b582e512ed07ce00f800d0b3203f41148183030a061c0f9859b066e25ac172839f12ed166e6be82ad1aed0ca60c18185030e0604172827b12ee36ac1bf833683e70ca4172827b12a625dc125820104a2095c4b289a112be07cc4c943298b3225aa114c00d003e04ac2cc80fd065225ac00f8015025a08a408d81830302166c6e38dad1b2635fc15c82811be237b438f8df68b37060c0c0859b04f6363c1568da88b3735ec1568d74865325c4114c329025a060c00a801f030e08a22ccc18703021adc14e459782561d5c1b0901a8b2715940c1856f030e0b5c16e83870df116463e290348b1713b477345898a1e12722c2ca1b14021a5450e4571933225ac34a89a08adb27541cd45638dea1fe2114c2d704520b622adc9930bfa268226dc953064f026c4af43218c120c9c3c984cf09b640d419085ec864f0c74193903509a617b22a9c1190f1d0f3e37883ce8a93190c3ca453b835a416a29cc09f013a3072155c2ab164e2ca42fd8b2a8807100c31987070a7239f226ecd43029d1356279809d1d4512761b5927919dd124e1b5833f1fb5086635e82192681) (q (ReplayFast.packedGroup 6 0x15ac2ae861b14e2091404e8a2d046218444f0862b01f9115638180ef84ae03bc18e80cd0df607c4538910b0dda136c27c8a830aca15bc22392b70cea2a3437c8a750d8e10dc76140ef819a26dc37d8a712216281490c880310e613cc26d84f90eae40d43bb85ef01de144c223854508aa10dc97e40cd819a0e6c42e880112fe4ad44a940fd81723aaa066c6ed05c2033488586fb0dda0e440f88757030a05ac07e835b19190e761b68369147909ee006801500f105de05c843d073a4ad2066c39102d609ec171839b10ba2004066833912a647544bf40cd8ad6159430881850eae04b40c383370712193c0ad827b0df607c437681d502ee3b5c77680cd1d4909ee09686fb0dda1d5c2b58565030a061c13d8611066e0e241c2864f05c205dc7bd427b83e20d7c1ad80fd09b63aea07ec01f001a03f40c084db0e2a3ad4758827b14ad1c56175896a8df71ed40b5812d0a8214d42a1879b0f621bb43ab81f112fe1bec80d835f0eda1c544e08f6f135d1c564bb927706da269a37dc16b0ad615942b7836507120e140ad81570c9e1bec215904312a6027493b8a8d0e2a297465c8ed4846313cc04e9277046229f2114c183030a291c5388aab15322a7c4f2833b25e6099c7ef885b045228ba38aca7d145a18b454647138a16446a381c56b0aba4324128861a8ddb00a401b459f825a1d5c2cf417786ca0e241c28177067e0e6442d885d1fba200495a8a2f15322a7c52f93351555198e17b838e8ca715ac2b2821d0c9e15740c2856f03021eb453c8acb14c62b54042862d0ea6293c19d82e50732216c43091f50fde1f5c0f08a0f0ca6196432d85ef0ef6086c39a8737011a3dcc1f980da8ca710f4549446d8b2e0dfc1b286530cc611b44c9466394fa2a340e5c4450395194e2cb837f06c212e483785ef0ca629f4222911b1519194e2758a9908db0d84222846d097213ac555911b0b3317bc837446d888a0da40e589a687db0e244b243e5945a24a453e89e11fbe2a32194c43b088a2a62148c46b046b02e480b41779362270431689cc8207060c1a883a9073e37746ed901a8043061c0c083570535005e1ab82f90b31001600284af000a254c01081771342005c1488183030e06040818713018a08d418e82d90dea269a11ac181046a280c35f8a5e846b0cfc1b386a107ca08d2081c10305c3266417489708207060c0c38181018a0c7499082d90dea194c081429182ee1c7a00bc177000a1574006801f0ade1bb44d08021002e254a0bbc037004216641ab89531342257c35f897e804300144a980210d8605dc19489a082ef00142ae800d003e15bc3768953000a0b8c19f8291134225641b5817723650a464a982e3134213d448482e112be0d5c38a8611134d0086010800512a626841488329806e0be4171803709ea144419f801509ee112c35b935307da126c074904710ba0fbc19486a114dd0a46002855d001a007c2b786ed12a600144d0846d06ca008428883910896126c32987910f4a0a44308816a8ca70d9c1b68267022e29ba236c2e3067e0e5c0bbc23510ba1a3c0bb42938d1e194a010c00500421c94331429185c60d5c4c9870312bd008617180050a22254c2b2856f08da1bec38f82910526112c38c818515da008442d921713ee0024646429185c61c7c00289531fda03a4148871915da0db401083ef10b612e4876471f800a1574006801f0ade1bb636080fd1fd911b600283910dea0c1c23686638ad615942ae856f09ee164e00783b688db15ac2b2855d0ade0a5427b844b001e11b20bbc8010cc5040e27a833f07320f9422140cf945e279405c892c802f0d5c0624005819e254c4d084f5002e0014308899902060bac4b5835712be05dc4c9921d121105de37689651fae2422081c9a1019e254c00b80050c2213d4081857106ae257c17089088207180c4104005803e005408e833f02ee24144c2895906d614342c9871f23661374137885b10ba040c0828fe1100200122c9c99905c60ba42c989708e3f13d419f871f11ea15c43b2471f867e1f6c8d989588e07180c4464287830e060488740cf872205ac00b92e1002e0e342b78391006e1d642ae8565030e04b414387a10162005400f80cf047e3bfa29dc367085911d617b853a802f26844d38017006e11d41718953030213d465a8cc907cb1a3c42e83e5054103160c38181053a031414d4475802e00dc4a98565030615bc0c384750d861c0c17c8599063a0d5c16b871f15da288427a82e112991c7e00f8015023a00dc2cc835712a606043898abd0a1628740c08953006e1c4c1b6859906ae0c740c1800d030a006c38f80a91d6e481c0aa885b1d523f743c286230446090c51d471f8136251a389c36d067e13d43894475802e00dc4a9847506ae268401b8719934e1c561b6871488eb005c01b847512a6261438c89a106da0cfc27a839710b63f7486f8a031faa249a38ccaed14de28844a683672636487a38ac33f030e060427a823524ba0fba389c235223e0fba23ac18305f21c4a00bc953002e26642b785650df2060c23a82e30e27163416e4475934e0db4389847515791c4e4d3836d067e061c0c084f50e2608d41f7868f0d2a03a452582a306ae282c17089328e270db423a401792a60cfc0c381810e262bb45378aeb0e2a0d9c00b823510ba1a3c34a880114b64c9c07482a306ae) (ReplayFast.packedGroup 6 0x1a542214041819a0c74020821f0c22253411b8a8c843f0d9418e80cd04fe087c4a3891b1252245448f894d0ea20d040f083990ba604a41c3885b12464344493427f8716269a10fc0cd04b207ec10f823795da28849138aaa843f1fa41b2839910ba3f9c42d832b070e09fc10f8a3b143a27dc0f0849d0172131c159421f843e27fc9138a2e843f3f843f4812b043e274c503928d09e2282c11b92d922f6161210fc751244e078406782b313c907ee543818d843e2812020c97706ca03342b2855d001a060400d87e90732216c7ee81fb04b20adc0b28385015a0ca42838d1f0f060e3c2ee80410ce60b8415c8f711e3e063475d438f801a005403c8c7e865315ac2b2855d0ade24e45688a35142645a454942b985c246b42e042b783f603343f48365073221747f3885b1fc21df40c1838f056e0ae44e9914713c90ae67ee8fe10a1e126c0a742b7928e28ec13889f683f703343f483650732216c7ee8fe10ea615ac2ae8183030209341c483830c320ca450e89f714da04a42879205029e482c15b82b9109e3c540fd8f428653093406687e906ca0e6442e8fe7063a07fc194915f0bfa281a0afc3a9073e0e8c0af44b7888a02fa11bc00d030a00540c3818100360d6411b829d06ca12da399c357111d1cbe07f93068ba7061c0c0829b018a03ec48745ab9282251c49185a905d616aa10dc18503020d7410d457f89da10b229ecfe11fba4d0c24dd13724150b4622584af0935073e0e782d0889b112c2588519078a14f211dc4f704750b4627f806d26a50b2e16882cb066d0aa627e86af0f563bc430786090eee1d1418f85d3089a0122090c51702d5002e1b08cfa800f002c0038120831b10042bf818d10320aa2396c34b0c061d9a393c1c724051c9619f907c8e47146c371879707161e42390c2eb09b51c0e19d87028c4f1844313467589ee19d2190c799064107ce27e81f2854b12bc152454987161522009c00b00250ede27b83b685a71e84169471f804e37120fcc1fd03f104f61a4813c8347088c830417b82f6068a159c36f05651c661b790988e2b1d4c8fa43318662491a383c32524ad0c2e18591d08e070b9442346fb80224bba313c12d0c4d09f61b492ac835306a413e46f9867623f2376c33b235107161c381c48d370d2c8ff466986964a720bcc2f902f1198e1af937083270e1c0c946538a3618ae1aa838100331e7400c88648b3f1e5c7024597a1ea418c77545938a4a08040b9458d87021e8c8be41ab81fe06aa26dc7790a510eee3cd83ba88db06140c3875907020cda1f2c75726ed0336066890887970e2c19b4329801a005400f81870302006c3b18c6f0d1e13b4278829d268e00dc2da4305860a00da14ac3cb085109ee7fb916481ab0b9412e80d483e30f9438a8a2c81df0b9465140cd819a1d5c077835f03e2406c128817083e30e7c1b280ef06be06140c0829507120e140ad84db0b1a0ca40f8821b0bde09ea1f6c507223509ee13d8965134e141c88d899283e303340ba829507120e140ad83650b1a09ec0f884db08da0fb20f8c0cd0f8a44540f8458d84a603ba0f8d18303e1136e0668a79010a293c19d8a3514c60b941c9885b04ba09ec56a80ef06be06140c090990d922b3426d86710c2607c410d44db819a298c13d8ad5010a293c12e8a79067628d4172839310b642643648acd1fba437c55880ef06be15ac2b2864f00fa194c2698c6489af0cec113427b81de0d7c30880cd09ae0e0413d44d781de0d7c308829481df003400d80ad01dd1156085808488070cf424e427b8b2e05b2077c7570ad61574077827b07520d542cf839f2036135c8b3861b0cde093c3158d2a84f709ec14ac0cd02e509ee077856b0306060413d85970bda0e241c2825905ba07741a282950d5e0c1a1a2c3610a021a6a16ed1c90ce6460a13dc0cd02e904de2778fd681df033403980ef01d225fc4c580cd09d610ec16e80db0fda1fbc4008861113204dc1a2817504f626ba1a2c0cd0b2e0d941cf8173071a257c9ac8cd715190b7604f895e81df075403980cd01de17b426d82dd01b6100c54983450651100e21d843d158e0d1612b817485bb136c06687ed10020d1416e8a4f140246644d94345952626e450384ef1d8d0b763f68801019a08844d78175137e09ee2cf824b135a26c4114c5091cc508861a291d481df061c0c09108819b13e4066836101de08843d88147230a460c23486690cde09ec2b2801508c6151428883cb080503be07780cd0b2e1bb4114838907060e2c170839b058b216c7ee89a712b21c1c9054229819a059411480ef072203341b085970dda13e431582c50f360e1c8c182e112ca256405c8ee3060e445499942c5819a165c1b282319326269c4b28fdf12b108a60778391019a165c1b086ed09f218ec8c2877b0bde096410b81650a6a15040a3838f12ca08c416e82e30cc60e6c114885b10c23f843eb82c5132610f432c862d13fa4a3456142c586c213e416283b685bb15ac2b2855d030615bc16e85930b1908c62b585650aba15bc2c986f881fb0a5418340ef819a05a44bb40cd819a11544db80ef14fa1bec0f884f901fa40d41af8a0501363b4c2ff8a7081fb033422a89b70df607c4077870306be091411880fd145a04b438ac37513c11c0e2b5855d0c3508c60668455136e03bc37d81f10eae406c1b280fd8bde)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5cc0028017001a091400a834109da21747f38c6f003617f448d8a21088a342a00dc85d1fce07fa00accc9134d0036010801707120e440028525019a00340c2801500361d64119815f23f600da020c5fd11dd00de1c8859b073621747f384ed0ab631ba010c731000b005c06685650aba15bc0c38041075200143e18171127202143ac838b031600841228362804301041d480050aca03343e187590aba15bc00b838b12722b4453c856b02be284c9138a92800b01041d480cd00421efc01b80a9000a1adc32340a9875225da010c017048a03344d080cd075200843ac81870aca005c1c5855d0ade04ac0c583390f42061400d8015001a08cc0b2895f132603341d4897712b217f429b885d1fce15c43b14041808240ec00b4041934e0c8c00b8245019a007c00b8041060a0024171802102ca02a44bb838306ca1fa41628398815300840b2812b0aba15940068185002a15bc0c3801b031608cc19c80a9018a27dc4f089ef13ea27641338a10818b060c0c2915d06f2216c4749359055e2a1a054c183030a274c502915d037d0106066801f00420594095855d0ad6186400b8565001a061400a856f030e060400d80410152062c1198141028600dc36080c51dea3dfc78f8ebb1ef20a040fe8a00818b061c2cd82b512b102a62ae856b0c32156c7294021800a26dc5028a7d12524874543401f8496005e0548251003e005c06280a9019a008452e8a6f14da28a45339079019e216c5318fdd13c5008606680c5003e00843e18323023a040c4d0839d09da0d042bf844307321a3c42d8fdd027e141c2978d1f21a6342c3c184a30d8619543a48ad8827f0e741a0839910ba3f9c0c64103803e031401080cd0f860c8c08e839d05c6075c1cd885b10ba3f747f38103068246b43c5868f027e0636571915f155504fe1a084ed0a0e14bc68f90d31a161e0c25186c30caa1d1456c411d818a007c546813f14fa24a4516811b86ee13b40e5410394762bb44f18adc80430334062801f002e02a4067811d03e1007e0108017018a02a406680cf003e005c054825114b9007e06680a9018a005c01080cf12ee005400f83a507520e8c0b3846d0206046c6fb82ad1b4504fe05480cd04a22a1a067c9a1057219ec1a0839910ba3f9c09f84b909e20d0414780cf033104fe1a0839910ba3f9c002842d088617bc347821b027e0a1c01b85ad22be16d2010c0a900420634308835d02e906360b9802184a202a200bc0a904a2008400b8174804302a412880a90042057c2b58565018a04ac1ae818d0c9e005c15381f7019a060c0c387c31bba395c0b981a302aa0b5c0eb81d50d0e07e20d1c23704462592010c017073e403a00bc2a7018a02a40fb80cd0306060400b8021074a075434382f703ae04740b5812b06ba06343df85711eae3a9c7e68f3f0af6068a0fccd5b1bba1c7c7288e5b0aee068e2d1802a831b1d641c3901a804303340108167023b0ae44bb40218306005400f818700420e1c16b82d90dea0472010c55d0ad6005c06280a9019a06340b481f1073a185c10d813f004208c44a3891f127624b42d48341241e1da20c6c0c50152033400281f10746167200bc0a9002e00da0afc12b06ba406a062c253015303342b585650aba060c2b7818d0b0e07ec1d283a9073e0e8c11b827f128e246c48a891f0ea20d2c0948375015211b40af901b129a37740d18223124e0e8495840a98ea2246c0068181003604ac6e18df70152243c6b280c503f2248a13fc1fb07460e7c1d480cd001a006c13f82b7203604ac054908d1ac90ade4ff8a3b0ad6157412b8619262e28da13fc18d0ade15742b585650b0e07ec1d4839f074608dc06680b913ee274c8b480ce846f35c46b9901a83f706348ec80cd03f6251c48d8929123e41e442e8fe705c107ee0c680cd0ad615942ae856f03f6281450e823714260adc51041fb84b206340668329071e09fc0fd8a2c871f03340c687e9056e099c3058398856f033412c818d04ff15bc2ae856b0aca161c00a861f04fd07ee0fd8a8713ee2bb43f4858883f745a45388aab22d20cb44f2418d856e126c0fd818d025a003400d83a9073e0e8c0b18167203602a44df8939071e283a0fdc2b703f6126e09680cd001a006c4a38a87143a0ea41cf83a302c6406c05489c7071f026c6b341fb856e07ec1c7892902c6243a1c7c1fb025a0e3c1d1816308da27344d78507096e095c4e0438f856e25da0fdc52503f62424292812d064f003400d8133015205d41cf83a320360c9c6b342b7871e126c15b839104b203343f48a3b23d20e7451e83990a0e161442d862322590e3e06687e909360adc1c88259071e47a44d3438f86d20e6442d8fdd0a0e1e0c3118585071e251a2c2c39910b63f7468f885d1fce13b43c5852f085a342c38485ef086219e42ee84411281126e066898b0573059400242b78a4a07ee0668329056e0ea412c879f019a07ec3f482b9128e2bb41c7caa509d610ec68542b9819a0ea412c81fb0fd21e7c1ce839910ba3f9c15c891b05c3451c49642b989da03341d4825903f61fa43cf839d073221747f3897f0876451c6858a2083f707ec49442b7875203344d082b7031b063449442b7819a0ea412c87c100ce13b44bf82b7123e0da42d542b7a44e257a13fc51f0c82111c3d291bb215622e482e8678846f27fc19689d2843f) (ReplayFast.packedGroup 6 0x3c4978911074210d4157894885270ae44e484f3154d05e67f38801264e0a4c410407b8a220b42021c47d2415003e4c0800f132a05e43d284470cea05e402187a50a2a190445c844700f615142e485bd22ed05e6021800f09ee0ab40bc8ae50f6244340078179088e2b920bcc2ad0086003c1b6832902f20fd44f883bb0f5a2b6c1938ab508960edc9a08a530a220cec24443b78ed60edc7648fec87770fd419482ad09ee010c00785450cea12f426c8ab514a60ee456d86af07760b3a1fac329055a13dc02187b122190eee8118ec908dd05e615684f70086145c2a287b102f10ca62238328873b028484b4327895211e2156c3271352268c156850f12b50ab6278895b0ea60ec41d7812905590b5e254899a82f3003c0b289c302f224f2021c2d7008626a218ec36906d6275a021c04312aa242c0bcc4370739010e02184b51335010e28a83290f4a45c429f81650086268c885863b2306118c35485ed00ee19049ad88b90b7a42aa021c4af0652059429f85150f4a45c438284fb0256128c1d583ad09e2190401687930d860c741c383350ab2159c0218f8f0b7a05e437f841d206e1a04772847301f60eea021c461077e010c7f743bb924a289c05c89da87471e9431d91830b1e18240cc88b88653003c4ca4327921610dc1ce83a285af128c25a847a801f0eec094800f0a1e0b5c4d183f509e60c9c2468954864f003c1dd836b0252143c16b89a30292440c3288391230e242c19393010a26112c90b885b26b20ca2246c4a3230e11ee257847b13350fd61d5800f0ea60ebc1d883bb0a1e04a442a886f086a10142ff820911f6459419442d787620ebc16b400f886a0f344d18435091a04ac1c883610ab626a431d879b050e1af48c185ef060e266c1d583ad0b9e003c1fa886b117e1972007c79b0756128c007897312da0b947af455ba30e12321e6c3ab075e0f32246c3bb0292440a1ddc3bb091a242a157c3ab075e0aba0c6c38b0319154e1b5842c879b0d0427883cc89774064175860289370d0427883d2891b10f41ce41218242151223dc36d130e11e61d883ad0a161b1c567912688db098c97543d387560ebc21e83cd8bf6210c8af43bb92b60e8e0b28954860b049c18243a19256013c4a7439d87560ebc95a84f30b410ca64b0824512cd0c9e09487530a1e0c9c19489030fb625544cd898712f20ee429b839b12da25841c7c2e304310ca61bc899b224e261a193c3ab07620ebc279809d10aa1ffc43792b5080e10f453f4323a102101a182c3b1075e13cc04e909685ff03ec7f642e18f5226a216dc7bb02d225544ca82d992161a744c042d789e217ec76842c581663f9215cc4f509e226ea15bc5fb1ab90abe2fd86b2855b1334154c7db19910a3e08384851102204c1b841ff83fe21fc7754287870e0632140c51d224908be0d682ff070608bc121427f86b61ac496242678a3e4b5211cc149026640aa07acce301f6098c1ac82f704820a6c0138c8d010608e40a180f4847b03d4081423984c60bdc1208d11004508de11b8f9f07a63ec211bc3eb07be3e3a11ac4ff00da11ca119c09d046a33ba118c1db044740cc110421b89e2260a105c44d09fe04ac1054215889a146427f812b0962112c24b820b878e002483283fb07fa0012104c3af076221420ffc4bb09721b1c24141fd85d20b9c5da41fb977e0b945ee41f989f21dea007c4f9079a003c7368ec90bda07e43bb835f0cc222b20fcc04f09f214543ac84650ee21794313816a801f13e428a8759206a1dcc18e88ad0d721aa423290b50b6e17a400741f186da0d040e984ed072e1c4438b901f1a3d076e2758982839f027c0f087d90d35072e27988d2839311f423c8f02838f218c43a885b1fba0db428384ed0b7215fa0e2c7a1005900362fd800c838711148ca41bf8bca0122002c005039d06f600282a88033001400c41a9800a18aa0d3c0050ca5068e0028726833f00142a94151800a0542028c00500a10666002847a809700140254193800a0b6a0c7c0050415063600283ba830f00140d44185800a08e20c1c0050411060600281da82f3001410a415f800a07220a1c005038d050600281c4827f00140e1411d800a06f208cc005034d040e002819e81cb00140c940df800a063a069c00502f103460028118819f001407240cd800a037a062c00501a502a600280d0812300140484077800a01da037c00500dd01b6002806c80d30014034405b800a016a027c005009d012600280488047001401140558676342a01bc06723d1007e0f0934a803702849449218802f462411e8fbf07d63a62006c4f10859001600b824d002e0334002800d128e007c1228a87043a1fa401b89f700aa02a457680c9003502a60c181850a0e0db41cc885b01923f748a18242806f1fa42468aa48037060c0c2838b26450036002801703060614006801b0152031401b8929129a24541cf824722ba246c474854c806f0014006801b006e03160068017049629f2054c005001a149400b812d121202a453e83a9048e058c19389c08153001400d800d006f005c122824b140a2a3428384b6803700340028525002e033400d8611074629f44948245140a12dc282917914e9006e00680170036092c494401b801a006c0028017048a092c50289e10043142425b401b802e29f400ac3a92075003600285250722)) (q (ReplayFast.packedGroup 6 0x427683b1075e1d4c283904f061e0ca44ad8163056225e2000c001130e000c1dd895503e6058c4ad89810ea613ac19441f39346000c1dd895503e6141c3a983ab07620ebc188898109d6149c449889510aa21c420285ef001611a42318e028623260421d890a83e725e418e8003077625540d281f3062213ac5508a4915360cec7868445125d0c764aa80030776209c4bc81a5062213ac5508a4906763c34220892e8623000c1dd850706220abc4cd41a5889613fc35e934101f6069467143178dee016a170c4210941000e0078003131907fe2f685012246002a001c2e1133607fc00142db8c7a0f3a149c51b08960e34054923f02c2042621184a0800700044aa82e10006268c14989550a0204240d389a8821304244bc42d788361282084c29312aa04244d482d706221424485842f062e0b6c4f8431781c21e644ca42d785c60ba44b986f5070e0fd423a905712b60c744f4410985260abc4d483110a12255416b833b02120b6c4f88317004a0e5c4ef856306390c5e43188750a5a10e44f342db8f3222e48c286c30d1e18ca084c95501c21e64084899485af276c6118925085e294a157c2eb12d90a4e0008986851f140416b4003801e000c5598abb055e29dc1478292855f24d4562800f15660a3c4f5838d075a0c5c55a87411499000e4d483bb051e0eec2768003122e0e344a182af125624bc1db893d04ce1d0416d4003879a000c4ad43cd879a266a1fac38d0dea4ba21e6c3bb062e0f3417182e912e61bd41c383f520ae25b21fac11712b50f36276842f079a217442f88631fce1f5443a8c6f0a5a17bc218843b14922a6c1fa864100ce1b0c33c85c50e390fd632088b9247e019c4ed43cd86820e4428d875f004a0e5c1b283cd0dea29a43a08a40879b003c1d2c7910f2a19043e3431789da0bac301886685c32554000800f062e26a417083a5079a2acc2c68a7a879b1d44276839d14ee0ca414943a5957e163454442e193460b841d243bb801e26321dbc43907990e9649a839d8dc60852170c2e1073a0a3c1d289eb075a4b8455a43ad839a225444f8fe70fb6153483c8a0d048a28ca1d2c6e3074247b43cf87f9074a218c43a81cd15350e9683c8a3087430e440078172873b003c54a42e18936003c1708ab3156a0a3c21d879f0a5a27ac44f92a90fb641e451942e18936003c170917b15910b8624d828f087614b444a889f1fce1f6c83c839d14720914170439d8dc6146c2a4879f23da275a194c3b1075e04a4284904e864f114c08780f11e5d0c5e18b883f0f2e2ab218bc82706c2003c1d583af107e1e5c56b8ae509d610e483785ef080a21c4373428f8a120a3a182c34100490b6e3de8924856313b43a883b1075e413c18a907c851f04a41d783b10ea213b4428889508b10006007898d12aa00040ffc4eb13010426217890a8007058c4bc4001801e26341d683b100021b0c0014001801e26341d683b10002000e34b902d112e20d2000c00f131a141400089a3021226a4001879713361b2c4b9879713361e744bc800f131a0c4417182eb1a5a25b2084c00f131a14141d883af0ea607fc4cd883f0f5e1eac4bc899506da242c113830f209d000e007898d0a0a0ec41d680e112b649bc1c3828f12e500060008973001e263428283b1075a0b6c24281070562256c0b1832712f100061948751001e263428283b1075e0a9c18283170ea2003c4c68551000600041d8854f075e052408481630ffa14a4827897911ae225418783270dae3f9c385876485b7003c16d898c860b003c182898c86531b4c4b9800f131a07fc4cd850526a225b41a38329196e25e2194c00f131a1d4428283b1075e058c18bc95b0252413a188c3b1075e14a418b889306220c3c42a432789da0d0418b432389da1a94433431787620ebc26d8315062e413a0d4c4fd03510c161d683b10a0a21e216dd02d112e14a216bc51f03510ae620f90f701bd0abe0b1891683ff0c1418a8478801f003c0ff8978855b1e6c81d41ff83fe05a44d4816712b6013c4d182ad130e1d44094840d0d8614541d883ad075e14344aa84f5099a0824409887b06e2120c4b9927d05ad07fe007897903fe0b6a149c16313d507fe15781ff13360804099816705262604093875307620ebc15c850b099a201c4d19329121507fe157832302ce12a44ad83ad024e07fc1824323855a261a182c75307620eb41d7850b0d8e21f215cc753055a27ac15c893485c32b7c8a38a1685b705a44aa42ad895e0ab215cc4370a1e13cc19142ad855a0abe0078978855b05a44c0851106520ab415c832712aa0ae427982af05b6242a157c4f3024e059c1d883af055e253c4a4893d122e1d4c864910b0a1e17bc1ce891c855f13cc0b383ab07620ebc04e840710ee21cc40391d510da0abc4fc850f15dd0abe0b3804f06090ab60b383291302255409384f3055e0b841d583b1075e2524156891721921d4c28785ef21990b8627983ab07620ebc04e840710ee21cc40391d5044221b40b3895b0a1e0b844d184bd12d90ca64c0843712150c8e1d583b1075e049c04e8322860b13e486485450bde0ca43a983a1060a111c4e143a18a1e111c4f8432987560ebc4e78ae509e6442c20284ad14450c9e1938437267624f2193c04f05264cec56f893d13860b6e1d583af0e1d0b461d281dc85731ed416d89a2855b) (ReplayFast.packedGroup 6 0x7487d4565a15a22922aec7a722e103769a191630cfa169405b80dd090a12322adc4ed0a5640c48a345518a121f742354549888a341205dc0bb17e9108e3f587ed25ee200418691d481772c0c00a842317c615245be836b244e2e4c05d8ba7001a1542281c50f06d600342788341085a110c1cc86010be6216c7ee914122c6169433e84e2817715245be922717260dac2788341093a0cb41db842d0a062fdc5b285ef0bf613ec5f886410f4a111c45c8679253602ec2a286c30b8a0e1c5f984a317920ba42eb4549a44e2e4c2a48ba702ca2d9434e855184922fc22a7c5dd0e8d15261db816516c91446095835919c6098c19b808d03be2292271c6351166126a26cc36d06d63172267c5ef04f90076457849a8003000400e44cd80021a420bdc00102f512b600087ce89370004442448d8002221a244c00121d5121600087cc890707b40a1447d86d60da461f4423802a2c0c5eb847d049e2fc40b4842316c911f65eb801508fa2c0c5d3816916ca2f8c24193290ffe3f84843827117ed11f600a8bd717e22e9c581816916ca13d45f185fb087a11f4241c16716f911f604e82de88f7173c38e4479886e3ab223ac5fb087a235432c830d06123fc2239c1e10d3511c680b8d5e88df1e9495b44618d1e1d8220dc7a120750b7e05c80d70fd61fb47f0887121ce33ba00acbef05be00545818bf517ae11845f8841b174e0924237441b88c22fc41b4907910c621d4238841b17ed11c6276838d25c21d045f9821f177111862308ba7048a11be5c9922717c511861b4857f0bf62f8a199c36719350cc61c2902f01170cc40a184e30666022a22cc283247d114e1b48cb088a3181404f88f111e621cc43a85bb0815100627f80b3018e030406b806d24bd0cc60a1833107b30ff404543af813e09f216fcbef002a2c0c5fa8401075e0f6416f8bf1243a09145c943af88022fd400a8b0317ee0ebc5f883d9084748741238b9288032fd400a84230801081e614820688472c0c0b18b65210e2fc490e8251172510065fa84010029106e10d8be2880313b45818ba717ee0ebc4e58bf0875f0ebc1ecc16316c90ebe283825517260eae220919487430d1c1794015802a05ca154c2a9113d00565f783a1075600545fb43ab87562c0c5fa8b7d174e00c45f843ab8742421c5fb43a197de0eac58183af048e0e821ddc44517e10e861d084ed07622e9c9808bf0876330fc4e58c58875f09541d5cbef04ae141c5818bf5172612dc5f843a198b632bc9808d1c872f19bc8c143519cda11c2194c5010cad0c762f7801a805b1b8401640bb888e02ea188c68f0bde0a1418e9180861f02342f641198a3e046216cc7970982046215ac2fb0bfe028490c8313250e4d8a08cc7910db604620cec351111e0bd4068819d24d50a261b68fdb1c35064e3cc80e0830f0da483840cda3ca064a05dc8b90c821b6c8f280cd030e176433c402f817620047f3802e8477216c44988e9072e116438b878a81471ea481d402f80020d3427a93270276457c06e802f0145082613182f70569071e000850f06f20cec1cc885b1fba1e0c3c085a50c3a15fc0e386930d3218da0f9c1c7199105be39f9214801f12d411d400182de0004099800f02e905be0b789a3061e000416c81f282df0c3c4d4816f0352148c4ad416f84121d440b789a2841300040b7845100020eec2778509075e0ec409384cd100e214c479816f0412357455391d51291082600083bb09de14241d783b1024e1334403813b041222542958401130105be144816f09fa0c440d3897886230c3c4d4428982920e820b7c16f0292266c0008133001e0a220b7c149061e00041dd84ef0266003c188832902de0eac4d4431186220eea1d5c4fd07561e741ec8e1308be3912187c42300020c3c100841b08a30d344d1441b80020eec277841b100e04ec18784230a0e0ec41d791a1112a14ac3a9812710a623cc10089a325ca2602187c001077613bc1d883af0ea6049c283830f209d108e4bc83bb00020ec41d791a110ba0cfc94b441f86aa060a14fc6b7053d106e00083bb09de049c1d883af0ea6141c266426b8dca456426c826b0246188431e863900ee4144024426b84d646f2206c75711ce47ac1ad86b109a2133c307860905e2033c192868d0f1a18f403b44078896310a202c36d26be386a1ecc3550f3a1dda1e9c45124d10c8631c8320821348fc225852302123bfa1e6c6f50a910ede1b49276875b1c243b243a58a3e0e9218ec08d01d217b218ac79701c1063e28e80a902c10006007898d0002255201ac797006a02442f1818e80071e1c02540018006000418a89a306c2167c4d443158002000c4d18507062a0d8483785ef13020eac1d784eb08720f6490a4315904e26520dfc36120de1d5c27f812b089608542269065235e1b740df4001861e0002188c4a7130d0c3e255899a85630e3408142af8bfa1cb2001c00300020ac418884ed0ea20ec41d789a912b6058c4bc890b06820abc2538505133614ac449889f10aa1f6c18a9079044e259c8fb8994855f261c1a084ed13020f4c4ca92e123d2019c973899b12da0abc4b986950da90ac6284875109da04a41d783b110aa224c0a4800f0a5605cc485844503e726a4843899480070c4428384ed0ea20ec41d7852b1126227c42a87db0252256c0b18cc912f100064aa80030776))) (q (q (ReplayFast.packedGroup 6 0x15d45a28b4300662cda140cb4716aa2d4c19a8b3884f303e427f835d0a4a051c0798278847b08f4671414d8a4a05cc0aa828080e3008c07f8071029a2c6458e8b1f03a62c8211ec0a7047907ee0fe81fa84f3037c0b9423d82e60c9c06f40d981b214b2013c0270515039e1bb8c9680e302942a540238a4a05cc07383270a3a0d7427f80f901ea494c8a68ce3011a0294054802304f2128c11e80df078e0c9486a8441054601c4039832a854716fc0c890b105450d4627684eb17d509e6225866a81cf039c292817306ca0d44901851d02920d74095844b09fe03e41da84a300121104832852d07fa225444f8fe70fb60f5424082791e72031c06f806d1e4512066638d0122d6340a1eac12b09fe002483283fb02661494229805b078a435437b827920550ed627f844b02560a041e3800920ca0ff403683b486a3055407c8115021e0d421b2c52502ae05ca197c66f0891055e07c84b1042a055c26c4279994230247748bc282af0d74095810f022a055c0aa80a904f201740529314865714b43f980da846f08dc1ea40338d2a00ca073c0e709da13ac5f580e709d603e427f844b0a4a05cc28e812b0eae139c1fe83fb015206fc229805b078a0a0425084a30d862f5468f8481120106fe25881be81cf03e4292817301ce043c1cf40e781f213fc225852502e61474095832f02c20c94195836509ce0ff421083c7004601b407344218896147414084a109461b0c64a432f81f213fc225852502e6147409592030182031c06f806d01ce0cbc2a482e108421b0c14084a31db62e8a2a5c0a701510f2601d85ec836b0f240da85c28a93108464584a109461b0c2ba44dd88760cec83844d98896082c645447d8a32322c85b849688a7461400586130f890f661a08d0a8777190c3ef43b1969610e45a7439f81be04541a8c0a905bb01741ec40cd819a095404540cd80323ffc04582471606006406680bb066613f433142c98a4a00640b642918a0e2fda066cb65077613bc5fb8ba7137a2fc200cc019011605a458185a317dd00660458019049e033404582c9011a05a4581829117dd0b2605d85ed011602ec00c87b3230a14048b381690cde0b742318bef05923eea148cb7d05222e9a00cc0190496022a199c3a901150b76045820101750066045839f1606022c06681690176140400c845306660ec473282dd06a10ec662784eb0761114e68d8d1519564c0462b43518b4214ac2758d08866715241dd8d1485bb224c7f0846b174d00661aa851f003103360b1808b8116033405d835122160b745eb800f08fa09345f1833308a62e4c6518b6488fb022c06680bb0f6212f21a8c0bb019a0b74611816a85bb022c06680bb22161ec48c291830c12144c22384f90a8a117c23185ed26b6152c16e801686672fcc1758bb8819b2c0c05d808b17ae03341a883330b3e40ec5fb433386da0cca1a8d18706c206340b284d917ee2fcc5be850f06a22ee419d82eb266e3f9426e8ff510b602cc07f86231fba482c36186c9253e2f221a8cbf302561d5c1a8885b1fba482c364820917910d465f985a9073622241748bc882ef4d0435e8ce301f615041a840cd97e22f8c5818bd70176022c2d585bd019a05dc1b685ac82ef2c0c5eb85c108fa49dc6188bd708fa2c0c21e80bb011613e42b8825924ee0d7c0349035184a17bc2dd40cd960602ec0458bd70b5616f421e84f90052166c066836d04b249dc1cc835f183e218481a862d1181033658180bb01162f5c2d585bd0b9603346188cb102ee3172066cbd70176022c58185ab0b7a13e406682588b972fdc05d808b09f2198c12c45c197ae02ec04584f916060964331845324ee30c22dec79b08a616b693b8b648b572c0c04585ad0176022c5eb8b030b5620fc5fb8bf309f210f41b090350bde0a1c5e485bb85d20e6c43087d7269116e643085b58fae0d4a2d5cb030b5616b62d69301174d16b60b28b7c8b5702ec2cfc79b17ed022e0458bee819f130406744cf813e133c8c1408b81162f5c2cf8b030b420db444f87db0b534d645c9408b84a6022a2d1c43b17c516860ed8be28b3f05d404580bb17ee16760c981728b370cfc19d8c2087630ec462e458784da18fc2f645858a0215f63cb80cc8117022c5f7445983be02cc311845881172f5c0458bf116062e4c5f1857b867a1114275809f0bfe15f490a84c5081621dc3ed88370af515f619e8895113e20c43ed857b83460c4c9ac4205835a45720d1c09f0bfe0812061c0c301f2068a045c245011515de30a860d0091100607081728117022c5f740f185ee064413180f11919022e0458bf116060eec5d38be317ee13ac4de408b811605ca199cb6524ee2f8a045cbef02ea02ec19985eb06be2c0c28083bb024a2f5c5dc8bf305d60e6c43087ef01f210040458efe824b04b417b819104c6223c078c1251a224bec0f680f100450cce5f7833302e915c66568d07076e30ba199cbf101760c54199830726824454671456f8b9617e432e433397922c0c22280bb06be2f5c199856f0676097417286a1085e217443088630fde1f5c43a8571174e10045f18eff242a03fc26384c90df21bb43e5870d261915c618a8bf28adf08645dc44938926482a00ec57d0039086e99490330435100e28784028ad70db493b43e188d63f84449850909d60f82229c36d08a50cce1b48332803b) (ReplayFast.packedGroup 6 0x1dd43078077033249a21cbc39717a90e761ad806f0eed0e5e21d8afe86c7301c8bd8c02855717ec63741ff80da07fa11fc86310ea051e255852c81cf0da41cb40238bf615fa004d1d90046051c1e58009073e2ebc073810906c632a49138c7482132c8c59783bd1669039e1e5851d01ce0424004c3cb028e0e74004823f20f2060442e8b9d17da20c4239423f83022c32004c3cb0a3a0024073cf391c2e4b9c11f4009873a051c1b483cb0046002407391e9055615fa1cec3cb028e008c1a88b0b17362fac0738d0d0af6302c9738c02828f051c5d143178ab6451c30284c51e01051e0118146839f2f545ef855b171d051e1e581471e7202cc5ea8bdf15fe073c5c7414781ce2bfa084c0e715f1008e011851d025a149457c831701cd008e011851d025a14940848147062f045c79c81750182055e0638316828f0f2c07381570a0e0da40a34109879604240118b9d068a2fb443087ef073a2c3218bc5010eae112c03683ed05c20c5c0ff402380460f0c5ea8be1171e13ac283852b11321fbc57f839d81ce027c1ce43c387862e8a084c10910490f0e6118bd517b6008c5c782c316c20426070810900110ef6283855a872f18142bf439596b62ebc15b8baa86c734345c4434586d24d62165cb8924322d6a11ac35b0d761dd20dec5ff0cb1061619e839482c3141c2fa40e7830a05840de823501ce13ac69182bd978a1b245ee4235879600240c28b8f0a4a2f840ad8150837b06145ea4171912a464444c416182e245ec0c2800907962e3c5f087530a0e039c8ca81bd17aa2f145d18b6109d6027c0f092d323062ed42f78160837b05445c7418582e200241e58185037a149411a84bd00660c1c7b8839702e9099e5cc90d3171908d61a882351a1a099c5f64235973606045ce41bd82e200242929234830b05c48bd8ca1079606148bd81bd09d649dc11a8d0d00aa2d649698b8a846b49dc2758b9d067a027c9ac907110ba1314438840b0bde45245b741bda2f62fb45c8935910b6218c7ee88751a3e14b436184a3037906160b8917b079606142758235030234345cd4235a2f608d4133d227181508d68bd83cb173906165f68beb030313b41ec4171879609620b0c25d068612fa0adc40102e905465ea8ba322d22f7a0a3d071067a2bda085c2e9174103665858b0d15ee226c58040799a324c9435a8048807300e4805405f830217b201cc0390791015e7dc815080130f2c12c810b0a320f2c12c86770cca05c421284e509be05847e792410b920614183803301660024339866d0ca214940ba8173116a056c06392bd05c2427402b834506c2118c19b81470c7e017a02bc6c3257a146421283fd09be3f3c1e584770a4a1f043be819900ae128c06c8c5f00f208d4347871b0c66236c5928b41057a2d1203cc8d9077a01e40ee40579ed63d047b68f051ec217842d38057078503662208f691ec20f7c06c417182c21074004852502e220b40ba4005889a00120c2c3cb04b2058433b86650a3222d40c29259059505861e582590cee199428c8525085610a41fd816104ce0f140ba8173071a1f0402d834484cf0f2c12c86650cee10a40c2c525041605d20b0c3cb04b2199433b8429078a146421583fb217619b4292836302c2019c0c287c082c30d8c1e5851904b2199433b842b07f60ff40fa852502e61464332867708561394214800902c205d4087849504ce1f041a28361215d0d8e1e5825902160f2c12c87ab0a32199433b842b07f60ff40fa8429001211b4105836288db14940b985190a4a0a0c10a81748213045c37a810888a734848b18377162d10661ea841906f20dd459a44218c5a3f121b2c4eb06c910660a683d487db1d7489443d596362c5c4de8b2087a33e547df83d11f4d0196032904887a71d5c27e9064876730245d689bd180109de28d8e1680bf22d41d98277094100f6225803d00be01e2031ceb308d21dea01ec03d1ad5017e02f806322490f3e5b9920b17610f3610d8c02825f04bc40f43cb84a2008a1dac48f22490ece270868b066d0e7e27684eb194d0b2e250872909310446222843b19490176088805d05950e7699c8f388007000c8c29183079e18340374017802e3a647ca85df0b660eca1b2c43913790cd628d917086570d9c5d04327888a0fb215cc4ab18650a8e28d83cc852719dc298428b8c263bc2140cbed178608845b74279888215e2011c023104908f619d818681e71d640f583ca8047008c1ce80f2829b14248eb40f38a4a05cc09580230eb2146c0a685010896139c07c838d047a0fec1fe80f3052607fc35c8198823b111421d8be6800714041ae811d0c92002c2bb800307a508f61cf8102829b149411e817280670534019423d80460e3409587590a36112c27f84e701f214941fe818f057202c412987c683f7111420c414d83f62f3c1758bb2815310ec5f4403383f62f12011c03300462c32019c033037e14940b985250066114c07c844b029a0db42808757004604ac28e84e707f60ff402d80a9078a10840abc4eb160105360118afe806714940b9814d02ae00ca0a6d14d006501c617c846c806700cc2928023029a09945328070829b3ce40b94071961a141c294889f0fb62c248cd8b3b03e22cfa019c0330256112c27f87008067053425180b30a4a008c532844b047a09e401980710d8615a425040338502)) (q (ReplayFast.packedGroup 6 0x14941e583c30a560f1c44a8899180a2c345ce88710fde1f5c1bf43c78a4a0fec1e584eb0a1214ac4498449112a3f9c1e381bd1ffd0f1e2ab828103560ea47e04297878e0a5a1fdd1d907e3093c00443df8876156a1e3c4eb0a56156c44a886916d90ece37e816c8317157c35686a3031642e42c343ab81b205b21bfc09f0bfe0d5620580d70cb20fdc059862318c90c5e1b3935885db1e6419a42b98a36157213cc4eb10ea21648a941a7887210ec5984161a43202849aa4063824e20148c7400980c600245d240d98a02069a004c0630012036427484ef06a22c045b181a702c6112c5f68b7b00b60584251847c82c309c47f0827881b30f2c03180090a322c045c8816117ce11144e5855117da2dec06c8109a43a04220b0c06307962e445808009210e2fb40b08b63057211042a842b982c62dea0b0c507075504260d48bea81b3058c5b140638866018c06c810902c2027c10d8bae84cf188c20583f718c9086e275831682c3042406c806300120584599410981b20f2c5c440d98012018c06c81090436099c275855102c60f1a133c00900c60364084821b22d2300c1618b6c843704241e58b9b09d6154410d816316e1086e5ac869d172d04260848b0b02c31afc2ad850915ea058c579410987962bda06cc3cb00c613ac00480d9021205842c6821b197e0dfc2288c7484cb21cc873421b8012018c1e580d90212076c44a8fe706a9058606c800902c20cba084d0870211058606c83cb00c613ac004877d0a0e14ac44988951fce042410d81610ab62eba0b0cfdd21a631cc0b08c6d22d60dec63582f504c639cc0b18c36843732f48a38c7082c3303410d8c728213042459940d98796018c00480d90b1a099c0b08b9d22d2302a0b0c4eb00c60364004858d04ce15441e581db112a2004132816302c1099615c84eb04ca2d6215ccc6323a9099e58683cb09d6141c1bb852b1a4622543618801042a2bdc90c855b162509968c7916916d903661e580630012421c17680d904ca113c275837703b6348c449889511321b0c7ee88010fde058c1ef8267231e45a415c40d985da0024843806301b10bb627583b304ca154417643b38012421c1e5806309d60ecc2a88161878e2dc206cc1630a5a225440083cb09d603640b08c91231e45a461a41618a5a22643f78895100213ac76d86c307be05848c79169184e466c61943df822e3ce43e980b324620f7c60d823118f90f7e7f38801265230648b58c0e82c313ac0b0821b1906466c64741619832058460840d9879603621e3d16917090ece1e5806301b10dfe65f914718e90d565d7914717110cbe8438bb0861f2e148a38b7085db12ac5c1429796b20adc5cd4281972e451c60141ab8bf617fc5cd406380120804031417185022c32087c6a30091018e0d5806308760992031c1ab052e018c22783770a0e00240b887b306aa13f481a8609083e1ddc35485ef0cbe4d5c3ab84eb0a4a14ac69188950d8621c4176810e852f12ac5d641ab886606aa0dec05b07a906ae00481710f66018c3ab84eb0a5a225443881ab037a058c19491830bde0c3c14b83f708162c342a8809f18750c3e0b880090f6606f48c184eb035646142f7852d112a21c476d86c305db1d5c14b805b07ee4404205826d88c60c3a0dec00902e21ecc03183550a4a0f2c05784fd206a06f41ef832f1d8906f6292800902e21ecc1aa84fd0eee1aa481a860f0c1201249ab81ab07961d5c2758edb0d86043e28c83c521aa05b4096837f021e045c832826d07fa429a0d5c52d112a21c4449800902e21ecc031875709d606ac09585010652460c2f781bd166a31d4832809f25f906f600481710f66460c2f7832902c613ac280812b0eae419402d83f707aa102c58b809f186d06ae296889510e200240b887b306aa13ac1e583fb015e359427e83d307e240d20b8c0090402018c2758171086612ac1d9417180c605c460281710fca14b429284490796018c0048bb1037a0f7c05781aa837b146444c87d70796058c02d81bd165a2d4c0ffc5ff06a505c63f2852d112a2004449852508920f2c004817103fe02bc1768c17035507fe0b1805b07aa2e020b8c7e50a5a225440083cb00c613ac00489bd02e20b2a0d5c3a91d8905c627589bd0796058c02d81710355016e3ab829707fa13f409583ed078a0f1c02d81fe837706ec64543d59fba3f8428c8ecf26860f54905417189d6141c2958519080205c461b44018a0e14ac4498fe10a323b3c742934307ab137c39741ab8a0e14ac4498fdd07aa114c74286230d86141c29588931fc210641ea80b303564d0a176cb1124322ca20dec4eb0aa206f20b8c5ff013e05c417641bd91321f5c5908c69187606f42ff809f02e3188c0b843fb87f6027404f8c0c87f746dc58743df8a722c540508b2c80c7002428d81a8800b04ac27f83b1052e0fb408a83fd0009011e0238062876312c426c41fd83fa2f12078c35d01e104961ab812483f707ec1d840578ac2015a14bc12b1059009e14b802682ef05dc25e40cf8f2e033a16cc51f05b103361e580cc87b31e5c206426b8f3209aa178c79705e104d6172813487930d24233400987920f6400441578eae04b441683fd0a32045c0ab8f3887b3110458043c9886600221e1c43908762c1a1dec4ed077901be3cc832100dd0ef61a084da80df0d6c1ce806f09a2) (q (ReplayFast.packedGroup 6 0x67c10588bb046a2404408934301fe17ec1d8835317b908d690586c3042a0af2105cfe11fba4d0c90580ff040f1b0c03d420597aa04cc4488aff26022e8c1c18207171e451c46188e903be0812103caff260209145d141f581ba034c1038be51992216c7ee81f5178e437c00c821b1992216c7ee913307aa082c5f441f583ea086e0b28b7a83eb2c04664885b1fba3f841a0850f1fca0cb49a1920b22c602cc5d280ff0d86188c94f41e982ca2bd206ec0d317ce2fe458380dd02ca2e0206ecc0317b62644196850281a7034c5f68b6f180a302c34e8b0c81a7086c0fa80d3046a2faa069c0d303da2f52069c75306da0d041038be512fa2d8c580812709ea48745c88cc9196a10b442d885d0d1e17dc2f88fdd100204e409d80e9011e03745bd812d04762e944508be30a16449c844878317d2169433e80d309362edc0f4825e84774a147f68be281bb0d0427a8cc910ba200409d808f012e04e442d8fdd1fc20db421685f10bee32d4287849301ba3f920fac1f517cd086e10d8be517d62f545f68b63178e332442d885d1fba437c0bc8be28437086c5f08bd3180a0a4c605421b83ea086c11acbdf161615ac5b6421b83da081e2fd84f106da10b20facbdb160e15ac5b441f1a4ee2db20f6caff0d3a2d820e9cc0b260a2f420cfd30517ae2fc4278834125420aaa0cecbf917fa23ac5ec40c5a306183c1908361018900468f680110dfd04460888b2e82831e64190839d0aaa0672068c6a90d72050203bc6ef01a201dc11a419d8c7a067a089c26303220d5c08940f985f2098c096819d0e6607bc95286a7028100460588639255247b41c6812d0eb21a043448667066e07d49208010818b067c31e8182808b1ac48f582f90c1e1824062854e804f0d5c096838505f2098c89e8045053a4a9c9528027018a03e20e6c439030d0676096873305f20644935419b840e021e04381f50023004477f40f781ee066a0cac00905910606147816c82bf0c248ea415584c60bdc851414386ae1d643cb86b123d6130430682f082273f9c40092de80d70e1c3ac835704c604ac19b81ed254e0bd497d819d05321f4c035905a821b18543b5860d02be41140a0406784c60e1409683e503da0d5c953806681f3120c82f40c7835a090a060c2f904c60e1482b92fb022604340a180df05b901b607c84ff0662055406380c101be01b4895416f8626068a0a3d15f0612449a033c2f90d624a9402280c50286415a02fd0df187a4bfc624405b8d8e3b6a004c05f01b22f54004805b1602019c1a884ef16c60bb45f384450e462fa40d28bb705d608fc1cd406780be03645ea83cb17220cf4580805b001214940338be7088a06540a3406780be03645ea805b0a3600241dd82a305da45c45f48bc717d60d9c10f8067176d016e02f80d917aa2fb41b6818107962c045c8833d0732216c42e88631fba200443a8d1f23321b0c5b1816f17ce073425185190896016c24b416f80be2fb40c083cb17222c0406c8bd5067a0db41cc885d100246645b1885b1fba0024292882717d2434c0b78bc68303017c06c8bd517d62c042208180839f0d041b6850703a607c411d885d1fba3f9c1d68d1e82df22840b9411586da0dac62a4109867a0cfc60940d987e2017c5f380d90b1a2fb428383cb16022e4425b820117d503661f8805f17ce0024292811517da0f2c5808b91021203645f584b70a12051e1468b7a8213017c1e58b91160204545f6851b07e22f9c0848b62822b017c5f483f117ce141c1e58b011722111425b919517d62d8c0b18b7b037a224c0a3405f8866073c004852500be0994146405f8012073c4508149062e017c08a821b026605bc602857b205505be0e780090436058c02f88a1062e045404f80c909d6149468681db17b62f140b788948437017c00481cf11420c5c08a809f09d6099c6028b6f0bfe465410d921884cf017c00481cf11420c5c08a809f019213ac292850703b6465444a8b6916be05be43885ff04ce109a08ac4eb160e2c34283852b02de227c57987db02c60c1457f405f862e073c0049203022a228406483cb071213ac2928af7172e2e345ce8373084e141c0ed8d230c46225444f86c918ca21c47f387db17320fdc26983fd031e0a5c0b18b8f001a02ac1cd8b9b17160b8c3588c1500bd0a5e1e58af709d614940ba8b59052e3cec04e90f0862f09340044305862e2bf2149c36700190a3632680c908920a32132c64301920a4c1464089822e022210dc2651005073e0e7821b16f213ac00483cb15ea2dc421d92271a1a15ec5c28b8705da2e0215cc33d05f60c4c0b0421b839e0024292830505720f2c57a8b7104360eac5c2421b9702027c21c821a860b073c5c3850707962bd45b88305039e0f2c5b88b810bfe2bd404f843b0a0e13ac292852b112a226443887ef0fae0d52182c43b232a2d5c095809f09d60f7c5c287b3230614ac2f7889510e2102c1fb83d2839f14940e7817285032f7429b8b98839f073c1bf85250756163427583c30a1214ac44a8fe707960a0418281ab09d6142429585b511310c1660380bf1731073e004837f0716142415c82a307760cd43cc83cb039e0e5c21d8b0b16121d043558afa839f13ac29581cf113e1f6c182855b067a301c0128bd0860b2e6c5cc830517190dfe292837f02e50f1e5cb921916d10dfe1fd850909d6) (ReplayFast.packedGroup 6 0x1965d18065175901765d1810b175901665d18af924ee2d6a012c00106be13e43cd9035042e00342c2835f09f21e6c3bb85ed08d203a481a860d0bde163c3478663031a01a407e802500b200cc28a8ebb1ebe0ffc7b8853f1eea017445d88c71fc21f6c1cd8bc516f22bfc1b880b917ae3b8c0cc841505a901761f3865c80b31e6c25e402597462dcc5d68ba105d20e6c42d885d1fc221041b880d50116000c5cf400d89f21e6c331816a800300341d48000801b003403e8b04801b0004006825100b22f9c5c885fd1602477c0124059800209442ab800d00b2017400682510aae05a42fd80af005647842a182ef15e500ae015809f013a2d62030c2c316d5016602c805d972e1afc0b48b6880b317ec0b480af1da600ac04f869d16b100ae57980a115ed00960b48b62801b0ea45858beb001a2e6c04f8c030356155c7698169015d0036585800d1816300c5f58247175e009421e850f046605a45b6400d98062fac585816916da1ea41c080a3175e0034012c1671709003605c809d0846478a000c0010eb200345f58c0317be2ff401282d3180e2c2c0158b8500b22e6c0d582b900b9016602c8baf076e01760b28b6c80b304b40b2888916da2f0495a82eb24a900ae6018b0b17d610f41c3802b173606ac19e809f0a6e09f442e8861175e20c43f7864d0346035c0ef80b3018d00ae5858beb18060dac93b8b6d025610f41698c07070e0a9c28a81f706ba01d45d780b900ba02ec286928d093a0164407830d067620f43eb8225178208ac2e3856f00560644311806124221e4a02ec35d02560b4c60383870eb209dc37a862300f2105c1cd833b05c62f04131905b20ae09040d8805c80f321843eb930880eb0e1c3ac81eb111219343fc856317820b3405d833b04861434162402597be300c5e8836717d62c2c93b8b6d016a2c2c5f5843d17a20d9c0128b9b03560cf404f935904fa216c42e8861175e211441887ef0c9a1fe420d838b0346035c3618c0703be0c6405982e904860684107402597a20d9c5f58b0b24ee2db421e899f048a2ebc05c8025180e0ba41cd87f10efe15b442d885d10c2023404c809300ea130c7f088390fae052c0f3856f0b8e040424284ad091a1b14130867f099a338c5e04025975e2c2c05c8367004a216c7f0837102962fd407f80d2804b2fac5d787a123ca0d9c585927716da02e421e841701560e6c1868bc105c60644671808d23c625143f5850d25ee2fd403c864501b90036000800d004a2fe45f2819d11ea1f6c83c8ba923f613c42fd853b179500960068025000101ee1b4848a80cb0bac5cf4025804a2f9c5808065012e2e9483c836910b621747f0807b16f603cc1698be902ca2d8c089808e80f702e4946814b17c603fc37a807a812f009403282d317d20e1c5f38b010eb209145c8921d16c6086c1b58537142221745db88310a21023e25d8bb680cb00945f38b0100ca2dec0798be7160201945bd8341178e0d9c1cc885d1fce20040478be902ca2d8c27a81390276357441084bb01d202342f7868f0dd22eda047cbe7160201945bd8179174a0d045e38367073221747f388010f4247b4361816516c613d409c813b1aba2084074808d012e023c2f785f70be21a3c3748bb70e0603ac349817a82f301945bd824501e72e4490e816516c501961a08bc706ce0e6442e885b108a3f840a4837117c601945d280b9093a052c25c80ff08861a3c0698be9043e2edc7f680fb02f22d8a069c7a109661b8c20980dc80cb3f9c5e383670a2a0d043ac864d0ff2106c5f482e909ee12bc0bc8b63025601940698b910bfa28443b18bb70d1e0bfa069c12b06ba03ca032c6c30e0e01941da40258eb2034c5839227172e00945e6838705a630040e28b8103ea04b40b2888916d22ef468b92b4838b489c5cb84f106820dac3038bbd04c607148048bab076e12742218b690a1a1a3c07d8fed17e1071609581c4804b00940f68b8083eb2eac1db816516d107b61b38165038b49dc5b4402586ce0d040128c010f42106c5d590790172127442d850d1fc22fc40a584b30dc6037407f8412804b0d9c278834105d2009436a885b0d1e1a547f08bbd06e22fc47f684d501f62da2069c34122be23cc47a8fd30fb641e406981c5048a2dcc57c92b502ca2d6a0e2c34122be23cc7e981c515ea2bdc90c816515e507161a0915f11e63f4c95a922716b2067e0b28b7081a717ec2788552801b00045ec8bd517b607b45ed8bd50bf613c457f843d033e2e3c069816516f209145d180b905be11d4046862304ee02ec946880b1fce00320cfcbd515fe05441a5841b1fd2173c5ee40d3826622441ae8bc517b62bfc21e85fb09e209145d180b905be11d404686231fde03a40698fe106e22f5c06e8bdd19c62ed40fe880c81bb1b8c0e240d3811a23a4006d36719c62ed2000c0d300022ffc5f08bed180a302c006836b016f05945c3400181a603740cf8beb17be2ff400080b5161610f41b6850f26022ebc05b8b9b0356027c9ac88f708e2216c31180b31fc23f749a1920b01fe1b0c94f40b783ea2c2a000cbdf000202d60b28b8480032c2c5f5843d17a20db428781f5173606ac04f853711ee11c442d885d0c52189405b80b51fc23f7441888712686482c101840902021b3c00041f5a60209145d7419f81ba034c09981f517b208144488bd5178a))))) (q (q (q (ReplayFast.packedGroup 6 0xd2400b882f229e026c58040078496013c3da90c90a8e163c30d85e302d217bc0578007006a2ec45b782c3173900d60158ed70c5a0b2c2da8802800f2e640308bac80070004001800717ce2f6c5cb8039008e00a41698bbd179a0d9c172803519462da201ac04705a62f340148bbd0f3605948c18b810abe00d44678bf0808f1e6c5cb8be709f230041568bab06d2011c5b4801b194617bc175903506b62ef2023cc01055a2eac3cd8b9717ce0d848c182870bde2f34174818510ba20c48c0809f160d00e60038b9717b62f9c602875306da00e40148bbd230e2da41e3900d09e61ffc40188010fde21740238bab03c204f40c240479fba3f842798029177a1eb41b6875309f22c1c90382e3027a0b940ef81e303ca2f340d68047170202245f8850b17020e0c10e836d1322032412184370c46072c06d8785009a1b0c36686d1017a4dac3f3813f0ae61222023c1ad07064d0c6af80ff016623347b38243063e012a01cc00717b630141b68b9717ce00e417d8b688073001c602800717b630041b68165170200e47f08fdd2686449c90580ff040e2fc201cc36d18f22e5a00fc67517c5005e41c8fdd03c218b438a912722ca007c5e38be304e62dea006cb59076e2bda003c259000e2f545c785ff15fe10f404f800d16c2486440187ef10e600e2006c007171e2f541b08165031a2de48c38be106f217fc5ee800d0032449c2da88fe801b0d4c0de88ba800f001c3d6800d002e40ec5f64017801a2e440038b01230e2d8c3d6802909f20db49ac8fd510b612e40b580c91fba480c3c186af059e12d41e083db0c46157c3dc84ca801b005c003804716b22bdc93b836d06ce00341698b8c808f001c3d68017015e00ac15a8af3087a3b1429f8ecd008e40ec0064047856a2bcc21e85ff00560db49ac88610fde1f5c06d83f30cb900f65c683711725005e8c38007855a001c0b2801717222fa45f68b7b022a14dc42d8fe11fba4d0c893920b01fe081c5f1401782ca005c5ce8b87161a17fc29b843d013e217401e8860802f05941b68017170601945b8401786da011c0348059002d01a6023836d00cb17fc2dc9358808f0a045cc8b0910ba21842ff843d013e00f643887ef00731f5c012c65d08120fac06d4017a66e0e6c5c582e904122e32003c2ad000e04245c88be916c62fb41b6839910b621747ee8801224e2f8c580918f0972160c8a08b7b0d9222845e34007801a0db401e8583000e480c0129359002e0e62012c0ff06da00ac42d885d1fba21144008831224e022c08b802516b22bcc5af833d03461b241749000804b13cc66a4017867e2d62006cb9d056a2dba003cb8716ae33ac5b84003848a0004003807917562f6c5f3800d0006301458381651702143c05c849d045a0cec17182191779000e5838c0106d213e428a80690f3618ec0708bcd17020ba405c8017101e3f8441e885b06160e4c0a9833b17e2000c5de401781c22e0405c835f206a18342c7812b251a052c5f880ff03321e341e9844b05ad00365d58bdb16d20edc5834007800201e41228001000e2e940068b01002e2fb4980821a802f2c040958bd506d22fa41af84f90eae1454034879b0c7603845e390350b1e2dec174860d01720e6c2b6885b0a1a3f845f1814b0332000c07f844b060e0b84771400d97aa0da45f48b63067e0e6443087d7001a2fb4316930b1601001e1228001004a001c01c8ba317c2005c0998aff2602224201cc0170072011c0f4843d00ca01cc82a82eb05d205945bb815516e901ce316839b10c21f5c32d85cf20a901960b28b72808f005c01c804726022eb403982e304320192039c36d00e9011e5848af904f60b8c175821915f500e66048bb1016e2c3405c8b0d06be00e41758177178500e62e7843d09f20e6c3f8877f10c2023403987d70bda0d4c2a18541008e17bc01c81d713d901e6357907e80eb0e6c02cc85b1fc23f749a191272416015e07f8207011500f65ee8b6b24ee2c2200bc2450f5a0d7c27c85350a86150421a805902d6015c096803d03ae005c2d885af009218b47db8fc30e223db2024cbe116de0edc586403d80ae173c21a87571f6a12a4045803d08963a5c01c84e707ba011c6938fa50b2a1aa41f683c50091015e5ee8b6b076e2c2201ccf931f6a0fa474b40178f5a0d7c2ef907b0c2a07e2003c0250002001c1af8e05048a0d7c27c90350bde1ddc2c782170bda11a421a812b09f21d5c25e846308b6005c29984e7081e04c40ec803d0032024c03a4017886a1f8401c8016800f00041af8e0500020d7c27c8777004a091402c805700f205ac28b812d06be13e481a820d0426183429f84f9206a470c21885ef0eee163c3ab83bf097a060c354846508ae103c208808f000e070418382c70b85001e00381dc811f17142d8865d054a22ec45e808b1fba20049428170800f23940dd81b3011600cc0038f7503923e0202bc35f09f240d43bb858f011e016421a801703b23efc1e885cf00ae1084604408f82d604b41af84f9206a18343bb87570a7e023c0eb81d5046e12f420a8307070a23b4160902e811f0164218851706be13e481a82130bde023c0ec803d0116024e04985cf09523f22049c7131811023e096835f206a1ddc0988415081e343c34181dd0b6615da03cc45f024101665d18bb106da016203acba3175a2ec45cf83b9174d) (ReplayFast.packedGroup 6 0x177433c8cdd0e95013e586804f173a0334839843b17d9013e586916917d900d601a8b9f20f2218c43a8bc315f600e60ed8bb6806b4b845de40118f3200d41ad80b1007218f4008404d86b634942c8404b895211ea023d157215101163bb90350b1e039201ec7ab008900e63cc82db00dd00d619087990282048c3798076804b1e5c012402d89fa1dec06881ef257500a64048370804b13041af91e505b215f4192802520ce043c3ba402589a218342bb876f019e1a3200fc17d02fe213a00dc34d06962d6200bc347069a2d72007cb5f0da62d92006cbd10da62fd2000c0250001002e5d686c7174d000e60386c717e9000600082530002093400180010052002c5ea8b91174a2c045f6800d16c6003c9408bea801f1ec40058b9117aa2e940148bed088e003c1a2885b1fba4bfc00f400d9602086c2018b90801700a40058ba317122ec457c836d244e2ebc00682fb16b500360b2800d230e2eb2006cb7317462ec41b6853710b63f847ee9343079e449c02b400b805200345c78be115fe07840058bdf069618142398161105e2d847f0816504e22de2005caff171e111c289809f06ee1d4c0f084f90f62151400b80af16c213cc1a481610016018c2f790350ee60d6c5da827508c611e200bcb8f013e04cc44880b9086e11c2006c029003600b400b800c805b005c5ce8af7065a067a00dc02d001a00b401583690052006c01a8447005602bc21b8ec4806b1ec40f8401b83c20da45858af3161a13e43d884f30036328c3a985ef027a40d41ad8afa805b0594014802d173a2e6c3d891830c1200d48c38b98806b111c2898b7115ee09c440889011fc2216c05c87b1266e4bfc87991631716022c3618623008e0f142ea81b5215500b6014802d067a00d401e833d075e17bc8c18589181500d63d88c0b0b122e12016c4fb16161ec48c191850bde144c223854504da09f2014c02d17aa2e445d28b01005200d43788b7a806b1d4419e81e10f4a02e401a885b068900d615992f7070e2f1a014cbd5172201345f587a5032603141d18b7b178e006401c88cf1fc22edc42d8029030a0ba45f4402d805a00d45d18b89244e2be201ac02d0ea21e9401a8b8f15fe0d2c0f08473105e47a42378b79070e02e41598bc4806b01340168165002e2dc42238034805b00b45c78ba3009a2bfc04f8bdf03260e8c5bc801906ea02e42868437128900b60168baf1712012c026c6f102d5012e3d28193018a0e8c5b98ba100320dac1b888cf1fc22e7c42d802900ba481a016c6f10059011e27c839c805b011c016804b173602440b5404b808e0da40b5802d0e0a19440488b0b170a027c05c8437128a0d8c2868018805b1e9431e802c808f011c5cd8b7102d61e9406283a3171a006446784bd1715011e0b587a5068a216c7f0803d0072022c24f83a31616301c5e88437013e02e417487f0807b2e142678af480730dc49468afd018a2c2a007c00f17d100d63d2907910b611bc7f08675070e00f2001c003004b095c000400b81424c7c90c400380060934000400380062f645f280011752002c5fe8025006a2ea45e592e117fe00e41a084f106d20b9412e80ab0dbe216c42e86990d263f7442287191fce437c3618c6f17de17cc10a84b116ce09a41f78ea301fe03b4075809502f60aea01acbd9002e2e5458283b700da2d9a012cbd91752009401a803997760214582403597962dfc01a8bff01564c1442d8bef0962101a01ac75117962dfc09a917b010100965d48bd916fe4a645ff832d1609005e278807a8017000c5ec8be5000205cc01a8bcb002e1eac1b4803917fe1d4c00581e1067a0da4172825d004a06145b3885d22924b444188841062100e618a83d916ce03bc5dd403597b200d43388174806b09ac5ff87530f560da40228b9517760784012882716cd009627980a1027a328a00bc28b1729002e5dd92d323d60c745b3400397b22f940008b050006002c5fe922704922e52005c00317b22fec0008b05010a2eec175817302b22ffc1b683b9266e2fbc42d884511422f2c12e86c9057d000e5ec8bfb17ca2c140428bbb05d60cec5d48369072621747f380030bce2ff2001cbe500022c140428bbb17b20cec5d4836917f60bac1c9885d100208845b3885b1fc2000c5bf819317fe002c41d8bca80172f645fd8be500022c140428bbb06762ea41b482eb07262174400822116ce216c7f0800316fe064c5ff8fdd25fe055c5f74003800209c42ce8bfe800300040018b05075201f2000c00317ca2fe40008bd9160a05d40b991c7010a10f45dd833b002e0c545ff836d0732217443088710fde1f5c0128b95006a2ea41c480c903d6480c06183e501fe038c5e586850dda002c0d085ef2452090a01ac33b062a2ffc1b6839910b63f7494281bf17dd009621e85ff013e009200bc00317b22c1403e800102ea2fe45f281730b9a2fec8c68757010a0d845dd833b05d6005c5ca839b10c21fbc0368bcb006a17b404680a7014a478c0598eff031e03fc5f786cb0df100d60428bbb04ba0bac1cd88610fae2174420833b01d20a14347800b0bde0d4a00bc39b10c21f5c42e88310a4610f42ff809f0346196422c87f0800f17bc9a040038002000c12890c90bde001c5f38b9704962eac0f0816916d20d240b04007840243242f7804f02d2092c0038b91174a2fb45f48b6306ee)) (q (ReplayFast.packedGroup 6 0xf2c04580370a4a05d457f8bdd17aa047487a88990fae01245ed87c717be02c431188ca801f001c001852502ea0c5401b838d0a4a00941e58125019a14141a88aff17be2f6c08e8bd50a5617ec44a88991fce1f5c3b088cb0d1e188c3fd872b002603dc06f8103226a132c45b400d894e0132003c011000605248158039001a141c0b18af300122d8c5b284eb0876003c5b592ff000e0f5a007cb63087613ac0048377129617bc1938d2316d200f40074039801a2d8457f8be100722f742838aff00122f5404584eb0876129c1eb92fe8073140469292d30bde0c9c5ed400d80722d845ef8be109da01445ee8009001a02ea028c37717be13b457f800901762f540a8843b171e348c36186d301822f1201cd02902c600e2027c54d15ed00e65b68af300722da412a8b5922d22d8a01cc4ed13962bca019d0df1789009e5c7854d17b5004600180270066004401c935715fd00e6019852508aa12f2008c033001202ec0088aff1602007658586bf04aa2bda008c4a50ca20ddc28384ef1a423b6c29491970c5e18c43668895100200e4008850709de14a444a8801232e4ca400e403997364ca45c8403386ee141c00484ef00722f9c5838bf1006610ec8ca8d23172e1b4c3638bcd00ce300201cc9cb137a0f0c580403397ce0f34583402797c22c345f6800917ee1414277843b0a562254400932902ba302a00ec50709de14a444a8fe71a421d4c093834d00a61d9436c801c802309545ef400d894e016a005c4a7174d001e2538b648007000c5cf800315f2000c003800d002203345d684a707961d5c00580370e622eac21782e90065002e5d8800b174a13ac2ba4011872200945c48731175a0e445d8836d26b2216c7ee9127034a022a006c003000e00440068037004e0334282873100720d045d582f3174900ce0788ba0804f00341c88024801b00340668bb1094e0db4363839f19290036013800d1761009e63984ed004d00361b6833d073e0032013cc73039e31d2008c007175a000e008800315f500460038003177e0e440088027019a2edc21d8cfd00da00ca013c00306d20e44004808b0a0a2e2c0138bb680232efc1b48011019a1414253804f16b900d6004808a80232d7409b8b8a800700d400180070e6201241c8836904b20e440088009011611745848b0d16021b1c2758c94809b1b1c64a4035806a000c3988049a682085c6714035800e000c398836907220024045850500924d0407a8ce30bde023413e8b91006a2e32024cb9917d2009e19e84eb07c5000e398800700060da401380cd0796141422e8b09161613b40e783bd161a0ba40928afc804f000c243800706d22c2458584ed001b14941cc800910c6005443a8ee68007001c398800d00060da406685050796009c01cc0cd01ea301c5f58bd1006b10ec777400d80060da40048525002a1414006802789da0d04113907d203a129c01b8c08804b00dc12c400d86b20e44096852501ea338c605838d006e0e943e385670ab202c48138c2900a1000e1b4800d019a0f2c1a88025180e000c065400d86d21494004801506a200945f5800d1735009683981cf0151008e3698d22801b10ec6864007801a008c0038b9f15f2009406680670a0a2e945d0921506ce224c93b8fdd16b6437c18a8bb0804b2be45c4857b1749001e011800d0ca2001c0128afb16020f0c27589bd161a0e340a14025800e008c0128023000e0d7c0068027178616641934027819a14141c8802717da4854024889f0fb60e3c1cd40278ca214944e5832709d217bc0264007804600341c885250072001c5868af70a0e1012003c007004e2f0a003c007064e2e740f0827d079202346718b6e8047003401a8af916160da40118b00806b00342228035175e2e7c0f98bb100ae2e2406680f9065641ca02bc39103e62ec42768f5b096e0abc1b3850505c62e841fa808a806b11141b48035178213b47ad9073019a2e2a01ac369088a00d4066907317d649dc5b686b701f6160201ac369088a14940048351002a14148398187067a2e6a013c4450a0e446c14485ef067241ba006c035001a2ef45d58c0306d22c1c1c88be700120f0c275927701162da4282831520e2301419e864b172e1b4c0338bcc801b00343d5802715f64b4c96691eb15e62bdc58085ef0571009e0138b9f06d20e440048bb7011613ac21d92770a0a41c45ae833d0ce22e2a013c3910a4a4b4c0ba400d96162f045d7836925c2302c00680f50d6e2db401384ef1faa2e6a006cb0b17d600241a8843b001a192a027c4ef0e4900e63cb815a806b00d43af852500722ef45d5807106d2018400a4039a44200e457c8bb10552013a01cc03915f6015c02ed20d113d015e0389221161a13b4661920080730da4910907910b6218c7ee887500ae00e45e140578afe17bc30e868f244213b43af83910a4a01c400a850520e614a4218843b09462fb43c18d1f0c461b0c02b4035806a2eac5e6836f00ba0186810907280bb0e440668258806b4b8401a834109da2bf45e98d0b00b310ec5e34035a5c200d45d8805906ce0d04835405995f2013e0ed8ba4806b0d9c01a805905c6013c30e852f0d1e128c83c885b1fba347c361874b0ce61d2202cc367068213b43af83910a4a46b435086d50bde216c431868f1fba21d402785070f06347c900852b0c461b0c251843100af) (ReplayFast.packedGroup 6 0x6c0238bbd00622bea023c509068e011c01882f31601011e6008b0722d62024235401b98062c2c033801a8053011c927858d000e421c049805717162f045ba8bbd177200a45d94057823e421c02b8b8517022df428283a116f5015e843809100ae2e5c0188af680af0d1c3a883750a12421c0f085d100ad024e5d58b73175e2e845d38b89005300a42a6405797e2015c5e6409186ea2e6c5fa8bd103c20d0c0838da500ad011e8ad8623210e3ffc0048007008e006403a808f01220c8c60080311705011e0058b8b15f6011c5ba40919736011c5c2408f96160c8c584408d800e2bea044c5050521011e23580b906ea011a02bc12900ad01de03b8b8e80a30d1c028406589d62ec45d680651755021e2758c01039a2eb2042cbbd03e62f02041c1f31799020619d828880ff00245f8806907422fd203ecba517560e845d7407b97aa2e8c1b28bda80f32d8c5ad8b6f06ca2da203bcb93173a0ee45cc4075974e2ebc1918bac80e72e9c5d18bb1007e2e8202dcba717462ec41dc8bac808b0da402d402d86be13f4022810d06be00b2038c00916f901be0048bd680d71f94000406980122f8a033c3510001019621c8936809312ac21f850511c20122031c43b0a5a22643eb81fe80c3112414a405b8a0a016a02fc50509d648547738c6680b7129c390405180a2451a025c43b0095010e47d880b112a010c294405784ba0c6c1b840518c0a23a4029804f9fc23f74021c0432685012e111852a80930b9c365804a808320c49609148807f437c7ec80aa807b0d2c020403997c62fd48a38b92806f04a429488931fc222541bc8d21192a357c9a186d90bc21694366847f0936413c03f83f880270c3c5bd40078a4a004c0b9826f0496001a019c03317c1004e009847704de001c01b8ce301ea480c12286fa806f09bc0038525049605d2017cc0718020bcc5f44013801202ec19984bc800f001c12b8003001600dc003802f00260c0c28285250766012401c837b04c600fc3ff8893053e4d440748c2b0a5601949938af300362da201cc0490a0a00f47f0889300c600e2024cb8115ea2e1408d8b868027421c3d1852524760c0c28283b302da012401e8fe11126014425186b701f6004c3a740498a4a05b41d983030a0a2e0457a8b85096e2dc435b8ce301f60844150402f800e00dc0058003009200bc12b82f506f6098c02d803f11260184027815500ad013e5b78af326022da201fcfe11ce64a34586402f800e421c0248007006e002c001933105ea098c1a7850500ae224c44a8fe1007e017c1ba804f251a053c91681f7120e2c1c5858af3020a00ba02fcb8522422d5a01fc2f504c60d3c095888f19c603ec01f8083209a064405640518a5214b42768064809f224c44a8fe11fce4a34583804f16150126001800b006e001c028806700be224c23b850526ae012403481d309da14a477380a908b901a65c1858b1709017e7f08fdd007a017c5c3406780b600f47f0889302ba012403284ed1dce30040188b0880cb300c2228b0a80c713ac1e1852a80c3141423b84ef23f214ac80e844508b9016e5c08b8315ea2e1c22284a71df64a12028c007210e000c01b8007009a002c02b8893112a3f847f3803d17022e145bd8051056e02346718b5680af0d440248ee703f501465c08b8315ea2e145bd8445094e17ec13c88c506a5013629281808093141487a852b09da301a01ec37108d62bf201dc4eb001900e65e3930517d900de0018194804b07842b2854c803711142a84015834e0442005c00b173d004e0e882a08017001c009800300162dcc8438bb10a4a00245d3930517424d440b6400b96e600245d28ba70a122eac181921511263f841b88ba106f6098c7398bb104fe1424128800a8027000c003801316e606545d68af9174a10ec2cb832e802714940ca8b73175a2be45d58ba50a0a047490a84eb0b2e224c44a8bb11fc23f9c1b88ba103022ebc00583950bf6118403540118a12002e57c8bab171212dc5d74007a3b2000e0088003000e002c57c8bab174a08045d7869d2071002e0058009174a2e9c57c8bb1175a13ac0d38505094e149c44988951fba20040b1912702be2d6a005c52315f22eac5d6844500122e945d3800b09d6141429388951fce058c0d483948007004c8438013000e000c01b8c928027001c0088ba515f210ec0b18b5b1762141c8ca82551711004600380031745003e277800e800f001c57d8007000600440098523176a2d748438bbd176e1a740d48bc0802300440038015177e2f0c5ae837709de00240068bb8802b001c001801382c62ed2008c00700062ed4008820115f62f0c5de811b17810046003800304ae2ed2007c44511a5001e0038251001d001e0038037001e0d3c0b180130f3a0e9c0088b0716162bcc57b854d0ea2006c09381e111e223cc47a88331fa619a4993818901d2413414d8afd04b60dbc42b4011801e001c009879d006e00940b1801117362db460182c317d50046292801b0076002408e80150a0a129c00880bf05e62e42009c00f0602001c058864523da003c012834f00720364009403b98022e6490e8b6a80730d3c13180e5032e311a012c34f0a460e343ac858d24fa1e8c96d80b10232191404385db028a065c168812f25ea00ec15840138b6e0e34096819a80232da48cb8b96801f001c001800f004a))) (q (q (ReplayFast.packedGroup 6 0x23401f8afd00222c2c00a806d15e900560028b0d011a241c001821d038d0046002800b161a2bfc1b68507001e2bdc4138b0726b2218c43a92151601003e122800280170234001824b00120064018803715fd000e00d80110006003c0244003801600540078003000a2be40b180091746016c039882700da2ebc5c4922717490056008800f002a012400dc00f15f10056008800f00162eac0b1800f00162be42228003174601542758ba48023011c007c01b04ae0044007800b00060054277823113962f9a00ac015000a01e2008c01b002a003c579837700122c040088b03009a080400e401b904a005600581630016006c00785070006008c276801500da00e4220823c80732f548b48b8e802b002404583770a0e005401f805904790056004808b17aa00545e240238016000c007801b0082008c283882700ce00e2020c00901160ddc283803b077201042758be880772f5401d8bdc80732f7c01c8bea80832fa45ee8039887608f2011c00f0a0e002c001807b00d60cec144823d09d62f9a00dc01b15fe00e4005800f0006008c01f8afd00da2bdc0738b00806f0ee458440238016058c01c800f06ee008c02b8b0a8047003c283800b00062bfc0408b068037058c005400f801e002c001801b000a00245b78bed161a0224025401b800a13bc2758c2c801f00140058003001200642828bed161a13ac21d823d0471002e0058b73001e3ffa00ac43b0045003e0058015006e010c007801b16f645a45b8401b802a002c01b8043001e0ddc0388b7b00362e145b884eb03b6078404f8343001a22540208b82801f003c5bd81db113e1f6c83c825516f1003e5c28329019a0ddc4138c89001e310401d8c44801f003c2758c4b0772314a007c3770a0e003462984dd001d010e0058044806f2bd4005c00b1ffd007e28480428017017c00a803715f200e4328804706f2002c1cf8ba5175e076c1a387530a1204a444988951fba013c00f8fe70f061e0402987650da21b342f0869909c500de01c803708d63f844498490806f018c003805f15f600dc5858b0100a22bda031c01504aa476202fcfff002a209c02f806300720de45d6803b1749018e023805f80be0f84034801500be00dc235881112020f8441392ff17d1017e1ba8015006e015c02ec0091605015e413804d961200ec580404980162e941188b5a806f00145f68bb107c22c3200ac015006e2e02022c005170d00de0028015170e2dcc1b28b7a8063001458640158a1204a40048031008a002c00a80490ea21d7c2768347017614ac44988951fce1d943b386990d2601341bc8d230e86013c36c85a50bc200dc24483a10dd50136005800519520e8465d4049808e2e9400580090462012400c8c1e80930de4275800b0a1200140328baf1756135c100807a808f00145d8404587c201149808be6808b0f840028bec80632be4008c005161a2c1c1b28b00800b001c002400f808a2d0a002c047001e0014018800300222edc57d922704922e2a023c031002200140018159178100460038005177a003c0088005048a00f65c58afb0af62eda007c00f000a2ed201ac05f21ea314a014c4eb176d0046002800300610016014803100224b840078035008e0014024803d0a0a01345cb922717cd01360238049007a0e8425b8b90809300f4023803100220c5400284ed001e149457b8b07055e3d6c172836915fa47ec57c403d807a011c0188011062a00145cd8c030af62faa023c03100224b840188011062a001402480cd09da141419d806b008d012601e80cd0a0a00c40088315000a300c222833b00ce011e0c3824500f900f60088031062a2c2a002c03d002200c43ac8004807b003c018801125c22f6c0088031001e022c2828315005500be25b8b8e80572f541d08bde802300a4018802b0022003c0c98bdd06762c240078bdd180200245f4808b0af614145cc8245010d00ae01480310022064c007802b05d600240358cfd011500ae01880110326003c57f8bdb00562e3c016c06f17aa129c031402b802200c40078bd503262f6c06684eb001e00b40248bc4802300ac01e834709da09bc00783cb019a0044282832317ba2fa4017843b049214ac02e8074808b33e41f08c4c807b00ac01e8baf180e003c5ef82eb16160334253842f0492300a01ec02b001e2f7c603833b019a019c022402b8056003c01e8bdd16122e649138be8807b00ac01483230073002400c4031801e4762015c00f17be301c175839b10ba218c7f388750012019c77380388053003c4124025800e2f045c58bbd243a058c5ae4021800e2f045c58afb177a00845ba400f8496003a00dc00717162edc5ba822915f5003e007801b0a4606a200dc04d001d005e2828c030d3e3002007c251001d00460478afa801f00440b19087001e005c5d58b5b1712487457c40178022000c007801b002e2d6457b869d1721005e0088003001e006c00380170ea230ac2fe854d03c20094474802b1602477c22284b7007a1324282862326de2d940d786f516bd006e0038017210e2e5c5b48b07024e07843a890872516466434a87ff18024dbc3d192ed1799003e0088003210e300c5cd8baf16da2c2c09381e10686003c0e191990166131c28287ff1dfe2fd49b7811717a1004601487a3210e00c400d80108063001c5c18b75170a0c8c038401b800e) (ReplayFast.packedGroup 4 0xdb428380071a461b4c5e684d717650046005800900320074002836d000e004400a833b0732218c43a8490802300b40084015807a2ef2008c00507224762002c005001f09340014005803a001c004806b003200145da816316ea165c1008bbe800b003c002820117b50016007800b0012006400e801f002a058c002803300222f5200ac00900320d842808757003a001c095800300620df43d78f3b230a00540c5403196f24c145e2401f801e002c03583610eae007400f802d02c6000c1c1800717aa2e3c0ed83430bfe225444c88310fae068c32c85210192077c3118283045d00b60618002803f164c007c009003201ac00e800f18022f6c2cb81631701003e00f800f02c6002c004800517ba00b403b401f8016002400c806b003a007c011803516f62e0c5b8889509d600341a1883102dd008e0018379049600ea00fc0030012006400e801f048e2de200fc00306f2091c01d401d800a00745c38239000a000c00f824d1809007e0028bed0016000c2bd8245173900760a4852502e6006e12580028023418c0ed400b80ba004400e800b00362bdc0088005161a000c1008b0b09da007c7f3854d049e2c1a00ec16315e9006e0088015848e000a008c05d00222c2c2768005161a2bfc1b68003002a2bdc7ad824d160d005657f8005161a)) (q (ReplayFast.packedGroup 3 0x5417e8017000a019c00e850700d614ac44a8fe70026019c283806b0a56224c7ee8009000614941bc814d22c614f40598623036e06e40304017800e000c00b82471769005e0018005003a141c123802b17b500560028067003a141c035852b112a3f9c4498fdd00120064003801f002e005401580230027058c009401f97822ef45db8147177d00560028009003201ac033801d0a0e005c128802a80232f045de88eb176d00360128020800b0074002800b001200640068011104e000c5f484eb087634341248b98801b0db400383b900520032008c00b00120064002801d000e01ac008801509d62edc01f8bc6802b) (q (ReplayFast.packedGroup 2 0x5c004800d001600742838005002e00446018b9707be2f9a008c01d000a000c00584450a0e01fc28380670a56224c7ee90df17a20e845e34007800e0212004cbdf005e2f6a001c005003a141c003806700d614ac44a8fe7000601540084003800a019c00e850700d614ac44a8fe7002e000c0138bde8007) (ReplayFast.packedGroup 1 0x2006c412800f000a007428380030012001c005803f00fd002e0418bd08013001400e85070016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30737 : (runProg 6 (evenMask 217) (s30737,get4 s30737 0) p30737).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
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
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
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
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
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
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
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
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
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
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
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
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h12 h36 h64 h72 h76 h80 h84 h88 h102 h103 h106
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u100 := (R u36 Z1818 36)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s30737 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3452,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1117 u24 24),Z4318,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1940,(R (R Z5051 u12 12) u76 76),Z1940,Z1940⟩,⟨Z2751,Z6540,Z2751,Z2751⟩⟩,⟨⟨(R u65 Z221 65),Z3724,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1327,Z4540,Z1327,Z1327⟩,⟨Z2209,Z5451,Z2209,Z2209⟩,⟨(R u113 Z2921 113),Z6841,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z524,Z3885,Z524,Z524⟩,⟨(R u84 Z1450 84),(R (R (R (R Z4742 u12 12) u72 72) u76 76) u102 102),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2365 109),Z5751,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3050,Z7323,Z3050,Z3050⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4087 u12 12) u76 76) u102 102),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1583 93),(R (R Z4933 u12 12) u76 76),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2530 49),Z6192,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R Z3234 u64 64),(R Z7732 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3498,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1161,Z4366,Z1161,Z1161⟩,⟨(R u103 Z2021 103),Z5121,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R Z2786 u102 102),Z6584,(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨Z267,Z3767,Z267,Z267⟩,⟨Z1357,(R Z4611 u102 102),Z1357,Z1357⟩,⟨Z2241,Z5531,Z2241,Z2241⟩,⟨(R Z2972 u42 42),(R Z6873 u64 64),(R Z2972 u42 42),(R Z2972 u42 42)⟩⟩,⟨⟨(R Z562 u76 76),(R Z3996 u72 72),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1486 93),(R Z4783 u72 72),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5864,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3080,Z7522,Z3080,Z3080⟩⟩,⟨⟨Z936,(R (R Z4114 u12 12) u76 76),Z936,Z936⟩,⟨(R u80 Z1642 80),(R (R Z4967 u12 12) u76 76),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2578 49),Z6288,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3296,(R Z7767 u64 64),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3564,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1193,Z4423,Z1193,Z1193⟩,⟨(R u36 Z2048 36),(R Z5238 u102 102),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u103 Z2821 103),Z6648,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u103 Z341 103),Z3829,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1389,Z4688,Z1389,Z1389⟩,⟨(R u45 Z2301 45),Z5592,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2994,Z7011,Z2994,Z2994⟩⟩,⟨⟨(R u80 Z709 80),(R Z4038 u72 72),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1504 29),(R (R Z4850 u72 72) u102 102),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u80 Z2480 80),Z5996,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3097,Z7580,Z3097,Z3097⟩⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),Z4174,(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨Z1765,(R (R Z4989 u12 12) u76 76),Z1765,Z1765⟩,⟨(R u113 Z2617 113),Z6396,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3313,(R Z7811 u64 64),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3617,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u29 Z1267 29),Z4490,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u106 Z2177 106),Z5304,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2869,(R Z6747 u64 64),Z2869,Z2869⟩⟩,⟨⟨(R u65 Z440 65),Z3863,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1412,Z4716,Z1412,Z1412⟩,⟨(R u109 Z2323 109),(R Z5679 u102 102),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3030,Z7124,Z3030,Z3030⟩⟩,⟨⟨Z776,(R (R Z4063 u12 12) u76 76),Z776,Z776⟩,⟨(R u93 Z1536 93),(R (R Z4910 u12 12) u76 76),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2512 113),Z6080,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3179 u64 64),Z7697,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u29 Z1044 29),Z4210,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u36 Z1829 36),(R (R Z5011 u12 12) u76 76),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u49 Z2682 49),Z6500,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3460,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1122 88),(R Z4336 u102 102),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1947,(R (R Z5055 u12 12) u76 76),Z1947,Z1947⟩,⟨Z2762,Z6548,Z2762,Z2762⟩⟩,⟨⟨(R u65 Z233 65),Z3737,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1337,Z4547,Z1337,Z1337⟩,⟨Z2223,Z5500,Z2223,Z2223⟩,⟨(R u113 Z2934 113),(R Z6847 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z533 u12 12),(R (R (R Z3974 u12 12) u72 72) u76 76),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1468 29),(R (R (R Z4748 u12 12) u72 72) u76 76),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2386 45),(R Z5806 u102 102),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3055,Z7355,Z3055,Z3055⟩⟩,⟨⟨Z883,(R (R Z4100 u12 12) u76 76),Z883,Z883⟩,⟨(R u93 Z1593 93),(R (R Z4952 u12 12) u76 76),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2550 113),Z6224,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3246,Z7736,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3505,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1171 u24 24),Z4374,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u103 Z2026 103),(R Z5160 u102 102),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2792,(R Z6600 u64 64),Z2792,Z2792⟩⟩,⟨⟨(R Z294 u72 72),Z3793,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1362,(R Z4616 u102 102),Z1362,Z1362⟩,⟨(R u36 Z2250 36),(R Z5558 u102 102),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u106 Z2978 106),Z6890,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4006 u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1491 93),(R Z4809 u72 72),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5868,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3084,Z7531,Z3084,Z3084⟩⟩,⟨⟨(R Z959 u20 20),(R (R Z4119 u12 12) u76 76),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u88 (R u80 Z1652 80) 88),(R (R Z4974 u12 12) u76 76),(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,⟨(R u49 Z2589 49),Z6350,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3300,Z7776,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3581,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1231 88),(R Z4435 u102 102),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R (R (R Z2082 u72 72) u100 100) u102 102),Z5255,(R (R (R Z2082 u72 72) u100 100) u102 102),(R (R (R Z2082 u72 72) u100 100) u102 102)⟩,⟨(R u103 Z2830 103),Z6656,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u103 Z346 103),Z3835,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1396,Z4695,Z1396,Z1396⟩,⟨(R u45 Z2305 45),(R Z5620 u102 102),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3006,Z7017,Z3006,Z3006⟩⟩,⟨⟨Z724,(R Z4043 u72 72),Z724,Z724⟩,⟨(R u29 Z1508 29),(R (R Z4872 u72 72) u102 102),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2492 49),Z6004,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3101,Z7590,Z3101,Z3101⟩⟩,⟨⟨(R u84 Z1024 84),Z4183,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1811,(R (R Z4996 u12 12) u76 76),Z1811,Z1811⟩,⟨(R u36 Z2636 36),Z6408,(R u36 Z2636 36),(R u36 Z2636 36)⟩,⟨Z3317,(R Z7822 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3649,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1292 93),Z4499,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u106 Z2182 106),Z5309,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u88 Z2879 88),Z6796,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z459,Z3873,Z459,Z459⟩,⟨Z1420,Z4722,Z1420,Z1420⟩,⟨Z2329,Z5697,Z2329,Z2329⟩,⟨Z3034,(R Z7162 u64 64),Z3034,Z3034⟩⟩,⟨⟨(R u80 Z819 80),(R (R Z4068 u12 12) u76 76),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1555 29),(R (R Z4917 u12 12) u76 76),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2516 113),Z6116,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3183,Z7706,Z3183,Z3183⟩⟩,⟨⟨Z1065,(R Z4220 u102 102),Z1065,Z1065⟩,⟨(R u36 Z1833 36),(R (R (R Z5026 u12 12) u76 76) u102 102),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u113 Z2719 113),Z6516,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3465,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1133 88),Z4351,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u103 Z2006 103),Z5090,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2773,(R Z6566 u64 64),Z2773,Z2773⟩⟩,⟨⟨Z250,Z3756,Z250,Z250⟩,⟨Z1345,(R Z4600 u102 102),Z1345,Z1345⟩,⟨Z2231,Z5508,Z2231,Z2231⟩,⟨Z2950,Z6851,Z2950,Z2950⟩⟩,⟨⟨Z554,(R Z3979 u72 72),Z554,Z554⟩,⟨(R u29 Z1472 29),(R Z4764 u72 72),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2409 109),(R Z5810 u102 102),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3062,(R Z7382 u64 64),Z3062,Z3062⟩⟩,⟨⟨(R u84 Z920 84),(R (R Z4105 u12 12) u76 76),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1606,(R (R (R Z4957 u12 12) u76 76) u102 102),Z1606,Z1606⟩,⟨(R u113 Z2554 113),Z6244,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3260,Z7741,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3528,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1177 88),(R Z4387 u102 102),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z2030,Z5182,Z2030,Z2030⟩,⟨Z2805,Z6612,Z2805,Z2805⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z3820,(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨Z1370,Z4674,Z1370,Z1370⟩,⟨(R u106 Z2271 106),Z5576,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z2985,(R Z6916 u64 64),Z2985,Z2985⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4016 u72 72) u102 102),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1496 93),(R Z4822 u72 72),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u80 Z2468 80),Z5964,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3088,Z7540,Z3088,Z3088⟩⟩,⟨⟨(R u84 Z970 84),Z4134,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z4978 u12 12) u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2603 113),Z6364,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3304,(R Z7786 u64 64),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3591,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R u84 Z1238 84) 88),Z4454,(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨(R u109 Z2121 109),(R Z5280 u102 102),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2840,(R Z6672 u64 64),Z2840,Z2840⟩⟩,⟨⟨Z360,Z3850,Z360,Z360⟩,⟨Z1403,Z4702,Z1403,Z1403⟩,⟨(R u109 Z2314 109),Z5643,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3016,Z7028,Z3016,Z3016⟩⟩,⟨⟨(R Z748 u16 16),(R Z4048 u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1528 93),(R Z4899 u72 72),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2502 49),Z6020,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7604 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u88 (R u84 Z1028 84) 88),Z4188,(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨(R u36 Z1821 36),(R (R Z5000 u12 12) u76 76),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R Z2650 u20 20),Z6428,(R Z2650 u20 20),(R Z2650 u20 20)⟩,Z3328⟩⟩,⟨⟨⟨Z139,Z3672,Z139,Z139⟩,⟨Z1309,(R Z4518 u102 102),Z1309,Z1309⟩,⟨(R u106 Z2186 106),Z5428,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z2883,Z6808,Z2883,Z2883⟩⟩,⟨⟨Z491,Z3877,Z491,Z491⟩,⟨(R (R Z1437 u12 12) u20 20),Z4732,(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u45 Z2337 45),Z5701,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3042,Z7207,Z3042,Z3042⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R (R Z4074 u12 12) u76 76),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u29 Z1565 29),(R (R Z4922 u12 12) u76 76),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2521 113),(R Z6166 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3202,(R Z7711 u64 64),Z3202,Z3202⟩⟩,⟨⟨(R u93 Z1082 93),Z4239,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u36 Z1837 36),(R (R Z5043 u12 12) u76 76),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2736,Z6526,Z2736,Z2736⟩,Z3397⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3491,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1140,Z4356,Z1140,Z1140⟩,⟨(R u103 Z2013 103),Z5099,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2782,Z6572,Z2782,Z2782⟩⟩,⟨⟨Z260,Z3761,Z260,Z260⟩,⟨Z1353,(R Z4606 u102 102),Z1353,Z1353⟩,⟨Z2237,(R Z5523 u102 102),Z2237,Z2237⟩,⟨Z2964,(R Z6862 u64 64),Z2964,Z2964⟩⟩,⟨⟨Z558,(R Z3984 u72 72),Z558,Z558⟩,⟨(R u29 Z1477 29),(R Z4773 u72 72),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5855,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3072,(R Z7500 u64 64),Z3072,Z3072⟩⟩,⟨⟨(R u84 Z925 84),(R (R Z4110 u12 12) u76 76),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z4963 u12 12) u76 76),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2558 113),Z6272,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3292,Z7751,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3536,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1181 88),Z4407,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2044,Z5217,Z2044,Z2044⟩,⟨Z2815,Z6632,Z2815,Z2815⟩⟩,⟨⟨Z308,Z3825,Z308,Z308⟩,⟨Z1380,Z4682,Z1380,Z1380⟩,⟨(R u45 Z2297 45),Z5580,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u106 Z2989 106),Z6987,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4030 u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1500,(R Z4837 u72 72),Z1500,Z1500⟩,⟨(R u80 Z2476 80),Z5988,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3092,Z7544,Z3092,Z3092⟩⟩,⟨⟨Z980,(R Z4154 u102 102),Z980,Z980⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z4985 u12 12) u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2613 113),Z6376,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3308,Z7800,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3613,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 (R Z1251 u72 72) 88),Z4459,(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨(R u106 Z2171 106),Z5299,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R (R Z2864 u24 24) u64 64),Z6704,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3857,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1408,Z4710,Z1408,Z1408⟩,⟨(R u109 Z2318 109),Z5648,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3023,(R Z7052 u64 64),Z3023,Z3023⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4054 u12 12) u76 76),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1532 93),(R (R Z4906 u12 12) u76 76),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2508 113),(R Z6027 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7688,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u88 (R u84 Z1034 84) 88),Z4202,(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨(R u36 Z1825 36),(R (R Z5007 u12 12) u76 76),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2665,Z6444,Z2665,Z2665⟩,Z3337⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),Z3716,(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨Z1317,Z4534,Z1317,Z1317⟩,⟨Z2197,Z5438,Z2197,Z2197⟩,⟨Z2887,Z6830,Z2887,Z2887⟩⟩,⟨⟨(R u106 Z503 106),Z3881,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1443,(R (R (R Z4737 u12 12) u72 72) u76 76),Z1443,Z1443⟩,⟨(R u109 Z2358 109),(R Z5722 u102 102),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3046,Z7258,Z3046,Z3046⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4079 u12 12) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1569 29),(R (R Z4926 u12 12) u76 76),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2525 49),Z6180,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3208,(R Z7726 u64 64),Z3208,Z3208⟩⟩,⟨⟨Z1101,Z4247,Z1101,Z1101⟩,⟨(R Z1894 u39 39),(R (R Z5047 u12 12) u76 76),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2746,(R Z6532 u64 64),Z2746,Z2746⟩,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3455,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1118 u24 24),Z4322,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1943,(R (R Z5052 u12 12) u76 76),Z1943,Z1943⟩,⟨Z2752,Z6541,Z2752,Z2752⟩⟩,⟨⟨(R u65 Z226 65),Z3729,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1329,Z4542,Z1329,Z1329⟩,⟨Z2210,Z5452,Z2210,Z2210⟩,⟨(R u113 Z2927 113),Z6842,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z525,Z3886,Z525,Z525⟩,⟨Z1452,(R (R (R Z4745 u12 12) u72 72) u76 76),Z1452,Z1452⟩,⟨Z2382,Z5752,Z2382,Z2382⟩,⟨Z3051,Z7344,Z3051,Z3051⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4088 u12 12) u76 76) u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1590 93),(R (R Z4934 u12 12) u76 76),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2531 49),Z6200,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R Z3235 u64 64),Z7733,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3500,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1167,Z4367,Z1167,Z1167⟩,⟨(R u103 Z2022 103),Z5122,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2787,Z6592,Z2787,Z2787⟩⟩,⟨⟨Z270,Z3769,Z270,Z270⟩,⟨Z1358,(R Z4612 u102 102),Z1358,Z1358⟩,⟨Z2242,(R Z5554 u102 102),Z2242,Z2242⟩,⟨Z2973,(R Z6877 u64 64),Z2973,Z2973⟩⟩,⟨⟨(R Z563 u76 76),(R Z3998 u72 72),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1488 93),(R Z4799 u72 72),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2424 109),Z5865,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3081,Z7523,Z3081,Z3081⟩⟩,⟨⟨Z953,(R (R Z4115 u12 12) u76 76),Z953,Z953⟩,⟨(R u88 (R u80 Z1646 80) 88),(R (R Z4968 u12 12) u76 76),(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u49 Z2579 49),(R Z6290 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3297,Z7769,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3566,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1200,Z4426,Z1200,Z1200⟩,⟨(R u36 Z2049 36),Z5242,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2822,(R Z6650 u64 64),Z2822,Z2822⟩⟩,⟨⟨(R u103 Z342 103),Z3830,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1390,Z4690,Z1390,Z1390⟩,⟨(R u45 Z2302 45),Z5593,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2999,Z7014,Z2999,Z2999⟩⟩,⟨⟨(R u80 Z711 80),(R Z4039 u72 72),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1505 29),(R Z4856 u72 72),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u80 Z2481 80),Z5998,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3098,Z7583,Z3098,Z3098⟩⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),Z4175,(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨(R Z1791 u39 39),(R (R Z4990 u12 12) u76 76),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2626,(R Z6398 u64 64),Z2626,Z2626⟩,⟨Z3314,Z7813,Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3618,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1281 93),Z4494,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u106 Z2178 106),Z5305,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u88 Z2873 88),Z6766,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u65 Z446 65),Z3864,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1413,Z4718,Z1413,Z1413⟩,⟨(R u109 Z2325 109),Z5693,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3031,(R Z7127 u64 64),Z3031,Z3031⟩⟩,⟨⟨(R u80 Z806 80),(R (R Z4064 u12 12) u76 76),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1552,(R (R (R Z4912 u12 12) u76 76) u102 102),Z1552,Z1552⟩,⟨(R u113 Z2513 113),Z6084,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3180 u64 64),Z7698,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u29 Z1050 29),Z4212,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u36 Z1830 36),(R (R (R Z5023 u12 12) u76 76) u102 102),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2708 113),Z6504,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3462,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1124 88),Z4346,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1948,(R (R Z5056 u12 12) u76 76),Z1948,Z1948⟩,⟨Z2764,Z6552,Z2764,Z2764⟩⟩,⟨⟨Z244,Z3738,Z244,Z244⟩,⟨Z1341,Z4548,Z1341,Z1341⟩,⟨Z2224,Z5501,Z2224,Z2224⟩,⟨(R u113 Z2939 113),Z6848,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z536 u12 12),(R (R (R Z3975 u12 12) u72 72) u76 76),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1469 29),(R (R (R Z4749 u12 12) u72 72) u76 76),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2394 45),(R Z5807 u102 102),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3056,(R Z7361 u64 64),Z3056,Z3056⟩⟩,⟨⟨(R Z905 u20 20),(R (R Z4102 u12 12) u76 76),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1594 93),(R (R Z4953 u12 12) u76 76),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2551 113),Z6228,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3254,Z7738,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3506,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1172 u24 24),Z4375,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u103 Z2027 103),(R Z5163 u102 102),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2794,Z6602,Z2794,Z2794⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3794,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1365,(R Z4618 u102 102),Z1365,Z1365⟩,⟨(R u36 Z2259 36),Z5572,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z2979,(R Z6900 u64 64),Z2979,Z2979⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4007 u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1492 93),(R Z4811 u72 72),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5954,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3085,Z7532,Z3085,Z3085⟩⟩,⟨⟨(R Z960 u20 20),(R (R Z4120 u12 12) u76 76),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z4975 u12 12) u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2590 49),Z6352,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3301,Z7779,Z3301,Z3301⟩⟩⟩,⟨⟨⟨Z88,Z3582,Z88,Z88⟩,⟨(R u88 (R u84 Z1232 84) 88),Z4446,(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z5259 u102 102),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u103 Z2832 103),Z6660,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z347 u72 72),Z3843,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1400,Z4696,Z1400,Z1400⟩,⟨(R u45 Z2310 45),(R Z5621 u102 102),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3009,Z7019,Z3009,Z3009⟩⟩,⟨⟨(R Z745 u16 16),(R Z4044 u72 72),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1509 29),(R (R Z4873 u72 72) u102 102),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2494 49),Z6008,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3102,(R Z7596 u64 64),Z3102,Z3102⟩⟩,⟨⟨(R u84 Z1025 84),Z4184,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1815 u100 100),(R (R Z4997 u12 12) u76 76),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2639,Z6412,Z2639,Z2639⟩,⟨Z3323,(R Z7831 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3654,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1293 93),Z4502,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u106 Z2183 106),Z5418,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z2880,Z6797,Z2880,Z2880⟩⟩,⟨⟨Z465,Z3874,Z465,Z465⟩,⟨Z1426,Z4726,Z1426,Z1426⟩,⟨(R u45 Z2331 45),Z5698,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3035,(R Z7166 u64 64),Z3035,Z3035⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R (R Z4070 u12 12) u76 76),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u29 Z1556 29),(R (R Z4918 u12 12) u76 76),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2517 113),Z6138,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3195,Z7707,Z3195,Z3195⟩⟩,⟨⟨(R u93 Z1070 93),Z4231,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u36 Z1834 36),(R (R (R Z5027 u12 12) u76 76) u102 102),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2720 113),Z6520,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3467,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1134 88),Z4352,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u103 Z2009 103),(R Z5093 u102 102),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2775,(R Z6567 u64 64),Z2775,Z2775⟩⟩,⟨⟨Z251,Z3758,Z251,Z251⟩,⟨Z1346,(R Z4602 u102 102),Z1346,Z1346⟩,⟨Z2233,Z5510,Z2233,Z2233⟩,⟨Z2953,(R Z6855 u64 64),Z2953,Z2953⟩⟩,⟨⟨Z555,(R Z3980 u72 72),Z555,Z555⟩,⟨(R u29 Z1474 29),(R Z4766 u72 72),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z5811 u102 102),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3066,(R Z7387 u64 64),Z3066,Z3066⟩⟩,⟨⟨(R u84 Z922 84),(R (R Z4106 u12 12) u76 76),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z4960 u12 12) u76 76),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2555 113),Z6250,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3261,Z7742,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3531,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1178 88),Z4399,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R u36 Z2041 36),Z5190,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R Z2808 u39 39),Z6620,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z300,Z3821,Z300,Z300⟩,⟨Z1374,Z4675,Z1374,Z1374⟩,⟨Z2274,Z5577,Z2274,Z2274⟩,⟨(R u106 Z2986 106),Z6951,(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨Z671,(R Z4026 u72 72),Z671,Z671⟩,⟨(R u93 Z1497 93),(R Z4824 u72 72),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u80 Z2470 80),Z5968,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3089,Z7541,Z3089,Z3089⟩⟩,⟨⟨(R u84 Z971 84),Z4138,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z4979 u12 12) u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2604 113),Z6368,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3305,(R Z7795 u64 64),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3594,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 (R u84 Z1240 84) 88),Z4455,(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,⟨(R u109 Z2122 109),(R Z5282 u102 102),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2841,(R Z6688 u64 64),Z2841,Z2841⟩⟩,⟨⟨Z366,Z3854,Z366,Z366⟩,⟨Z1404,Z4704,Z1404,Z1404⟩,⟨(R u109 Z2315 109),Z5644,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3018,(R Z7030 u64 64),Z3018,Z3018⟩⟩,⟨⟨Z750,(R (R Z4050 u12 12) u76 76),Z750,Z750⟩,⟨(R u93 Z1529 93),(R Z4902 u72 72),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2505 49),Z6024,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7611 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u84 Z1031 84),Z4194,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u36 Z1822 36),(R (R Z5001 u12 12) u76 76),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2659,Z6432,Z2659,Z2659⟩,Z3331⟩⟩,⟨⟨⟨Z141,Z3675,Z141,Z141⟩,⟨Z1310,(R Z4520 u102 102),Z1310,Z1310⟩,⟨(R u106 Z2187 106),Z5429,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u88 Z2884 88),Z6809,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R u106 Z492 106),Z3878,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R (R Z1439 u12 12) u20 20),(R (R (R Z4733 u12 12) u72 72) u76 76),(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨(R u45 Z2338 45),Z5702,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3043,Z7246,Z3043,Z3043⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z4075 u12 12) u76 76),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1566 29),(R (R Z4923 u12 12) u76 76),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2522,(R Z6168 u64 64),Z2522,Z2522⟩,⟨Z3205,Z7714,Z3205,Z3205⟩⟩,⟨⟨(R u93 Z1083 93),Z4240,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u36 Z1838 36),(R (R Z5044 u12 12) u76 76),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2742,Z6528,Z2742,Z2742⟩,Z3399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3493,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1146,Z4358,Z1146,Z1146⟩,⟨(R u103 Z2015 103),Z5100,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R Z2783 u102 102),Z6574,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z261,Z3762,Z261,Z261⟩,⟨Z1354,(R Z4607 u102 102),Z1354,Z1354⟩,⟨Z2238,Z5526,Z2238,Z2238⟩,⟨Z2968,Z6863,Z2968,Z2968⟩⟩,⟨⟨(R Z559 u76 76),(R Z3990 u72 72),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1483 29),(R Z4780 u72 72),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2420 109),Z5856,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3075 u64 64),Z7514,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z926,(R (R Z4111 u12 12) u76 76),Z926,Z926⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z4964 u12 12) u76 76),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨Z2575,Z6276,Z2575,Z2575⟩,⟨Z3293,Z7752,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3538,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1183 88),Z4414,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z2045,Z5221,Z2045,Z2045⟩,⟨(R u103 Z2816 103),Z6636,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z314,Z3826,Z314,Z314⟩,⟨Z1381,Z4683,Z1381,Z1381⟩,⟨(R u45 Z2298 45),Z5583,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2990,(R Z6991 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R Z695 u16 16),(R Z4034 u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1501 29),(R Z4838 u72 72),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u80 Z2477 80),Z5990,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3094,(R Z7545 u64 64),Z3094,Z3094⟩⟩,⟨⟨Z988,(R Z4155 u102 102),Z988,Z988⟩,⟨Z1712,(R (R Z4986 u12 12) u76 76),Z1712,Z1712⟩,⟨(R u113 Z2614 113),Z6380,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3310,(R Z7802 u64 64),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3614,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1254,Z4466,Z1254,Z1254⟩,⟨(R u106 Z2172 106),Z5301,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z6708 u64 64),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3859,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1409,Z4711,Z1409,Z1409⟩,⟨(R u109 Z2319 109),Z5658,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3026,(R Z7067 u64 64),Z3026,Z3026⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4055 u12 12) u76 76),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1533 93),(R (R Z4907 u12 12) u76 76),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2509 113),(R Z6028 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7689,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u84 Z1035 84),Z4203,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u36 Z1826 36),(R (R Z5008 u12 12) u76 76),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u84 Z2669 84),(R Z6446 u64 64),(R u84 Z2669 84),(R u84 Z2669 84)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3718,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1321,Z4535,Z1321,Z1321⟩,⟨Z2198,Z5439,Z2198,Z2198⟩,⟨Z2893,(R Z6838 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u106 Z504 106),Z3882,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u84 Z1444 84),(R (R (R Z4738 u12 12) u72 72) u76 76),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2359 109),Z5740,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3047,(R Z7271 u64 64),Z3047,Z3047⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4080 u12 12) u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1580 93),(R (R (R Z4928 u12 12) u76 76) u102 102),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2526 49),Z6182,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3209,(R Z7729 u64 64),Z3209,Z3209⟩⟩,⟨⟨Z1102,Z4248,Z1102,Z1102⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5048 u12 12) u76 76),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2748,Z6534,Z2748,Z2748⟩,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3456,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1119 u24 24),Z4326,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1945,(R (R Z5053 u12 12) u76 76),Z1945,Z1945⟩,⟨Z2754,Z6542,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z227 65),Z3733,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1330,Z4544,Z1330,Z1330⟩,⟨Z2211,(R Z5476 u102 102),Z2211,Z2211⟩,⟨(R u113 Z2928 113),Z6845,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z530,(R (R Z3899 u12 12) u76 76),Z530,Z530⟩,⟨(R u84 Z1454 84),(R (R (R Z4746 u12 12) u72 72) u76 76),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u45 Z2383 45),(R Z5802 u102 102),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3052,Z7345,Z3052,Z3052⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4098 u12 12) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1591 93),(R (R Z4935 u12 12) u76 76),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2532 49),Z6212,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3237,Z7734,Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z35,Z3501,Z35,Z35⟩,⟨(R Z1169 u24 24),Z4368,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u103 Z2024 103),Z5132,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2789,Z6596,Z2789,Z2789⟩⟩,⟨⟨Z281,Z3773,Z281,Z281⟩,⟨Z1359,(R Z4614 u102 102),Z1359,Z1359⟩,⟨(R u36 Z2247 36),(R Z5555 u102 102),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u106 Z2975 106),(R Z6880 u64 64),(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨Z564,(R Z3999 u72 72),Z564,Z564⟩,⟨(R u93 Z1489 93),(R Z4802 u72 72),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2435,Z5866,Z2435,Z2435⟩,⟨Z3082,Z7524,Z3082,Z3082⟩⟩,⟨⟨Z954,(R (R Z4116 u12 12) u76 76),Z954,Z954⟩,⟨(R u88 (R u80 Z1649 80) 88),(R (R (R Z4970 u12 12) u76 76) u102 102),(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R u49 Z2586 49),(R Z6291 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3298,Z7770,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3572,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 (R u84 Z1228 84) 88),Z4428,(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨Z2050,Z5244,Z2050,Z2050⟩,⟨(R u103 Z2827 103),(R Z6651 u64 64),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z343,Z3831,Z343,Z343⟩,⟨Z1392,Z4691,Z1392,Z1392⟩,⟨(R u45 Z2303 45),Z5595,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3003,(R Z7015 u64 64),Z3003,Z3003⟩⟩,⟨⟨(R u80 Z712 80),(R Z4040 u72 72),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1506 29),(R Z4857 u72 72),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2482,Z6000,Z2482,Z2482⟩,⟨Z3099,(R Z7587 u64 64),Z3099,Z3099⟩⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),Z4176,(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨(R u103 Z1808 103),(R (R Z4991 u12 12) u76 76),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2628,(R Z6400 u64 64),Z2628,Z2628⟩,⟨Z3315,(R Z7814 u64 64),Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3619,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1286 93),Z4496,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u106 Z2179 106),Z5306,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u88 Z2875 88),Z6770,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R u65 Z452 65),Z3866,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1414,Z4719,Z1414,Z1414⟩,⟨(R u109 Z2326 109),Z5694,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3032,(R Z7136 u64 64),Z3032,Z3032⟩⟩,⟨⟨(R u80 Z807 80),(R (R Z4066 u12 12) u76 76),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1553,(R (R Z4915 u12 12) u76 76),Z1553,Z1553⟩,⟨(R u113 Z2514 113),(R Z6098 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3181 u64 64),(R Z7704 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u29 Z1051 29),(R Z4218 u102 102),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u36 Z1831 36),(R (R (R Z5024 u12 12) u76 76) u102 102),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2713 113),Z6508,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3463,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 Z1125 88),Z4347,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1950,Z5088,Z1950,Z1950⟩,⟨Z2769,Z6556,Z2769,Z2769⟩⟩,⟨⟨Z247,Z3739,Z247,Z247⟩,⟨Z1342,Z4550,Z1342,Z1342⟩,⟨Z2225,Z5502,Z2225,Z2225⟩,⟨Z2942,Z6849,Z2942,Z2942⟩⟩,⟨⟨Z550,(R (R (R Z3976 u12 12) u72 72) u76 76),Z550,Z550⟩,⟨(R u29 Z1470 29),(R (R (R Z4750 u12 12) u72 72) u76 76),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2395 45),(R Z5808 u102 102),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3060,(R Z7369 u64 64),Z3060,Z3060⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z4103 u12 12) u76 76),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1595 93),(R (R Z4954 u12 12) u76 76),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2552 113),(R Z6232 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3258,Z7739,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3521,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1173 u24 24),Z4378,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u103 Z2028 103),(R Z5164 u102 102),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2796,Z6604,Z2796,Z2796⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3800,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1368,(R Z4619 u102 102),Z1368,Z1368⟩,⟨(R (R Z2265 u12 12) u42 42),Z5574,(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,⟨Z2983,Z6909,Z2983,Z2983⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4014 u72 72) u102 102),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1493 93),(R Z4812 u72 72),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5958,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3086,(R Z7538 u64 64),Z3086,Z3086⟩⟩,⟨⟨(R u84 Z967 84),Z4122,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z4976 u12 12) u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2591 49),Z6358,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3302,Z7780,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3585,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 (R u84 Z1234 84) 88),Z4447,(R u88 (R u84 Z1234 84) 88),(R u88 (R u84 Z1234 84) 88)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5265,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u103 Z2833 103),Z6664,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z354,Z3847,Z354,Z354⟩,⟨Z1401,Z4698,Z1401,Z1401⟩,⟨(R u45 Z2312 45),(R Z5623 u102 102),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3011,(R Z7021 u64 64),Z3011,Z3011⟩⟩,⟨⟨(R Z746 u16 16),(R Z4046 u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1510 29),(R (R Z4874 u72 72) u102 102),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2496 49),Z6012,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3103,Z7597,Z3103,Z3103⟩⟩,⟨⟨(R u88 (R u84 Z1026 84) 88),Z4186,(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨(R u36 Z1819 36),(R (R Z4998 u12 12) u76 76),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u36 Z2642 36),Z6416,(R u36 Z2642 36),(R u36 Z2642 36)⟩,⟨Z3325,(R Z7841 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3665,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1304,Z4506,Z1304,Z1304⟩,⟨(R u106 Z2184 106),Z5419,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u88 Z2881 88),Z6798,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨Z476,Z3875,Z476,Z476⟩,⟨(R (R Z1434 u12 12) u20 20),Z4730,(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R u45 Z2332 45),Z5699,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3037,(R Z7169 u64 64),Z3037,Z3037⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R (R Z4071 u12 12) u76 76),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u29 Z1557 29),(R (R Z4919 u12 12) u76 76),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2518 113),Z6148,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3199,Z7708,Z3199,Z3199⟩⟩,⟨⟨(R u93 Z1076 93),Z4235,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u36 Z1835 36),(R (R (R Z5028 u12 12) u76 76) u102 102),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2731,Z6522,Z2731,Z2731⟩,Z3393⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3488,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1135 88),Z4354,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u103 Z2010 103),Z5097,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2778,(R Z6568 u64 64),Z2778,Z2778⟩⟩,⟨⟨Z256,Z3759,Z256,Z256⟩,⟨Z1349,(R Z4603 u102 102),Z1349,Z1349⟩,⟨Z2235,Z5516,Z2235,Z2235⟩,⟨Z2959,Z6856,Z2959,Z2959⟩⟩,⟨⟨Z556,(R Z3982 u72 72),Z556,Z556⟩,⟨(R u29 Z1475 29),(R Z4767 u72 72),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2411 109),Z5853,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3067,Z7490,Z3067,Z3067⟩⟩,⟨⟨(R u84 Z923 84),(R (R Z4107 u12 12) u76 76),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z4961 u12 12) u76 76),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2556 113),Z6252,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3263,(R Z7747 u64 64),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3533,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1179 88),Z4402,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u36 Z2042 36),Z5192,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R Z2810 u39 39),(R Z6626 u64 64),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z302,Z3823,Z302,Z302⟩,⟨Z1375,Z4679,Z1375,Z1375⟩,⟨(R u106 Z2280 106),Z5578,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z2987,(R Z6958 u64 64),Z2987,Z2987⟩⟩,⟨⟨(R Z692 u16 16),(R Z4027 u72 72),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1498 93),(R Z4825 u72 72),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u80 Z2471 80),Z5976,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3090,Z7542,Z3090,Z3090⟩⟩,⟨⟨(R u84 Z972 84),Z4140,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z4980 u12 12) u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2605 113),Z6370,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3306,Z7797,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3595,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1242 88),Z4456,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u106 Z2165 106),(R Z5284 u102 102),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2843,Z6692,Z2843,Z2843⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3855,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1406,Z4706,Z1406,Z1406⟩,⟨(R u109 Z2316 109),Z5645,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3020,Z7032,Z3020,Z3020⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4051 u12 12) u76 76),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1530 93),(R Z4903 u72 72),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2506 113),(R Z6025 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7617 u64 64),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u88 (R u84 Z1032 84) 88),Z4196,(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨(R u36 Z1823 36),(R (R (R Z5003 u12 12) u76 76) u102 102),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u84 Z2661 84),Z6436,(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3333⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3677,(R u36 Z148 36),(R u36 Z148 36)⟩,⟨Z1315,Z4530,Z1315,Z1315⟩,⟨(R u106 Z2188 106),Z5430,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u88 Z2885 88),(R Z6817 u64 64),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R u106 Z495 106),Z3879,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1440,(R (R (R Z4734 u12 12) u72 72) u76 76),Z1440,Z1440⟩,⟨(R u45 Z2339 45),Z5705,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3044,(R Z7247 u64 64),Z3044,Z3044⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z4076 u12 12) u76 76),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1567 29),(R (R Z4924 u12 12) u76 76),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2523 49),Z6170,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3206,(R Z7717 u64 64),Z3206,Z3206⟩⟩,⟨⟨Z1091,Z4242,Z1091,Z1091⟩,⟨(R u36 Z1839 36),(R (R Z5045 u12 12) u76 76),(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨Z2743,(R Z6529 u64 64),Z2743,Z2743⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3495,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1148,Z4362,Z1148,Z1148⟩,⟨(R u103 Z2016 103),Z5101,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2784 u102 102),Z6576,(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨Z262,Z3763,Z262,Z262⟩,⟨Z1355,(R Z4608 u102 102),Z1355,Z1355⟩,⟨Z2239,Z5527,Z2239,Z2239⟩,⟨(R Z2969 u42 42),Z6864,(R Z2969 u42 42),(R Z2969 u42 42)⟩⟩,⟨⟨(R Z560 u76 76),(R Z3991 u72 72),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1484 93),(R Z4781 u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2421 109),Z5858,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3077 u64 64),Z7520,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z927,(R (R Z4112 u12 12) u76 76),Z927,Z927⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z4965 u12 12) u76 76),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2576 49),Z6280,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3294,(R Z7753 u64 64),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3540,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1184 88),Z4418,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z2046,Z5223,Z2046,Z2046⟩,⟨Z2818,Z6640,Z2818,Z2818⟩⟩,⟨⟨(R Z326 u39 39),Z3827,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1382,Z4686,Z1382,Z1382⟩,⟨(R u45 Z2299 45),Z5584,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u106 Z2991 106),Z7003,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z696,(R Z4035 u72 72),Z696,Z696⟩,⟨(R u29 Z1502 29),(R Z4846 u72 72),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2478,Z5992,Z2478,Z2478⟩,⟨Z3095,(R Z7551 u64 64),Z3095,Z3095⟩⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),(R Z4156 u102 102),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨(R u106 Z1758 106),(R (R Z4987 u12 12) u76 76),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2615 113),Z6388,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3311,Z7805,Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3615,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u29 Z1255 29),Z4470,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u106 Z2174 106),Z5302,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z6712 u64 64),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u1 Z408 1),Z3860,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1410,Z4714,Z1410,Z1410⟩,⟨(R u109 Z2320 109),(R Z5675 u102 102),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3028,Z7087,Z3028,Z3028⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z4056 u12 12) u76 76),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1534 93),(R (R Z4908 u12 12) u76 76),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2510 113),Z6030,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7690,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u84 Z1039 84),Z4206,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u36 Z1827 36),(R (R Z5009 u12 12) u76 76),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u84 Z2672 84),(R Z6448 u64 64),(R u84 Z2672 84),(R u84 Z2672 84)⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3719,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1322,Z4538,Z1322,Z1322⟩,⟨Z2199,Z5441,Z2199,Z2199⟩,⟨(R u49 Z2895 49),Z6839,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z506 u76 76),Z3883,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1446,(R (R (R Z4739 u12 12) u72 72) u76 76),Z1446,Z1446⟩,⟨(R u109 (R u106 Z2361 106) 109),Z5743,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3048,(R Z7291 u64 64),Z3048,Z3048⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4085 u12 12) u76 76) u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1581 93),(R (R Z4931 u12 12) u76 76),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2527 49),Z6184,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3211,Z7730,Z3211,Z3211⟩⟩,⟨⟨Z1114,Z4250,Z1114,Z1114⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5049 u12 12) u76 76),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2749,Z6536,Z2749,Z2749⟩,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3458,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1121 u24 24),(R Z4334 u102 102),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1946,(R (R Z5054 u12 12) u76 76),Z1946,Z1946⟩,⟨Z2757,Z6544,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z232 65),Z3735,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1336,Z4546,Z1336,Z1336⟩,⟨Z2218,Z5499,Z2218,Z2218⟩,⟨(R u113 Z2933 113),Z6846,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z531,(R (R (R Z3973 u12 12) u72 72) u76 76),Z531,Z531⟩,⟨(R Z1462 u76 76),(R (R (R Z4747 u12 12) u72 72) u76 76),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u45 Z2385 45),(R Z5804 u102 102),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3054,(R Z7352 u64 64),Z3054,Z3054⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4099 u12 12) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1592 93),(R (R Z4936 u12 12) u76 76),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2549 113),Z6220,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3242,Z7735,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3503,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1170 u24 24),Z4371,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u103 Z2025 103),Z5136,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2791,(R Z6598 u64 64),Z2791,Z2791⟩⟩,⟨⟨Z290,Z3774,Z290,Z290⟩,⟨Z1360,(R Z4615 u102 102),Z1360,Z1360⟩,⟨Z2248,(R Z5557 u102 102),Z2248,Z2248⟩,⟨Z2976,(R Z6882 u64 64),Z2976,Z2976⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4002 u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1490 93),(R (R Z4804 u72 72) u102 102),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2456 u64 64),Z5867,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3083,(R Z7530 u64 64),Z3083,Z3083⟩⟩,⟨⟨(R Z958 u20 20),(R (R Z4118 u12 12) u76 76),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u80 Z1651 80),(R (R Z4973 u12 12) u76 76),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u49 Z2588 49),(R Z6292 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3299,(R Z7775 u64 64),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3575,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1229 88),(R Z4434 u102 102),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u103 Z2064 103),Z5253,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u103 Z2829 103),(R Z6652 u64 64),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u103 Z344 103),Z3832,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1393,Z4694,Z1393,Z1393⟩,⟨(R u45 Z2304 45),Z5607,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3005,Z7016,Z3005,Z3005⟩⟩,⟨⟨Z722,(R Z4042 u72 72),Z722,Z722⟩,⟨(R u29 Z1507 29),(R Z4858 u72 72),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2490 49),Z6002,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3100,Z7588,Z3100,Z3100⟩⟩,⟨⟨(R u84 Z1023 84),Z4182,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u103 Z1809 103),(R (R (R Z4993 u12 12) u76 76) u102 102),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2633,Z6406,Z2633,Z2633⟩,⟨Z3316,(R Z7816 u64 64),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3620,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1287 93),Z4498,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u106 Z2180 106),Z5307,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u88 Z2876 88),(R Z6778 u64 64),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨Z455,Z3868,Z455,Z455⟩,⟨Z1417,Z4720,Z1417,Z1417⟩,⟨(R u109 Z2328 109),Z5696,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3033,(R Z7157 u64 64),Z3033,Z3033⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z4067 u12 12) u76 76),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1554 29),(R (R Z4916 u12 12) u76 76),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2515 113),(R Z6100 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3182 u64 64),Z7705,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u29 Z1057 29),(R Z4219 u102 102),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u36 Z1832 36),(R (R (R Z5025 u12 12) u76 76) u102 102),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u113 Z2714 113),Z6512,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3464,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1127,Z4350,Z1127,Z1127⟩,⟨(R u103 Z2004 103),Z5089,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2771,Z6564,Z2771,Z2771⟩⟩,⟨⟨Z249,Z3741,Z249,Z249⟩,⟨Z1343,(R Z4598 u102 102),Z1343,Z1343⟩,⟨Z2229,Z5506,Z2229,Z2229⟩,⟨Z2946,Z6850,Z2946,Z2946⟩⟩,⟨⟨Z551,(R Z3978 u72 72),Z551,Z551⟩,⟨(R u29 Z1471 29),(R Z4754 u72 72),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2398 45),(R Z5809 u102 102),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3061,(R Z7376 u64 64),Z3061,Z3061⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z4104 u12 12) u76 76),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1604,(R (R Z4955 u12 12) u76 76),Z1604,Z1604⟩,⟨(R u113 Z2553 113),Z6238,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3259,(R Z7740 u64 64),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3527,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1175 88),(R Z4386 u102 102),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u103 Z2029 103),Z5180,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2802,Z6608,Z2802,Z2802⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3813,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1369,(R Z4620 u102 102),Z1369,Z1369⟩,⟨(R u106 Z2269 106),Z5575,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u106 Z2984 106),Z6912,(R u106 Z2984 106),(R u106 Z2984 106)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4015 u72 72) u102 102),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1495 93),(R (R Z4817 u72 72) u102 102),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z5960,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3087,Z7539,Z3087,Z3087⟩⟩,⟨⟨(R u84 Z969 84),Z4130,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z4977 u12 12) u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2602 113),Z6360,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3303,(R Z7781 u64 64),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3589,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 Z1236 88),Z4450,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z5279 u102 102),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2835,Z6668,Z2835,Z2835⟩⟩,⟨⟨Z357,Z3849,Z357,Z357⟩,⟨Z1402,Z4700,Z1402,Z1402⟩,⟨(R u109 Z2313 109),Z5638,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3012,Z7024,Z3012,Z3012⟩⟩,⟨⟨(R Z747 u16 16),(R Z4047 u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1527 93),(R Z4898 u72 72),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2497 49),Z6016,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3104,Z7598,Z3104,Z3104⟩⟩,⟨⟨(R u88 (R u84 Z1027 84) 88),Z4187,(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨(R u36 Z1820 36),(R (R Z4999 u12 12) u76 76),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u36 Z2645 36),Z6424,(R u36 Z2645 36),(R u36 Z2645 36)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3671,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1307,Z4510,Z1307,Z1307⟩,⟨(R u106 Z2185 106),Z5426,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u88 Z2882 88),(R Z6805 u64 64),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z3876,(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨(R Z1435 u20 20),Z4731,(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨(R u45 Z2333 45),Z5700,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3038,(R Z7171 u64 64),Z3038,Z3038⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4072 u12 12) u76 76),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1564 29),(R (R Z4920 u12 12) u76 76),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2519 113),Z6152,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3201,Z7709,Z3201,Z3201⟩⟩,⟨⟨(R u93 Z1077 93),Z4238,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u36 Z1836 36),(R (R Z5042 u12 12) u76 76),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2734,Z6524,Z2734,Z2734⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3489,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1137 88),Z4355,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u103 Z2011 103),Z5098,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R Z2781 u102 102),Z6570,(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨Z258,Z3760,Z258,Z258⟩,⟨Z1350,(R Z4604 u102 102),Z1350,Z1350⟩,⟨Z2236,Z5521,Z2236,Z2236⟩,⟨Z2961,Z6857,Z2961,Z2961⟩⟩,⟨⟨Z557,(R Z3983 u72 72),Z557,Z557⟩,⟨(R u29 Z1476 29),(R Z4770 u72 72),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2412 109),Z5854,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3068,Z7493,Z3068,Z3068⟩⟩,⟨⟨(R u84 Z924 84),(R (R Z4108 u12 12) u76 76),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z4962 u12 12) u76 76),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2557 113),Z6260,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3291,Z7748,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3534,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1180 88),Z4406,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u36 Z2043 36),Z5208,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R Z2813 u39 39),(R Z6628 u64 64),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z305,Z3824,Z305,Z305⟩,⟨Z1376,Z4680,Z1376,Z1376⟩,⟨(R (R Z2293 u76 76) u100 100),Z5579,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨(R u106 Z2988 106),Z6960,(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4028 u72 72),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1499 93),(R Z4827 u72 72),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u80 Z2474 80),Z5980,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3091,Z7543,Z3091,Z3091⟩⟩,⟨⟨Z979,Z4146,Z979,Z979⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z4982 u12 12) u76 76) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2612 113),Z6372,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3307,Z7799,Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3596,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 (R u84 Z1245 84) 88),Z4458,(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,⟨(R u106 Z2170 106),Z5298,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2852,(R Z6700 u64 64),Z2852,Z2852⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3856,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1407,Z4707,Z1407,Z1407⟩,⟨(R u109 Z2317 109),Z5646,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3021,(R Z7033 u64 64),Z3021,Z3021⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4052 u12 12) u76 76),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1531 93),(R (R Z4904 u12 12) u76 76),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2507 113),(R Z6026 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7631 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u88 (R u84 Z1033 84) 88),Z4199,(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨(R u36 Z1824 36),(R (R Z5006 u12 12) u76 76),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u84 Z2663 84),Z6440,(R u84 Z2663 84),(R u84 Z2663 84)⟩,Z3335⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3679,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1316,Z4531,Z1316,Z1316⟩,⟨Z2189,(R Z5434 u102 102),Z2189,Z2189⟩,⟨(R u88 Z2886 88),Z6829,(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨Z502,Z3880,Z502,Z502⟩,⟨(R u84 Z1441 84),(R (R (R Z4736 u12 12) u72 72) u76 76),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R Z5720 u102 102),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3045,Z7250,Z3045,Z3045⟩⟩,⟨⟨Z830,(R (R Z4078 u12 12) u76 76),Z830,Z830⟩,⟨(R u29 Z1568 29),(R (R Z4925 u12 12) u76 76),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2524 49),Z6172,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3207,(R Z7722 u64 64),Z3207,Z3207⟩⟩,⟨⟨Z1095,Z4246,Z1095,Z1095⟩,⟨Z1871,(R (R Z5046 u12 12) u76 76),Z1871,Z1871⟩,⟨Z2745,(R Z6530 u64 64),Z2745,Z2745⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3496,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1160,Z4364,Z1160,Z1160⟩,⟨(R u103 Z2019 103),Z5109,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R Z2785 u102 102),Z6580,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z263,Z3764,Z263,Z263⟩,⟨Z1356,(R Z4610 u102 102),Z1356,Z1356⟩,⟨Z2240,Z5529,Z2240,Z2240⟩,⟨(R Z2970 u42 42),(R Z6868 u64 64),(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨(R Z561 u76 76),(R Z3994 u72 72),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1485 93),(R Z4782 u72 72),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5863,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3079,(R Z7521 u64 64),Z3079,Z3079⟩⟩,⟨⟨Z934,(R (R Z4113 u12 12) u76 76),Z934,Z934⟩,⟨(R u88 (R u80 Z1640 80) 88),(R (R Z4966 u12 12) u76 76),(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u49 Z2577 49),Z6284,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3295,(R Z7758 u64 64),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3542,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1190,Z4422,Z1190,Z1190⟩,⟨(R u36 Z2047 36),Z5229,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u103 Z2819 103),Z6644,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z340,Z3828,Z340,Z340⟩,⟨Z1383,Z4687,Z1383,Z1383⟩,⟨(R u45 Z2300 45),Z5586,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u106 Z2992 106),(R Z7008 u64 64),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R u80 Z708 80),(R Z4036 u72 72),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1503 29),(R Z4847 u72 72),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u80 Z2479 80),Z5994,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3096,(R Z7565 u64 64),Z3096,Z3096⟩⟩,⟨⟨(R u84 Z1019 84),Z4170,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z4988 u12 12) u76 76),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2616 113),Z6392,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3312,(R Z7807 u64 64),Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3616,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u29 Z1261 29),(R Z4478 u102 102),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u106 Z2176 106),Z5303,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2868,(R Z6730 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R u65 Z434 65),Z3861,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1411,Z4715,Z1411,Z1411⟩,⟨(R u109 Z2322 109),(R Z5676 u102 102),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3029,(R Z7094 u64 64),Z3029,Z3029⟩⟩,⟨⟨Z767,(R (R Z4062 u12 12) u76 76),Z767,Z767⟩,⟨(R u93 Z1535 93),(R (R Z4909 u12 12) u76 76),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2511 113),Z6070,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3158,(R Z7696 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z1042,Z4207,Z1042,Z1042⟩,⟨(R u36 Z1828 36),(R (R Z5010 u12 12) u76 76),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R Z2675 u100 100),Z6496,(R Z2675 u100 100),(R Z2675 u100 100)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3722,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1323,Z4539,Z1323,Z1323⟩,⟨Z2205,Z5449,Z2205,Z2205⟩,⟨Z2916,Z6840,Z2916,Z2916⟩⟩,⟨⟨Z512,Z3884,Z512,Z512⟩,⟨(R u84 Z1448 84),(R (R (R Z4740 u12 12) u72 72) u76 76),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z5745,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3049,Z7312,Z3049,Z3049⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4086 u12 12) u76 76) u102 102),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1582 93),(R (R Z4932 u12 12) u76 76),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2529 49),Z6190,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R Z3233 u64 64),(R Z7731 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z1116 u24 24),Z4314,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1937,(R (R Z5050 u12 12) u76 76),Z1937,Z1937⟩,⟨Z2750,Z6538,Z2750,Z2750⟩,Z3451⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30737 ok30737)
